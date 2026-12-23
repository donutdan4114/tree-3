import TreeThree.EKOneModel

/-! A final high-degree vertex records all terminal components.
Three dummy leaves distinguish this vertex from every binary bend.
Genuine data arms have at least two vertices, so none can be lost. -/
namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open EChain (star)
open OpeningAD (Matches)

def line (k : Nat) := stem C k (leaf C)
def arms (ks : List Nat) := join (fun i => line (ks.get i + 1)) (fun _ : Fin 3 => leaf C)
def terminal (ks : List Nat) := graft C (arms ks)
def bend (d : Nat) (a : Bi) := fork C (line d) a

def payload : Chain → Bi
  | .stop ks => bend 0 (terminal ks)
  | .more ks _ s => bend ks.length (payload s)

theorem lineOrder {d e : Nat} (cmp : Enters (line d) (line e)) : d ≤ e := by
  have := EChain.mono cmp
  rw [line,line,EChain.stemSize,EChain.stemSize] at this
  omega

theorem plain {ks : List Nat} (i : Fin (ks.length+3)) : ∃ k, arms ks i = line k := by
  unfold arms
  cases i using Fin.addCases with
  | left i => exact ⟨_,join_left ..⟩
  | right i => exact ⟨0,join_right ..⟩

theorem noLine {n : Nat} {a : Fin n → Bi} (hi : 1 < n) (k : Nat) :
    ¬ Enters (graft C a) (line k) := EJPrelude.noStem hi k

theorem noArm {n : Nat} {a : Fin n → Bi} {ks : List Nat} (hi : 1 < n) (j : Fin (ks.length+3)) :
    ¬ Enters (graft C a) (arms ks j) := by
  obtain ⟨k,h⟩ := plain j
  rw [h]
  exact noLine hi k

private theorem first {k : Nat} {ks : List Nat} {j : Fin (ks.length+3)}
    (cmp : Enters (line (k+1)) (arms ks j)) :
    ∃ i : Fin ks.length, j = i.castAdd 3 ∧ k ≤ ks.get i := by
  unfold arms at cmp
  cases j using Fin.addCases with
  | left j =>
    rw [join_left] at cmp
    exact ⟨j,rfl,Nat.le_of_succ_le_succ (lineOrder cmp)⟩
  | right j =>
    rw [join_right] at cmp
    exact False.elim (Nat.not_succ_le_zero _ (lineOrder (e:=0) cmp))

theorem terminalOrder {ks ls : List Nat} (cmp : Enters (terminal ks) (terminal ls)) :
    Matches (· ≤ ·) ks ls := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨j,dive⟩
  · have sub (i : Fin ks.length) : Enters (line (ks.get i + 1)) (arms ls (f (i.castAdd 3))) := by
      have h := hit (i.castAdd 3)
      unfold arms at h
      rw [join_left] at h
      exact h
    let g (i : Fin ks.length) := (first (sub i)).choose
    have link (i : Fin ks.length) : f (i.castAdd 3) = (g i).castAdd 3 :=
      (first (sub i)).choose_spec.1
    refine ⟨g,?_,fun i => (first (sub i)).choose_spec.2⟩
    intro i j eq
    have e := link i
    rw [eq,←link] at e
    exact Fin.castAdd_injective _ _ (inj _ _ e)
  exact (noArm (by omega : 1 < ks.length+3) j dive).elim

theorem spine {s : Chain} (k : Nat) : ¬ Enters (payload s) (line k) := by
  cases s <;> exact noLine (by decide : 1 < 2) _

theorem belowBend (k : Nat) (a : Bi) : Enters a (bend k a) :=
  rootChild (a:=fun i : Fin 2 => if i.val=0 then line k else a) 1

theorem bodyBend (s : Chain) : ∃ k a, payload s = bend k a ∧ ∀ d, ¬ Enters a (line d) := by
  cases s with
  | stop ks => exact ⟨0,terminal ks,rfl,fun _ => noLine (by omega : 1 < ks.length+3) _⟩
  | more ks _ s => exact ⟨_,_,rfl,fun d => spine (s:=s) d⟩

theorem notTerminal (s : Chain) (ks : List Nat) : ¬ Enters (payload s) (terminal ks) := by
  obtain ⟨k,a,eq,no⟩ := bodyBend s
  rw [eq]
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨j,dive⟩
  · obtain ⟨d,h⟩ := plain (ks:=ks) (f 1)
    exact no d (by rw [←h]; exact hit 1)
  exact noArm (by decide : 1 < 2) j dive

theorem peelBend {X : Bi} {a k : Nat} {s : Chain}
    (cmp : Enters (bend k (payload s)) (bend a X)) :
    Enters (bend k (payload s)) X ∨ (k ≤ a ∧ Enters (payload s) X) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,dive⟩
  · have one : f 1 = 1 := (EJPrelude.twoCases _).resolve_left (fun z =>
      spine (s:=s) a (by have h := hit 1; rw [z] at h; exact h))
    have zero : f 0 = 0 := (EJPrelude.twoCases _).resolve_right (fun z =>
      (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (z.trans one.symm)))
    exact .inr ⟨lineOrder (by have h := hit 0; rw [zero] at h; exact h),
      by have h := hit 1; rw [one] at h; exact h⟩
  rcases EJPrelude.twoCases j with rfl|rfl
  · exact (noLine (by decide : 1 < 2) a dive).elim
  exact .inl dive

theorem finish {ks : List Nat} {d : Nat} {X : Bi} (e : Enters (terminal ks) (bend d X)) :
    Enters (terminal ks) X := by
  obtain ⟨i,sub⟩ := forcedDive _ _ _ _ (by omega : 2 < ks.length+3) e
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact (noLine (by omega : 1 < ks.length+3) _ sub).elim
  exact sub

end TreeThree.EKOne
