import TreeThree.EKOneFork

namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open EChain (star)
open OpeningAD (Matches)

theorem stopOrder {ks ls : List Nat} (h : Matches (· ≤ ·) ks ls) :
    Enters (stopTree ks) (stopTree ls) := by
  obtain ⟨f,inj,hit⟩ := h
  let g : Fin (0+ks.length) → Fin (0+ls.length) :=
    Fin.addCases Fin.elim0 (fun i => Fin.natAdd 0 (f i))
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,g,?_,?_⟩
  · intro i j e
    cases i using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      cases j using Fin.addCases with
      | left j => exact j.elim0
      | right j =>
        simp only [g,Fin.addCases_right] at e
        have val := congrArg Fin.val e
        simp only [Fin.coe_natAdd,Nat.add_right_inj] at val
        exact congrArg _ (inj _ _ (Fin.ext val))
  intro i
  cases i using Fin.addCases with
  | left i => exact i.elim0
  | right i =>
    simp only [g,Fin.addCases_right,join_right]
    exact EChain.starMono (hit i)

theorem stepOrder {ks ls : List Nat} {x y : Bi} (unit : Single ks)
    (le : ks.length ≤ ls.length) (h : Enters x y) :
    Enters (stepTree ks x) (stepTree ls y) := by
  let g : Fin (1+ks.length) → Fin (1+ls.length) :=
    Fin.addCases (fun i => i.castAdd _) (fun i => Fin.natAdd 1 (i.castLE le))
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,g,?_,?_⟩
  · intro i j e
    have val := congrArg Fin.val e
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [g,Fin.addCases_left,Fin.addCases_right,Fin.coe_natAdd,Fin.coe_castLE,
        Fin.coe_castAdd] at val <;> apply Fin.ext <;> simp only [Fin.coe_natAdd,Fin.coe_castAdd] <;>
        omega
  intro i
  cases i using Fin.addCases with
  | left i => simp only [g,Fin.addCases_left,join_left]; exact h
  | right i =>
    simp only [g,Fin.addCases_right,join_right,stars,unit i]
    exact EChain.starMono (Nat.zero_le _)

theorem stepInto (ks : List Nat) (x : Bi) : Enters x (stepTree ks x) := by
  have e := rootChild (a:=join (fun _ : Fin 1 => x) (stars ks)) ((0 : Fin 1).castAdd _)
  rw [join_left] at e
  exact e

theorem readStop {ks : List Nat} {s : Chain} (e : Enters (terminal ks) (payload s)) :
    Enters (stopTree ks) (read s) := by
  induction s with
  | stop ls => exact stopOrder (terminalOrder (finish e))
  | more ls _ t ih => exact into (ih (finish e)) (stepInto ls _)

theorem readOrder {s t : Chain} (e : Enters (payload s) (payload t)) :
    Enters (read s) (read t) := by
  induction t generalizing s with
  | stop ls =>
    cases s with
    | stop ks => exact readStop (s:=.stop ls) (into (belowBend 0 (terminal ks)) e)
    | more ks unit s =>
      rcases peelBend (s:=s) (k:=ks.length) (a:=0) (X:=terminal ls) e with a|⟨_,b⟩
      · exact (notTerminal (.more ks unit s) ls a).elim
      exact (notTerminal s ls b).elim
  | more ls v t ih =>
    cases s with
    | stop ks =>
      exact readStop (s:=.more ls v t) (into (belowBend 0 (terminal ks)) e)
    | more ks unit s =>
      rcases peelBend (s:=s) (k:=ks.length) (a:=ls.length) (X:=payload t) e with a|⟨le,b⟩
      · exact into (ih (s:=.more ks unit s) a) (stepInto ls _)
      exact stepOrder unit le (ih b)

inductive Record where
  | pure (k : Nat)
  | mixed (s : Chain)

def data : Record → Bi
  | .pure k => terminal [k]
  | .mixed s => payload s

def expand : Record → Bi
  | .pure k => star k
  | .mixed s => read s

theorem high (r : Record) : ∃ n, ∃ a : Fin n → Bi, 1 < n ∧ data r = graft C a := by
  cases r with
  | pure k => exact ⟨4,arms [k],by decide,rfl⟩
  | mixed s =>
    obtain ⟨k,a,h,_⟩ := bodyBend s
    exact ⟨2,_,by decide,h⟩

theorem dataReflect {s t : Record} (e : Enters (data s) (data t)) :
    Enters (expand s) (expand t) := by
  cases s with
  | pure k =>
    cases t with
    | pure j =>
      obtain ⟨f,_,hit⟩ := terminalOrder (ks:=[k]) (ls:=[j]) e
      have h := hit (0 : Fin 1)
      rw [show f (0 : Fin 1) = (0 : Fin 1) from Subsingleton.elim (α:=Fin 1) _ _] at h
      exact EChain.starMono h
    | mixed t =>
      have intoTail : Enters (star k) (stopTree [k]) := by
        apply (constructorLaw ..).mpr
        refine .inr ⟨Fin.natAdd 0 (0 : Fin 1),?_⟩
        rw [join_right]
        exact EChain.self _
      exact into intoTail (readStop e)
  | mixed s =>
    cases t with
    | pure j => exact (notTerminal s [j] e).elim
    | mixed t => exact readOrder e

def package (d : Nat) (r : Record) := unary B (stem C d (data r))

theorem strip (r : Record) {t : Bi} (d : Nat)
    (h : Enters (data r) (stem C d t)) : Enters (data r) t := by
  induction d with
  | zero => exact h
  | succ d ih =>
    obtain ⟨n,a,big,eq⟩ := high r
    rw [eq,FundingShapes.stem] at h
    obtain ⟨_,sub⟩ := forcedDive _ _ _ _ big h
    apply ih
    rwa [eq]

theorem packaged {s t : Record} {d e : Nat}
    (h : Enters (package d s) (package e t)) : Enters (expand s) (expand t) := by
  have a : Enters (data s) (package d s) := by
    obtain ⟨n,x,_,eq⟩ := high s
    rw [package,eq]
    exact (constructorLaw ..).mpr (.inr ⟨0,embedStem _ d⟩)
  have b := into a h
  obtain ⟨n,x,_,eq⟩ := high s
  rw [eq] at b
  obtain ⟨_,sub⟩ := (constructorLaw ..).mp b |>.resolve_left (by rintro ⟨bad,_⟩; contradiction)
  apply dataReflect
  apply strip _ e
  rwa [eq]

#print axioms packaged
end TreeThree.EKOne
