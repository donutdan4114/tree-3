import TreeThree.EKOneReflect

/-! A package contains 01 but never 10. The separate code for trees
with terminal zeros contains 10 but never 01. This prohibits comparisons
in either direction, including across differently padded copies. -/
namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open EChain (Obj)
open Opening (after)
open OpeningHC (D E₀)
open OpeningAD (first second)
open Small (E hit)
open BinaryNative (top)

def up := unary C (leaf B)
def down := unary B (leaf C)

private theorem noStemB {Y : Bi} (h : ¬ Has Y) (d : Nat) : ¬ Has (stem C d Y) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro e
    obtain ⟨_,a⟩ := hasNode.mp e
    exact ih a

private theorem noTerminal (ks : List Nat) : ¬ Has (terminal ks) := by
  intro h
  obtain ⟨i,a⟩ := hasNode.mp h
  obtain ⟨k,t⟩ := plain i
  rw [t] at a
  exact noStemB noGreen k a

theorem noData (r : Record) : ¬ Has (data r) := by
  have nobend {X : Bi} (d : Nat) (h : ¬ Has X) : ¬Has (bend d X) := by
    intro bad
    obtain ⟨i,a⟩ := hasNode.mp bad
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact noStemB noGreen d a
    exact h a
  cases r with
  | pure k => exact noTerminal _
  | mixed s =>
    rw [data]
    induction s with
    | stop ks => exact nobend _ (noTerminal ks)
    | more ks _ s ih => exact nobend _ ih

theorem hasDown (r : Record) (d : Nat) : Enters down (package d r) := by
  have a : Enters (leaf C) (data r) := by
    obtain ⟨k,x,_,eq⟩ := high r
    rw [eq]
    exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
  exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => into a (embedStem _ d)⟩)

theorem noUp (r : Record) (d : Nat) : ¬ Enters up (package d r) := by
  intro h
  rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  have z : Has up := hasNode.mpr ⟨0,EChain.self _⟩
  exact noStemB (noData r) d (into z dive)

theorem packageAfter (r : Record) (d : Nat) : after hit D (real (package d r)) := by
  apply (EJPrelude.after_iff _).mpr
  have clear := noStemB (noData r) d
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp (hasRoot
    (fun _ : Fin 1 => stem C d (data r)))
  refine ⟨⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩,?_,?_⟩
  · intro h
    rcases (constructorLaw ..).mp h with ⟨_,_,_,a⟩|⟨_,dive⟩
    · exact clear (a 0)
    exact clear (into (hasRoot _) dive)
  intro h
  obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) h
  exact clear (into (hasRoot _) dive)

def guarded (d : Nat) (x : Obj) := stem C d (fork C (EChain.encode false 0 x) (leaf C))

private theorem noAdded {n : Nat} {a : Fin n → Bi} (X : Bi)
    (ban : ¬ Enters (graft B a) X) (d : Nat) :
    ¬ Enters (graft B a) (stem C d (fork C X (leaf C))) := by
  induction d with
  | zero =>
    intro h
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact ban dive
    exact EChain.blue_not_stem _ 0 dive
  | succ d ih =>
    intro h
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact ih dive

theorem noDown {x : Obj} (small : ¬ Large (EChain.raw x)) (d : Nat) :
    ¬ Enters down (guarded d x) := by
  apply noAdded
  induction x with
  | zero k =>
    have z : k=0 := by
      by_contra ne
      exact small (EChain.starMono (Nat.pos_of_ne_zero ne))
    subst k
    intro cmp
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) cmp
    exact i.elim0
  | one xs ih =>
    rw [EChain.encode]
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rw [EChain.arms] at dive
    split at dive
    · rename_i low
      apply ih ⟨i.val,low⟩ _ dive
      intro e
      exact small ((constructorLaw ..).mpr (.inr ⟨⟨i.val,low⟩,e⟩))
    exact EChain.blue_not_stem _ 0 dive

theorem hasUp {x : Obj} (h : EChain.Marked x) (d : Nat) : Enters up (guarded d x) := by
  refine into ?_ (embedStem _ d)
  exact (constructorLaw ..).mpr (.inl
    ⟨rfl,fun _ => 0,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => EChain.encodeMark h false 0⟩)

theorem guardedAfter {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    after hit D (real (guarded d (EChain.view (top T)))) := by
  obtain ⟨_,a,b⟩ := (EJPrelude.after_iff _).mp (EChain.accepts ht false (d:=0) (by decide))
  apply (EJPrelude.after_iff _).mpr
  refine ⟨?_,noAdded _ a d,noAdded _ b d⟩
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp
    (into (hasNode.mpr ⟨0,EChain.self _⟩ : Has up) (hasUp (EChain.mark ht) d))
  exact ⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩

theorem guardedReflect {x y : Obj} {d e : Nat}
    (h : Enters (guarded d x) (guarded e y)) :
    Enters (EChain.raw x) (EChain.raw y) := by
  let F (z : Obj) := fork C (EChain.encode false 0 z) (leaf C)
  have bare : Enters (F x) (F y) := by
    have a : Enters (F x) (stem C e (F y)) := into (embedStem (F x) d) h
    clear h
    induction e with
    | zero => exact a
    | succ e ih =>
      obtain ⟨_,sub⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) a
      exact ih sub
  apply EChain.reflect (b:=false) (c:=false) (d:=0) (e:=0) (by simp) (by decide)
  have sub : Enters (EChain.encode false 0 x) (F x) :=
    rootChild (a:=fun i : Fin 2 => if i.val=0 then EChain.encode false 0 x else leaf C) 0
  rcases (constructorLaw ..).mp bare with ⟨_,f,_,hit⟩|⟨i,dive⟩
  · have a := hit 0
    rcases EJPrelude.twoCases (f 0) with v|v <;> rw [v] at a
    · exact a
    exact (EChain.not_stem x false 0 0 a).elim
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact into sub dive
  exact (EChain.not_stem x false 0 0 (into sub dive)).elim

end TreeThree.EKOne
