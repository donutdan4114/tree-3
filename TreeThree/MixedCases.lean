import TreeThree.StarForms

/-! Partition the suffix after the three stars and a mixed pair of
nonstar extensions. The order of the arms is chosen separately for
each suffix move. -/
noncomputable section
namespace TreeThree.MixedCases
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up upSize)
open StarWarm (leaves)
open StarForms (Elong)
open FullCode (full)
open QuadPhase (Trio Match)
open MixOrder (Both)
open StarSpare (High)
variable {M N T U V W : Tree 1} {x : Trio} {d : Nat}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "D" => (full leaves 2)

inductive Kind (M : Tree 1) (x : Trio) : Prop
  | low {L U V} : Both x ![L,U,V] → ¬ E A L → Kind M x
  | plain {T U V} : Both x ![T,U,V] → ¬ E D T → ¬ E B U → ¬ E B V → Kind M x
  | fixed {W V} : Both x ![A,V,W] → ¬ E B V → Kind M x
  | free {W U V} : Both x ![U,V,W] → ¬ E B U → ¬ E B V →
      (A).n < U.n → (A).n < V.n → ¬ E M U → ¬ E M V → E A U → E A V → Kind M x

private theorem fitBoth (hd : 2 ≤ d) :
    E (up (bush d)) (full d 2) ∧ E (Elong d) (full d 2) := by
  rw [show 2 = 1+1 by rfl,full]
  constructor
  · exact RayShape.align (fun _ => ⟨0,by omega⟩)
      (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => ProfileTrees.law.refl _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  apply RayShape.align id Function.injective_id
  intro i
  cases i using Fin.cases with
  | zero => exact RayShape.anyBush (fun _ : Fin (j+1) => RayShape.tip) (by omega : 1 ≤ j+1)
  | succ _ => exact RayShape.tipIn _

theorem fit (cases : (M = up A ∧ N = Elong leaves) ∨ (M = Elong leaves ∧ N = up A)) :
    E M D ∧ E N D ∧ M.n = (A).n+1 := by
  obtain ⟨l,r⟩ := fitBoth (by decide : 2 ≤ leaves)
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,r,by rw [upSize,Nat.add_comm]⟩
  exact ⟨r,l,StarForms.elongatedSize (by decide)⟩

/-- A strict middle arm has an intermediate one-vertex extension.
It cannot be the star with one extra leaf. -/
private theorem strict (big : 2 ≤ d) (cases : (M = up (bush d) ∧ N = Elong d) ∨ (M = Elong d ∧ N = up (bush d)))
    (high : E (bush d) T) (ban : ¬ E (bush (d+1)) T) (large : (bush d).n < T.n) : E M T ∨ E N T := by
  obtain ⟨a⟩ := high
  obtain ⟨V,sz,into,out,_⟩ := MarkedPruning.interpolate a (Nat.le_succ _) large
  have back {U : Tree 1} (e : E V U) (size : U.n = (bush d).n+1) : E U T :=
    ProfileTrees.law.trans (TrioNext.reverse e (sz.trans size.symm)) ⟨out⟩
  have h : E (up (bush d)) T ∨ E (Elong d) T := by
    rcases StarForms.classify big ⟨into⟩ sz with b|l|r
    · exact (ban (back b (by rw [bushSize,bushSize,Nat.add_assoc]))).elim
    · exact .inl (back l (by rw [upSize,Nat.add_comm]))
    exact .inr (back r (StarForms.elongatedSize big))
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

private theorem turn (a : Both x ![W,U,V]) : Both x ![U,V,W] := by
  have h := MixOrder.both (x:=![W,U,V]) (y:=![U,V,W]) (f:=![1,2,0]) (by decide)
    (by intro i; rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl)
  exact ⟨TrioNext.law.trans a.1 h.1,TrioNext.law.trans h.2 a.2⟩

private theorem swap (a : Both x ![U,V,W]) : Both x ![V,U,W] := by
  have h := MixOrder.both (x:=![U,V,W]) (y:=![V,U,W]) (f:=![1,0,2]) (by decide)
    (by intro i; rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl)
  exact ⟨TrioNext.law.trans a.1 h.1,TrioNext.law.trans h.2 a.2⟩

private theorem equal (a : Both x ![U,V,W]) (u : E A U) (small : U.n ≤ (A).n)
    (v : ¬ E B V) : Kind M x := by
  have back := TrioNext.reverse u (le_antisymm (ProfileTrees.mono u) small)
  refine Kind.fixed (W:=W) (V:=V) ⟨?_,?_⟩ v
  · exact TrioNext.law.trans a.1 (MixOrder.vec back (ProfileTrees.law.refl _) (ProfileTrees.law.refl _))
  exact TrioNext.law.trans (MixOrder.vec u (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)) a.2

private theorem cannot (both : Both x ![U,V,W]) (bad : ¬ Match ![M,M,N] x)
    (alt : E M V ∨ E N V) (l : E M W) (r : E N W) : ¬ E M U := by
  intro m
  apply bad
  apply TrioNext.law.trans _ both.2
  rcases alt with h|h
  · exact MixOrder.vec m h r
  exact MixOrder.either m (.inr ⟨l,h⟩)

theorem choose (cases : (M = up A ∧ N = Elong leaves) ∨ (M = Elong leaves ∧ N = up A))
    (a : ¬ Match StarChoice.candidate x) (b : ¬ Match ![M,M,N] x) : Kind M x := by
  by_cases all : High A x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    exact .low h m
  obtain ⟨l,r,_⟩ := fit cases
  by_cases upper : ∃ i, E B (x i)
  swap
  · have someMiss : ∃ i, ¬ E D (x i) := by
      by_contra! h
      apply b
      refine ⟨id,Function.injective_id,?_⟩
      intro i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · exact ProfileTrees.law.trans l (h 0)
      · exact ProfileTrees.law.trans l (h 1)
      exact ProfileTrees.law.trans r (h 2)
    obtain ⟨i,m⟩ := someMiss
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    obtain ⟨p,_,g⟩ := h.2
    exact .plain h m (fun e => upper ⟨_,ProfileTrees.law.trans e (g 1)⟩)
      (fun e => upper ⟨_,ProfileTrees.law.trans e (g 2)⟩)
  obtain ⟨i,e⟩ := upper
  obtain ⟨U,V,h⟩ := MixOrder.orient x i
  have high := all.map h.1
  have u : E A U := high 1
  have v : E A V := high 2
  have left : ¬ E B U := fun g => a (TrioNext.law.trans (MixOrder.vec e g v) h.2)
  have right : ¬ E B V := fun g =>
    a (TrioNext.law.trans (MixOrder.either e (.inr ⟨g,u⟩)) h.2)
  by_cases contains : E D (x i)
  swap
  · exact .plain h contains left right
  have order := turn h
  by_cases su : U.n ≤ (A).n
  · exact equal order u su right
  by_cases sv : V.n ≤ (A).n
  · exact equal (swap order) v sv left
  have lu := lt_of_not_ge su
  have lv := lt_of_not_ge sv
  have mw := ProfileTrees.law.trans l contains
  have nw := ProfileTrees.law.trans r contains
  have big : 2 ≤ leaves := by decide
  exact .free order left right lu lv
    (cannot order b (strict big cases v right lv) mw nw)
    (cannot (swap order) b (strict big cases u left lu) mw nw) u v

#print axioms fit
#print axioms choose
end TreeThree.MixedCases
end
