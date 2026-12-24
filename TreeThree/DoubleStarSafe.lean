import TreeThree.DoubleStarBack

/-! None of the five new initial moves can enter a replay image. -/
noncomputable section
namespace TreeThree.DoubleStar
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up upIn upSize extend)
open StarWarm (A B J high fitsA more leaves)
open GuardPair (fork left forkSize)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open StarSpare (High)
open StarTypes (Two low)
open MixOrder (Both)
open JointPack (Marked)
open ChoiceArm (χ fits)
variable {k n m i s t : Nat} {b c : Bool} {T U V W T' U' V' W' : Tree 1}
  {x y z p q : Trio} {xs ys pre : List Trio}

open FiveRows (side rows)

theorem forms (h : p ∈ rows k) :
    p = ![B k,B k,A k] ∨ p = ![J k,J k,J k] ∨
      ∃ W, p = ![W,J k,J k] ∧ E (B k) W ∧
        (W = bush (k+3) ∨ W = wrap (B k) ∨ W = side k) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_,h,more (by omega),.inl rfl⟩)
  · exact .inr (.inr ⟨_,h,ProfileTrees.law.trans (upIn _) (upIn _),.inr (.inl rfl)⟩)
  exact .inr (.inr ⟨_,h,RayShape.child ![B k,RayShape.tip,RayShape.tip] 0,.inr (.inr rfl)⟩)

theorem two (k) : Two (B k) ![B k,B k,A k] :=
  ⟨0,1,by decide,ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩

theorem introRows (h : p ∈ rows k) :
    High (A k) p ∧ (Two (B k) p ∨ Marked k p) := by
  have either : p = ![B k,B k,A k] ∨ Marked k p := by
    rcases forms h with rfl|rfl|⟨W,rfl,w,_⟩
    · exact .inl rfl
    · exact .inr fun i => .inr (JointWarm.allJ _ i)
    right
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact .inl w
    · exact .inr (ProfileTrees.law.refl _)
    exact .inr (ProfileTrees.law.refl _)
  rcases either with rfl|m
  · refine ⟨?_,.inl (two k)⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact fitsA _
    · exact fitsA _
    exact ProfileTrees.law.refl _
  exact ⟨allHigh m,.inr m⟩

theorem Star.safe (hk : 6 ≤ k) (a : Star k x n T V) (h : q ∈ rows k) :
    ¬ Match q ![χ k n b,T,V] := by
  intro e
  rcases forms h with rfl|rfl|⟨W,rfl,w,z⟩
  · exact a.few b ((two _).map e)
  · have j : High (J k) ![J k,J k,J k] := JointWarm.allJ k
    exact ChoiceArm.noJ hk (j.map e 0)
  obtain ⟨f,_,g⟩ := e
  have s := g 0
  rw [a.only (ProfileTrees.law.trans w s)] at s
  rcases z with rfl|rfl|rfl
  · exact ChoiceArm.noBig hk s
  · exact ChoiceArm.noUpB hk s
  exact ChoiceArm.noTriple hk s

theorem Image.safe (hk : 6 ≤ k) (a : Image k x p) (h : q ∈ rows k) : ¬ Match q p := by
  intro e
  cases a with
  | low _ m => exact (JointQuiet.lowFacts m _ _).1 ((introRows h).1.map e)
  | raw _ l r s t =>
    have info := rawFacts hk l r s t
    exact (introRows h).2.elim (fun b => info.few (b.map e)) (fun b => info.miss (b.map e))
  | star _ r => exact r.safe hk h e

theorem Image.legal (hk : 6 ≤ k) (a : Image k x p) (ok : Three x) : Three p := by
  have big : 3 ≤ (A k).n := by rw [aSize]; omega
  have allow {p : Trio} (one : High (A k) p) : Three p :=
    fun i => big.trans (ProfileTrees.mono (one i))
  cases a with
  | low g m => exact UnaryCube.Image.legal (by omega) (.low g m) ok
  | raw _ l r s t => exact allow (rawFacts hk l r s t).all
  | star b r => exact allow (allHigh (r.mark b))

#print axioms forms
#print axioms two
#print axioms introRows
#print axioms Star.safe
#print axioms Image.safe
#print axioms Image.legal
end TreeThree.DoubleStar
end
