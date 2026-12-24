import TreeThree.DoubleStarBase

/-! Reflection between different original moves, including the
separation between the raw and marked images. -/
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

theorem rawBack (hk : 6 ≤ k) (a : Both x ![T,U,V]) (d : Both y ![T',U',V'])
    (miss : ¬ E (J k) T')
    (e : Match (low (J k) (wrap T) U V) (low (J k) (wrap T') U' V')) : Match x y := by
  obtain ⟨f,inj,s⟩ := e
  have z : f 0 = 0 := by
    obtain ⟨i,h⟩ := Finite.surjective_of_injective inj 0
    have g := s i
    rw [h] at g
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact (liftJ hk miss (ProfileTrees.law.trans (left _ U) g)).elim
    exact (liftJ hk miss (ProfileTrees.law.trans (left _ V) g)).elim
  obtain ⟨h,l⟩ := fixed inj z s
  apply a.wrap d (GuardPair.down (GuardPair.down h))
  rcases l with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨GuardPair.cancel u,GuardPair.cancel v⟩
  exact .inr ⟨GuardPair.cancel u,GuardPair.cancel v⟩

theorem rawStar (hk : 6 ≤ k) (h : E (A k) T) :
    ¬ Match (low (J k) (wrap T) U V) ![χ k n b,T',V'] := by
  rintro ⟨f,inj,s⟩
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj 0
  have g := s i
  rw [e] at g
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ChoiceArm.noUpA hk (ProfileTrees.law.trans (extend (extend h)) g)
  · exact ChoiceArm.noJ hk (ProfileTrees.law.trans (left _ U) g)
  exact ChoiceArm.noJ hk (ProfileTrees.law.trans (left _ V) g)

theorem Image.reflect (hk : 6 ≤ k) (a : Image k x p) (d : Image k y q)
    (e : Match p q) : Match x y := by
  cases a with
  | @low T U V l m =>
    have big := (JointQuiet.lowFacts m U V).2.map e
    cases d with
    | low h n => exact StarTypes.lowCompare (j:=0) (k:=0) (fitsA _) n l h e
    | raw _ r s t u => exact ((rawFacts hk r s t u).few big).elim
    | star b h => exact (h.few b big).elim
  | raw l r s t u =>
    have a := rawFacts hk r s t u
    cases d with
    | low _ h => exact ((JointQuiet.lowFacts h _ _).1 (a.all.map e)).elim
    | raw h _ _ n _ => exact rawBack hk l h n e
    | star b h => exact (rawStar hk r e).elim
  | star b h =>
    cases d with
    | low _ m => exact ((JointQuiet.lowFacts m _ _).1 ((allHigh (h.mark b)).map e)).elim
    | raw _ r s t u => exact ((rawFacts hk r s t u).miss ((h.mark b).map e)).elim
    | star c g =>
      obtain ⟨u,v⟩ := g.project e
      exact h.orient.wrap g.orient (more (Nat.add_le_add_left (ChoiceArm.reflect u) _)) v

theorem Image.price (a : Image k x p) : cost p ≤ cost x+(2*k+10) := by
  cases a with
  | low l m =>
    rw [StarTypes.low,cost3,forkSize,forkSize,bSize,l.price]
    omega
  | raw l _ _ _ _ =>
    rw [StarTypes.low,cost3,wrap,upSize,upSize,forkSize,forkSize,jSize,l.price]
    omega
  | star b h => have := h.small b; omega

#print axioms rawBack
#print axioms rawStar
#print axioms Image.reflect
#print axioms Image.price
end TreeThree.DoubleStar
end
