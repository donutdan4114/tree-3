import TreeThree.SlotTypes

/-! The upper arm must match its counterpart. The two possible pairs
of middle arms have incompatible sizes in both directions. -/
noncomputable section
namespace TreeThree.Slot
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up bushSize upSize child)
open StarWarm (A B X J graft leaves more)
open QuadPhase (Trio Match cost Play)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low pair)
open GuardPair (fork)
open TrioMore (Three)
variable {k s t n : Nat} {C F L T U V W T' U' V' W' : Tree 1}
variable {x y p q : Trio} {xs : List Trio}

theorem HighOne.project (a : HighOne k x) (b : HighOne k y) (e : Match x y) :
    E (x 2) (y 2) ∧
      ((E (x 0) (y 0) ∧ E (x 1) (y 1)) ∨ (E (x 0) (y 1) ∧ E (x 1) (y 0))) := by
  obtain ⟨f,inj,h⟩ := e
  have z := b.fixed (ProfileTrees.law.trans a.2.2.2 (h 2))
  have g := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have t := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have l := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have u := h 0
  have v := h 1
  have w := h 2
  rw [z] at w
  refine ⟨w,?_⟩
  rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0)) with ⟨p,q⟩|⟨p,q⟩
  · rw [p] at u
    rw [q] at v
    exact .inl ⟨u,v⟩
  rw [p] at u
  rw [q] at v
  exact .inr ⟨u,v⟩

private theorem small (k) : (A k).n < (X k).n := by rw [X,upSize]; omega

private theorem lowAbsent (m : ¬ E (A k) L) (U V) :
    ¬ High (A k) (low (B k) L U V) ∧ Two (B k) (low (B k) L U V) :=
  ⟨fun h => m (h 0),1,2,by decide,GuardPair.left _ _,GuardPair.left _ _⟩

theorem Image.reflect (hk : 6 ≤ k) (c : E (A k) C) (ban : ¬ E (B k) C)
    (f : E (B k) F) (a : Image k C F x p) (b : Image k C F y q)
    (e : Match p q) : Match x y := by
  cases a with
  | @low L U V g m =>
    have big := (lowAbsent m U V).2.map e
    cases b with
    | low h l => exact StarTypes.lowCompare (j:=0) (k:=0) (StarWarm.fitsA _) l g h e
    | whole _ => exact ((wholeOne f _).few big).elim
    | pair _ u v _ _ => exact ((pairOne hk c ban u v _).few big).elim
  | whole _ =>
    have p := wholeOne f x
    cases b with
    | low _ l => exact ((lowAbsent l _ _).1 (p.1.map e)).elim
    | whole h => exact StarSpare.unpack h (p.project (wholeOne f y) e).1
    | @pair W U V _ u v _ _ =>
      have q := pairOne hk c ban u v W
      rcases (p.project q e).2 with ⟨s,_⟩|⟨_,s⟩ <;>
        exact (StarWarm.noSmall (small k) s).elim
  | @pair W U V g u v _ _ =>
    have p := pairOne hk c ban u v W
    have miss := StarWarm.noSmall (larger c U V)
    cases b with
    | low _ l => exact ((lowAbsent l _ _).1 (p.1.map e)).elim
    | whole _ =>
      rcases (p.project (wholeOne f y) e).2 with ⟨_,s⟩|⟨_,s⟩ <;>
        exact (miss s).elim
    | @pair W' U' V' h u' v' a' b' =>
      obtain ⟨w,r⟩ := p.project (pairOne hk c ban u' v' W') e
      apply g.wrap h (GuardPair.cancel w)
      rcases r with ⟨_,s⟩|⟨_,s⟩
      · exact MixPair.reflect a' b' s
      exact (StarWarm.noSmall ((small k).trans (larger c U V)) s).elim

private theorem firstMissing (hk : 6 ≤ k) (h : HighOne k p)
    (z : p 0 = A k ∨ p 0 = X k) (ok : UnaryCube.Good k y) : ¬ Match y p := by
  intro e
  rcases ok.2 with a|a
  · exact h.few (a.map e)
  obtain ⟨f,inj,s⟩ := e
  obtain ⟨i,r⟩ := Finite.surjective_of_injective inj 0
  have edge := s i
  rw [r] at edge
  have noJ : ¬ E (StarForms.Elong (k+1)) (p 0) := by
    rcases z with b|b <;> rw [b]
    · exact StarWarm.noSmall (by rw [StarForms.elongatedSize (by omega),A]; omega)
    exact (MixedWarm.kitY hk).mn
  have noD : ¬ E (graft 2 (A k)) (p 0) := by
    apply StarWarm.noSmall
    rw [StarWarm.price]
    rcases z with b|b <;> rw [b]
    · omega
    rw [X,upSize]
    omega
  rcases a i with m|m|m
  · exact h.2.1 (ProfileTrees.law.trans m edge)
  · exact noJ (ProfileTrees.law.trans m edge)
  exact noD (ProfileTrees.law.trans m edge)

theorem Image.separate (hk : 6 ≤ k) (c : E (A k) C) (ban : ¬ E (B k) C)
    (f : E (B k) F) (a : Image k C F x p) (ok : UnaryCube.Good k y) :
    ¬ Match y p := by
  cases a with
  | low _ m => exact fun e => (lowAbsent m _ _).1 (ok.1.map e)
  | whole _ => exact firstMissing hk (wholeOne f _) (.inr rfl) ok
  | pair _ u v _ _ => exact firstMissing hk (pairOne hk c ban u v _) (.inl rfl) ok

theorem Image.legal (hk : 6 ≤ k) (c : E (A k) C) (ban : ¬ E (B k) C)
    (f : E (B k) F) (a : Image k C F x p) (ok : Three x) : Three p := by
  have big : 3 ≤ (A k).n := by rw [A,bushSize]; omega
  cases a with
  | @low L U V g _ =>
    obtain ⟨r,inj,h⟩ := g.1
    obtain ⟨i,e⟩ := Finite.surjective_of_injective inj 0
    have edge := h i
    rw [e] at edge
    intro j
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact (ok i).trans (ProfileTrees.mono edge)
    · exact GuardPair.forkBig _ _
    exact GuardPair.forkBig _ _
  | whole _ => exact fun i => big.trans (ProfileTrees.mono ((wholeOne f x).1 i))
  | pair _ u v _ _ =>
    exact fun i => big.trans (ProfileTrees.mono ((pairOne hk c ban u v _).1 i))

#print axioms HighOne.project
#print axioms Image.reflect
#print axioms Image.separate
#print axioms Image.legal
end TreeThree.Slot
end
