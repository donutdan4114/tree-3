import TreeThree.UnaryCubeSpine

/-! Either preserve a low arm and guard by two large stars, or put
the spine first and guard the two remaining arms by elongations.
The latter image has at most one arm containing the larger star. -/
noncomputable section
namespace TreeThree.UnaryCube
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (graft high more leaves)
open FullCode (spine spineSize spineIn spineOrder)
open GuardPair (fork forkSize)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad)
variable {k m n i j : Nat} {T U V W T' U' V' W' : Tree 1} {x y p q : Trio}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "X" => (up A)
local notation "Y" => (StarForms.Elong (k+1))
local notation "D" => (graft 2 A)

inductive Image (k : Nat) (x : Trio) : Trio → Prop where
  | low {T U V} : Both x ![T,U,V] → ¬ E (bush (k+1)) T →
      Image k x (StarTypes.low (bush (k+2)) T U V)
  | coded {T U V W} : Both x ![T,U,V] → Spine k T W →
      (¬ E (bush (k+2)) U ∨ ¬ E (bush (k+2)) V) →
      Image k x (StarTypes.low (StarForms.Elong (k+1)) W U V)

theorem choose (a : ¬ Match ![B,B,A] x) (b : ¬ Match ![X,X,X] x) :
    ∃ p, Image k x p := by
  by_cases all : High A x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    exact ⟨_,.low h m⟩
  have missing : ∃ i, ¬ E X (x i) := by
    by_contra! h
    apply b
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h 0
    · exact h 1
    exact h 2
  obtain ⟨i,m⟩ := missing
  obtain ⟨U,V,h⟩ := MixOrder.orient x i
  obtain ⟨W,w⟩ := encode m
  refine ⟨_,.coded h w ?_⟩
  by_contra! bad
  apply a
  apply TrioNext.law.trans _ h.2
  refine ⟨![1,2,0],by decide,?_⟩
  intro j
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · exact bad.1
  · exact bad.2
  exact all i

private theorem noFork (hk : 2 ≤ k) (ban : ¬ E B U) (j) : ¬ E B (stem (fork Y U) j) := by
  have noY : ¬ E B Y := StarWarm.avoid (by omega : k+1 < k+2)
    (StarWarm.noSmall (by rw [bushSize,RayShape.chainSize]; omega))
  induction j with
  | zero =>
    intro h
    change E B (fork Y U) at h
    rcases project h with ⟨f,inj,_⟩|⟨i,e⟩
    · have le : k+2 ≤ 2 := NativeChildren.finiteInjection f (fun _ _ => @inj _ _)
      omega
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
    · exact noY e
    exact ban e
  | succ j ih => exact fun e => ih (SecondLift.branchDive (by omega : 2 ≤ k+2) e)

theorem codedHigh (w : Spine k T W) (U V j) : High A (pad (low Y W U V) j) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact w.large
  · exact ProfileTrees.law.trans (highY k) (GuardPair.left _ _)
  exact ProfileTrees.law.trans (highY k) (ProfileTrees.law.trans (GuardPair.left _ _) (stemIn _ _))

theorem codedFew (hk : 2 ≤ k) (w : Spine k T W) (a : ¬ E B U ∨ ¬ E B V) (j) :
    ¬ Two B (pad (low Y W U V) j) := by
  let z := pad (low Y W U V) j
  have only (i : Fin 3) (e : E B (z i)) : (i=1 ∧ E B U) ∨ (i=2 ∧ E B V) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact ((w.miss hk).1 e).elim
    · exact .inl ⟨rfl,Classical.byContradiction fun h => noFork hk h 0 e⟩
    exact .inr ⟨rfl,Classical.byContradiction fun h => noFork hk h j e⟩
  rintro ⟨i,l,ne,s,t⟩
  rcases only i s with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
    rcases only l t with ⟨rfl,g⟩|⟨rfl,g⟩
  · exact ne rfl
  · exact a.elim (· h) (· g)
  · exact a.elim (· g) (· h)
  exact ne rfl

theorem Image.separate (hk : 2 ≤ k) (a : Image k x p) (ok : Good k y) (j : Nat) :
    ¬ Match y (pad p j) := by
  intro e
  cases a with
  | low _ m => exact (StarTypes.lowFacts m _ _ _ _).1 (ok.1.map e)
  | coded _ w g =>
    rcases ok.2 with l|r
    · exact codedFew hk w g j (l.map e)
    obtain ⟨f,inj,h⟩ := e
    obtain ⟨i,z⟩ := Finite.surjective_of_injective inj 0
    have edge := h i
    rw [z] at edge
    obtain ⟨b,t,d⟩ := w.miss hk
    rcases r i with u|u|u
    · exact b (ProfileTrees.law.trans u edge)
    · exact t (ProfileTrees.law.trans u edge)
    exact d (ProfileTrees.law.trans u edge)

private theorem codedCompare (hk : 2 ≤ k) (w : Spine k T W) (w' : Spine k T' W')
    (l : Both x ![T,U,V]) (r : Both y ![T',U',V'])
    (e : Match (pad (low Y W U V) i) (pad (low Y W' U' V') j)) : Match x y := by
  obtain ⟨f,inj,s⟩ := e
  have miss := (w'.miss hk).2.1
  have z : f 0 = 0 := by
    obtain ⟨n,h⟩ := Finite.surjective_of_injective inj 0
    have m := s n
    rw [h] at m
    rcases (by decide : ∀ n : Fin 3, n=0 ∨ n=1 ∨ n=2) n with rfl|rfl|rfl
    · exact h
    · exact (miss (ProfileTrees.law.trans (GuardPair.left Y U) m)).elim
    exact (miss (ProfileTrees.law.trans (GuardPair.left Y V)
      (ProfileTrees.law.trans (stemIn _ i) m))).elim
  have a := s 0
  rw [z] at a
  apply l.wrap r (w.reflect w' a)
  have g := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have t := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have h := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have v := s 1
  have q := s 2
  rcases (by omega : (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 1)) with ⟨p,u⟩|⟨p,u⟩
  · rw [p] at v
    rw [u] at q
    exact .inl ⟨GuardPair.cancel v,stemCancel q⟩
  rw [p] at v
  rw [u] at q
  exact .inr ⟨stemCancel (j:=0) (k:=j) («A»:=Y) v,stemCancel (j:=i) (k:=0) («A»:=Y) q⟩

theorem Image.reflect (hk : 2 ≤ k) (a : Image k x p) (b : Image k y q)
    (e : Match (pad p i) (pad q j)) : Match x y := by
  cases a with
  | @low T U V l m =>
    cases b with
    | low r n => exact StarTypes.lowCompare (more (Nat.le_succ _)) n l r e
    | coded _ w g =>
      exact (codedFew hk w g j ((StarTypes.lowFacts m B U V i).2.map e)).elim
  | @coded T U V W l w _ =>
    cases b with
    | low _ n => exact ((StarTypes.lowFacts n _ _ _ _).1 ((codedHigh w U V i).map e)).elim
    | coded r w' _ => exact codedCompare hk w w' l r e

#print axioms choose
#print axioms codedFew
#print axioms Image.separate
#print axioms Image.reflect
end TreeThree.UnaryCube
end
