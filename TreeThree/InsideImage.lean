import TreeThree.InsideTags

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open MixPair (pack packSize)
open StrictSeeds (pair)
variable {i j : Fin 4} {p q : Nat}

structure Codes (n : Nat) where
  f : Fin 4 → Tree 1 → Tree 1
  spec : ∀ i, i ≠ 0 → ∀ T, Big (n+1) T → ¬ E (form n i) T →
    Clear n (f i T) ∧ (f i T).n ≤ 4*T.n
  back : ∀ i, i ≠ 0 → ∀ T V, Big (n+1) T → ¬ E (form n i) T →
    Big (n+1) V → ¬ E (form n i) V → E (f i T) (f i V) → E T V

theorem bundle (h : ∀ i : Fin 4, i ≠ 0 → Coding n (form n i)) : Nonempty (Codes n) := by
  classical
  let f (i : Fin 4) := if hi : i ≠ 0 then (h i hi).existsCode.choose else id
  refine ⟨⟨f,fun i hi => ?_,fun i hi => ?_⟩⟩
  · simpa only [f,dif_pos hi] using (h i hi).existsCode.choose_spec.1
  simpa only [f,dif_pos hi] using (h i hi).existsCode.choose_spec.2

structure Box where
  index : Fin 4
  left : Tree 1
  right : Tree 1

def out (n : Nat) (b : Box) (j : Nat) : Trio :=
  row (n+1) (label n b.index b.left j) b.right

inductive Image (c : Codes n) (x : Trio) : Box → Prop
  | single {i : Fin 4} {T V} (nz : i ≠ 0) (g : Both x (row (n+1) T V))
      (t : Big (n+1) T) (v : Big (n+1) V) (miss : ¬ E (form n i) T) :
      Image c x ⟨i,c.f i T,fork (spike n) V⟩
  | both {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (l : ¬ E (spike n) T) (r : ¬ E (spike n) V) :
      Image c x ⟨0,tip,pack (spike n) T V⟩

theorem swap (g : Both x (row (n+1) T V)) : Both x (row (n+1) V T) := by
  exact ⟨TrioNext.law.trans g.1 (MixOrder.either (ProfileTrees.law.refl _)
    (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
    (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)) g.2⟩

theorem choose (c : Codes n) (nz : j ≠ 0)
    (a : Large (n+1) x) (avoid : ¬ Match (pair n i j) x) : ∃ b, Image c x b := by
  obtain ⟨T,V,g,t,v,_⟩ := a.1.orient
  obtain ⟨p,q⟩ := (MiddleSingle.tall g).mp a.2
  have m : Big (n+1) T := ⟨t,p⟩
  have u : Big (n+1) V := ⟨v,q⟩
  by_cases h : E (form n j) T
  · by_cases z : E (form n j) V
    · have miss : ¬ E (form n i) T :=
        fun w => avoid (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) w z) g.2)
      by_cases i0 : i = 0
      · subst i
        exact ⟨_,.both g m u miss (fun w => avoid (TrioNext.law.trans
          (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨w,h⟩)) g.2))⟩
      exact ⟨_,.single i0 g m u miss⟩
    exact ⟨_,.single nz (swap g) u m z⟩
  exact ⟨_,.single nz g m u h⟩

variable {c : Codes n} {b a : Box}

theorem Image.valid (hn : 5 ≤ n) (h : Image c x b) :
    Clear n b.left ∧ Big (n+1) b.right ∧ E (spike n) b.right := by
  have s : Big (n+1) (spike n) := StrictSeeds.valid hn 0
  have hk : 6 ≤ n+1 := by omega
  cases h with
  | @single i T V nz _ t v miss =>
    exact ⟨(c.spec _ nz _ t miss).1,
      ⟨MiddlePacket.forkMid hk s.1 v.1.2,by
        change n+1+3 < (fork (spike n) V).n
        rw [forkSize]; have := s.2; omega⟩,GuardPair.left _ _⟩
  | @both T V _ t v _ _ =>
    exact ⟨tiny hn (by exact RayShape.tipSize.le.trans (by decide)),
      ⟨MiddlePacket.packMid hk s.1 t.1.2 v.1.2,by
        change n+1+3 < (pack (spike n) T V).n
        rw [packSize]; have := s.2; omega⟩,
      RayShape.child ![spike n,T,V] 0⟩

theorem Image.bound (h : Image c x b) : cost (out n b p) ≤ 4*cost x + 10*(n+4) + p := by
  have s := (markerSizes n).1
  cases h with
  | single nz g t v miss =>
    have z := (c.spec _ nz _ t miss).2
    simp only [out,row,cost3,labelSize,forkSize,Both.price g,bSize,s]
    omega
  | both g _ _ _ _ =>
    simp only [out,row,cost3,labelSize,packSize,Both.price g,bSize,s,RayShape.tipSize]
    omega

#print axioms bundle
#print axioms swap
#print axioms choose
#print axioms Image.valid
#print axioms Image.bound
end TreeThree.Inside
end
