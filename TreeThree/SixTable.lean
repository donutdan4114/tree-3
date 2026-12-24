import TreeThree.SixCompare

/-! Check the answer to each question for all six input rows. -/
noncomputable section
namespace TreeThree.SixTests
open TreeResearch
open ProfileTrees (E)
open StarWarm (A B X J leaves)
open RayShape (bush bushSize up upSize)
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open SixList (Index row)
variable {k : Nat} {r : Index} {i j : Fin 3} {x y : Trio} {xs : List Trio}

abbrev Tags := Fin 3 → Fin 5

def source : Index → Tags
  | .inl i => ![![3,3,3],![1,2,2],![1,2,3],![1,3,3]] i
  | .inr i => ![![0,2,4],![0,3,4]] i

def target : Fin 3 → Tags := ![![3,1,2],![0,1,4],![3,2,2]]

def answers : Index → Fin 3 → Bool
  | .inl i => ![![false,false,false],![false,true,false],
    ![true,true,false],![false,false,true]] i
  | .inr i => ![![true,false,false],![true,false,true]] i

def test (a b : Tags) :=
  ∃ i j k : Fin 3, Function.Injective (![i,j,k] : Fin 3 → Fin 3) ∧
    hit (a 0) (b i) = true ∧ hit (a 1) (b j) = true ∧ hit (a 2) (b k) = true

instance (a b : Tags) : Decidable (test a b) := by unfold test; infer_instance

def put (k : Nat) (a : Tags) : Trio := fun i => arm k (a i).castSucc

def ask (k : Nat) (b : Tags) : Trio := fun i => arm k (b i).succ

theorem link (hk : 6 ≤ k) (a b : Tags) :
    Match (put k a) (ask k b) ↔ test a b := by
  constructor
  · rintro ⟨f,inj,e⟩
    have eq : (![f 0,f 1,f 2] : Fin 3 → Fin 3) = f := by
      funext i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
    exact ⟨f 0,f 1,f 2,eq.symm ▸ inj,(compare hk _ _).mp (e 0),
      (compare hk _ _).mp (e 1),(compare hk _ _).mp (e 2)⟩
  rintro ⟨i,j,l,inj,h,g,v⟩
  refine ⟨![i,j,l],inj,?_⟩
  intro u
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) u with rfl|rfl|rfl
  · exact (compare hk _ _).mpr h
  · exact (compare hk _ _).mpr g
  exact (compare hk _ _).mpr v

theorem lookup (r : Index) (j : Fin 3) :
    test (source r) (target j) ↔ answers r j = true := by
  revert r j
  decide +kernel

theorem outside (j : Fin 3) : ¬ test ![1,1,0] (target j) := by
  revert j
  decide +kernel

theorem distinct (r s : Index) (h : ∀ j, answers r j = answers s j) : r = s := by
  revert r s
  decide

#print axioms lookup
#print axioms outside
#print axioms distinct
#print axioms link
end TreeThree.SixTests
end
