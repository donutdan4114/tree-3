import TreeThree.SixReplay
import TreeThree.SixClassChoice

/-! After the double stem, every large tag under a green root is a
direct child. If G(z,K) is also absent, all other children avoid K.
Replacing each z by K in this forest reflects comparisons, even when
K does not enter z. -/
namespace TreeThree.SevenArms
open NativeBranches FundingShapes EJ
open DModel (Obj raw)
open T5 (Good Setup)
open EChain (tag)
open Small (E)

variable {p q Y : Small.Bi} {a w y z K A D : Bi} {x u : Obj}

def Arm (z K A : Bi) := Same z A ∨ (¬ Enters z A ∧ ¬ Enters K A)

open Classical in
noncomputable def swap (z K A : Bi) := if Enters z A then K else A

noncomputable def crop (z K : Bi) : Obj → Bi
  | .one xs => graft C (fun i => swap z K (raw (xs i)))
  | _ => K

def Row (z K : Bi) : Obj → Prop
  | .one xs => (∃ i, Enters z (raw (xs i))) ∧ ∀ i, Arm z K (raw (xs i))
  | .bare => Enters (leaf B) z
  | .blue T _ => Enters (unary B T) z

theorem rev (e : Enters A D) (len : A.nodes.length = D.nodes.length) : Enters D A :=
  (NativeBranches.exact ..).mpr (DUnique.reverse ((NativeBranches.exact ..).mp e) len)

theorem sub (sm : K.nodes.length = 2) (edge : Enters (tag 1) z)
    (no : ¬ Enters K A) (h : Enters A K) : Enters A z := by
  have le := EChain.mono h
  have ne : A.nodes.length ≠ K.nodes.length := fun eq => no (rev h eq)
  obtain ⟨k,e⟩ : ∃ k, Enters (leaf k) A := by
    by_cases b : Has A
    · exact ⟨B,b⟩
    exact ⟨C,DModel.green b⟩
  have l : (leaf k).nodes.length = 1 := rfl
  have lo := EChain.mono e
  exact into (rev e (by omega)) (into (SixThin.leafTag k) edge)

theorem order (sm : K.nodes.length = 2) (edge : Enters (tag 1) z)
    (ha : Arm z K A) (hd : Arm z K D)
    (cmp : Enters (swap z K A) (swap z K D)) : Enters A D := by
  unfold swap at cmp
  rcases ha with h|h <;> rcases hd with g|g
  · exact into h.2 g.1
  · rw [if_pos h.1,if_neg g.1] at cmp
    exact (g.2 cmp).elim
  · rw [if_neg h.1,if_pos g.1] at cmp
    exact into (sub sm edge h.2 cmp) g.1
  rwa [if_neg h.1,if_neg g.1] at cmp

theorem up (A : Bi) : Enters A (unary C A) := rootChild (a:=fun _ : Fin 1 => A) 0

theorem rise {n : Nat} {xs : Fin n → Bi} {i : Fin n} (e : Enters A (xs i)) :
    Enters (unary C A) (graft C xs) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim
    (α:=Fin 1) _ _,fun _ => e⟩)

theorem narrow (sz : z.nodes.length = 4) (sm : K.nodes.length = 2) (h : Arm z K A) :
    ¬ Enters z (swap z K A) ∧ ¬ Enters (unary C K) (swap z K A) := by
  unfold swap
  rcases h with h|h
  · rw [if_pos h.1]
    constructor <;> intro e <;> have le := EChain.mono e
    · omega
    rw [T5.unarySize] at le
    omega
  rw [if_neg h.1]
  exact ⟨h.1,fun e => h.2 (into (up _) e)⟩

theorem direct (s : Setup p q a (unary B w) y) (side : p = DGoal.F ∨ p = DGoal.L)
    (hp : PayloadCode.Free p x) (hy : PayloadCode.Free (real (unary B y)) x)
    (high : ¬ Enters (unary C (unary B w)) (raw x))
    (has : Enters (unary B w) (raw x)) : Enters (raw x) (unary B w) := by
  cases x with
  | bare => exact s.blue
  | blue T h =>
    exact SixClass.smallBlue s side h hp (fun e => hy ((NativeBranches.exact ..).mp e))
  | one xs =>
    rw [raw] at has
    rcases (constructorLaw ..).mp has with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    exact (high (rise (xs:=fun j => raw (xs j)) d)).elim

theorem make (s : Setup p q a (unary B w) y) (side : p = DGoal.F ∨ p = DGoal.L)
    (hp : PayloadCode.Free p x) (hy : PayloadCode.Free (real (unary B y)) x)
    (high : ¬ Enters (T5.high (unary B w)) (raw x))
    (ban : ¬ Enters (T5.pair (unary B w) K) (raw x))
    (has : Enters (unary B w) (raw x)) : Row (unary B w) K x := by
  cases x with
  | bare => exact s.blue
  | blue T h =>
    exact SixClass.smallBlue s side h hp (fun e => hy ((NativeBranches.exact ..).mp e))
  | one xs =>
    rw [raw] at has
    rcases (constructorLaw ..).mp has with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    refine ⟨⟨i,d⟩,fun j => ?_⟩
    by_cases hj : Enters (unary B w) (raw (xs j))
    · exact .inl ⟨hj,direct s side (PayloadCode.childFree hp j) (PayloadCode.childFree hy j)
        (fun e => high (rise (xs:=fun l => raw (xs l)) e)) hj⟩
    have ne : i ≠ j := by rintro rfl; exact hj d
    exact .inr ⟨hj,fun e => ban (SixThin.pairIn (xs:=fun l => raw (xs l)) ne d e)⟩

theorem child (h : Enters z A) : Enters K (swap z K A) := by
  rw [swap,if_pos h]
  exact EChain.self _

theorem reflect (sz : z.nodes.length = 4) (sm : K.nodes.length = 2) (edge : Enters (tag 1) z)
    (hx : Row z K x) (hu : Row z K u) (mark : Enters z (raw u))
    (cmp : Enters (crop z K x) (crop z K u)) : Enters (raw x) (raw u) := by
  cases x with
  | bare | blue => exact into hx mark
  | one xs =>
    obtain ⟨⟨i,h⟩,arms⟩ := hx
    have first : Enters (unary C K) (crop z K (.one xs)) :=
      rise (xs:=fun j => swap z K (raw (xs j))) (child h)
    have small : ¬ Enters (unary C K) K := by
      intro e
      have le := EChain.mono e
      rw [T5.unarySize] at le
      omega
    cases u with
    | bare | blue => exact (small (into first cmp)).elim
    | one ys =>
      rw [crop,crop] at cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨j,d⟩
      · exact (constructorLaw ..).mpr (.inl ⟨rfl,f,inj,
          fun i => order sm edge (arms i) (hu.2 (f i)) (sub i)⟩)
      exact ((narrow sz sm (hu.2 j)).2 (into first d)).elim

#print axioms order
#print axioms make
#print axioms reflect
end TreeThree.SevenArms
