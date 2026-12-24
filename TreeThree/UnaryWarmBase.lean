import TreeThree.UnaryCubeTypes
import TreeThree.PrefixReplay

/-! A four-way choice on one arm. Three one-vertex extensions
of D precede a variable branch beside A and a single leaf. -/
noncomputable section
namespace TreeThree.UnaryWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip tipIn child up upIn bush bushSize upSize tipSize project align)
open StarWarm (A B J X opening graft price smallNo noSmall high mapped more leaves)
open QuadPhase (Trio cost Play Match)
open UnaryCube (Good)
variable {k i j n s : Nat} {T U V W : Tree 1} {x y : Trio}

def D (k : Nat) := graft 2 (A k)
def R (k : Nat) := up (D k)
def P (k : Nat) := graft 2 (X k)
def Q (k : Nat) := graft 3 (A k)
def Z (k : Nat) (V : Tree 1) := node ![A k,V,tip]

theorem aSize (k : Nat) : (A k).n = k+2 := by rw [A,bushSize]; omega
theorem bSize (k : Nat) : (B k).n = k+3 := by rw [B,bushSize]; omega
theorem jSize (k : Nat) : (J k).n = k+3 := by
  rw [J,price,RayShape.chainSize]
theorem dSize (k : Nat) : (D k).n = k+5 := by rw [D,price,aSize]; omega
theorem rSize (k : Nat) : (R k).n = k+6 := by rw [R,upSize,dSize]; omega
theorem pSize (k : Nat) : (P k).n = k+6 := by rw [P,price,X,upSize,aSize]; omega
theorem qSize (k : Nat) : (Q k).n = k+6 := by rw [Q,price,aSize]; omega
theorem zSize (k : Nat) (V : Tree 1) : (Z k V).n = k+4+V.n := by
  simp [Z,RayShape.total,Fin.sum_univ_succ,aSize]
  omega

theorem intoGraft (n : Nat) (T : Tree 1) : E T (graft n T) :=
  child (StarWarm.arms n T) 0

theorem ad (k) : E (A k) (D k) := intoGraft 2 _
theorem dr (k) : E (D k) (R k) := upIn _

theorem dp (k) : E (D k) (P k) := by
  apply align id Function.injective_id
  intro i
  cases i using Fin.cases with
  | zero => exact upIn _
  | succ _ => exact ProfileTrees.law.refl _

theorem dq (k) : E (D k) (Q k) := by
  refine align Fin.castSucc (Fin.castSucc_injective _) ?_
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

theorem dz (k V) : E (D k) (Z k V) := by
  apply align id Function.injective_id
  intro i
  cases i using Fin.cases with
  | zero => exact ProfileTrees.law.refl _
  | succ _ => exact tipIn _

theorem rp (k) : ¬ E (R k) (P k) := by
  intro h
  have eq := (rSize k).trans (pSize k).symm
  have le : 3 ≤ 1 := RayShape.arity (TrioNext.reverse h eq) eq.le
  omega

theorem rq (k) : ¬ E (R k) (Q k) := by
  intro h
  have eq := (rSize k).trans (qSize k).symm
  have le : 4 ≤ 1 := RayShape.arity (TrioNext.reverse h eq) eq.le
  omega

theorem pq (k) : ¬ E (P k) (Q k) := by
  intro h
  have eq := (pSize k).trans (qSize k).symm
  have le : 4 ≤ 3 := RayShape.arity (TrioNext.reverse h eq) eq.le
  omega

private theorem lowChild (miss : ¬ E (A k) V) (i : Fin 3) :
    ¬ E (X k) (![A k,V,tip] i) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact noSmall (by change (A k).n < (up (A k)).n; rw [upSize]; omega)
  · exact fun e => miss (ProfileTrees.law.trans (upIn _) e)
  exact noSmall (by change tip.n < (up (A k)).n; rw [tipSize,upSize,aSize]; omega)

private theorem noDepth (miss : ¬ E (A k) V) : ¬ E (up (X k)) (Z k V) := by
  intro e
  rcases project e with ⟨_,_,h⟩|⟨i,h⟩
  · exact lowChild miss _ (h 0)
  exact lowChild miss i (ProfileTrees.law.trans (upIn _) h)

theorem rz (miss : ¬ E (A k) V) : ¬ E (R k) (Z k V) := by
  have sub : E (X k) (D k) := align (fun _ => 0)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => ProfileTrees.law.refl _)
  exact fun e => noDepth miss (ProfileTrees.law.trans (RayShape.extend sub) e)

theorem pz (miss : ¬ E (A k) V) : ¬ E (P k) (Z k V) := by
  have sub : E (up (X k)) (P k) := align (fun _ => 0)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => ProfileTrees.law.refl _)
  exact fun e => noDepth miss (ProfileTrees.law.trans sub e)

theorem qz (miss : ¬ E (A k) V) : ¬ E (Q k) (Z k V) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨i,h⟩
  · have a : 4 ≤ 3 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact noSmall (by change (A k).n < (Q k).n; rw [aSize,qSize]; omega) h
  · exact miss (ProfileTrees.law.trans (intoGraft 3 _) h)
  exact noSmall (by change tip.n < (Q k).n; rw [tipSize,qSize]; omega) h

theorem lastCancel (h : Match ![T,U,V] ![T,U,W]) : E V W := by
  have eq (S) : ![T,U,S] = TagTail.put ![T,U,U] 2 S := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq V,eq W] at h
  exact Second.putCancel h

theorem zCancel (e : E (Z k V) (Z k W)) : E V W := by
  rcases project e with ⟨p,inj,g⟩|⟨i,h⟩
  · have eq (T) : ![A k,T,tip] = TagTail.put ![A k,tip,tip] 1 T := by
      funext j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl <;> rfl
    have m : Match ![A k,V,tip] ![A k,W,tip] := ⟨p,inj,g⟩
    rw [eq V,eq W] at m
    exact Second.putCancel m
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (noSmall (by change (A k).n < (Z k V).n; rw [aSize,zSize]; omega) h).elim
  · exact ProfileTrees.law.trans (child ![A k,V,tip] 1) h
  exact (noSmall (by change tip.n < (Z k V).n; rw [tipSize,zSize]; omega) h).elim

#print axioms rz
#print axioms pz
#print axioms qz
#print axioms zCancel
end TreeThree.UnaryWarm
end
