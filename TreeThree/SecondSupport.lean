import TreeThree.SecondArm
import TreeThree.SecondRay

/-! A single forbidden triple, one cost below the candidate or higher,
leaves distinct sets of live one-step extensions at any one cost. -/
noncomputable section
namespace TreeThree.Second
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}

open SecondRay (Step)

theorem topBig (r : Rule P b) (pz : P z) (top : Top z i) : 3 ≤ (z i).n := by
  have h := r.minCost.trans (r.floor pz)
  have := top 0
  have := top 1
  have := top 2
  unfold cost at h
  omega

theorem sizeOfBlocker (r : Rule P b) (px : P x) (h : ¬ E (x j) A) : 3 ≤ (x j).n := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,m,p⟩ := px
    by_cases e : j=k
    · subst j
      exact (h (ProfileTrees.law.trans (RayShape.one m) (RayShape.tipIn _))).elim
    exact p _ e
  exact px _

theorem common (r : Rule P b) (px : P x) (pz : P z)
    (price : cost z ≤ cost x + 1) (top : Top z i)
    (same : B.n = (z i).n) (no : ¬ Match x z) (also : ¬ Match x (put z i B)) :
    ∃ U V, Step (z i) U ∧ Step B V ∧
      ¬ Match x (put z i U) ∧ ¬ Match x (put z i V) ∧
      (E B U → E (z i) V → E B (z i)) := by
  have big := topBig r pz top
  rcases obstruction top price with h|⟨j,_,h⟩
  · obtain ⟨u,v,a,c,d⟩ := SecondRay.plain big same
    exact ⟨u,v,a,c,h u,h v,d⟩
  have ht : ¬ E (x j) (z i) := by
    rw [← h,putSelf]
    exact no
  have hb : ¬ E (x j) B := fun e => also ((h _).mpr e)
  obtain ⟨u,v,a,c,d,f,g⟩ := SecondRay.distinguish big same (sizeOfBlocker r px ht) ht hb
  exact ⟨u,v,a,c,fun e => d ((h _).mp e),fun e => f ((h _).mp e),g⟩

theorem liveTop (r : Rule P b) (px : P x) (pz : P z)
    (price : cost z ≤ cost x + 1) (top : Top z i) (no : ¬ Match x z) :
    ∃ U, Lift P z (put z i U) ∧ ¬ Match x (put z i U) := by
  obtain ⟨u,_,a,_,d,_⟩ := common r px pz price top rfl no (by rwa [putSelf])
  exact ⟨u,SecondLift.liftAt r pz (topBig r pz top) a.2 a.1,d⟩

/-- In a comparison to an extension of one slot, a source of the
original total cost sends at least the original size to that slot.
In case of equality all other slots must match exactly. -/
theorem aligned (eq : cost w = cost z) (m : Match w (put z i A)) :
    ∃ j, (z i).n ≤ (w j).n ∧ ((w j).n ≤ (z i).n →
      shape w = shape (put z i (w j))) := by
  obtain ⟨j,⟨p,h,f⟩,_⟩ := replace.mp m
  have comp (lo : (w j).n ≤ (z i).n) (k) : (w k).n = (z (p k)).n := by
    refine slotSizes (p:=p) (fun l => ?_) eq.ge k
    by_cases a : l=j
    · simpa [a,h] using lo
    exact ProfileTrees.mono (f l a)
  have bound : (z i).n ≤ (w j).n := by
    by_contra! low
    have := comp low.le j
    rw [h] at this
    omega
  refine ⟨j,bound,fun le => ?_⟩
  have e : Match w (put z i (w j)) :=
    replace.mpr ⟨j,⟨p,h,f⟩,ProfileTrees.law.refl _⟩
  have := put_cost (x:=z) (i:=i) (A:=w j)
  exact shapeEq.mpr ⟨e,reverseMatch e (by omega)⟩

def SameLive (P : Trio → Prop) (x z w : Trio) :=
  ∀ a, P a → cost a = cost z + 1 → ¬ Match x a → (Match z a ↔ Match w a)

theorem sameLive (r : Rule P b) (px : P x) (pz : P z) (pw : P w)
    (price : cost z ≤ cost x + 1) (eq : cost w = cost z)
    (hz : ¬ Match x z) (hw : ¬ Match x w) (same : SameLive P x z w) :
    shape w = shape z := by
  obtain ⟨i,top⟩ := topExists z
  obtain ⟨k,top'⟩ := topExists w
  obtain ⟨u,hu,f⟩ := liveTop r px pz price top hz
  obtain ⟨v,hv,g⟩ := liveTop r px pw (eq.trans_le price) top' hw
  obtain ⟨j,lo,align⟩ := aligned (i:=i) eq ((same _ hu.1 hu.2.2 f).mp hu.2.1)
  obtain ⟨l,hi,_⟩ := aligned (i:=k) eq.symm
    ((same _ hv.1 (by rw [hv.2.2,eq]) g).mpr hv.2.1)
  have size := (top' j).trans (hi.trans (top l))
  have h := align size
  have wm := shapeEq.mp h
  have costStep (A : Tree 1) (num : A.n = (z i).n+1) :
      P (put z i A) ∧ cost (put z i A) = cost z + 1 := by
    have big := topBig r pz top
    have tot := put_cost (x:=z) (i:=i) (A:=A)
    refine ⟨?_,by omega⟩
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨j,e,p⟩ := pz
      have ne : j ≠ i := by rintro rfl; omega
      refine ⟨j,by simp [put,ne,e],?_⟩
      intro l a
      by_cases b : l=i
      · simp only [put,b,if_true]; omega
      simpa [put,b] using p _ a
    intro l
    by_cases e : l=i
    · simp only [put,e,if_true]; omega
    simpa [put,e] using pz l
  obtain ⟨a,c,fa,fc,na,nc,both⟩ := common r px pz price top (le_antisymm size lo)
    hz (fun e => hw (law.trans e wm.2))
  have ac := costStep _ fa.2
  have cc := costStep _ (fc.2.trans (by omega))
  have ma : Match z (put z i a) := by
    have := putMap z i fa.1
    rwa [putSelf] at this
  have mc := law.trans wm.1 (putMap z i fc.1)
  have ea := putCancel (law.trans wm.2 ((same _ ac.1 ac.2 na).mp ma))
  have ez := (same _ cc.1 cc.2 nc).mpr mc
  have ec : E (z i) c := putCancel (z:=z) (i:=i) (by rwa [putSelf])
  have e := law.trans wm.1 (putMap z i (both ea ec))
  rw [putSelf] at e
  exact shapeEq.mpr ⟨e,reverseMatch e eq⟩

#print axioms common
#print axioms liveTop
#print axioms aligned
#print axioms sameLive
end TreeThree.Second
end
