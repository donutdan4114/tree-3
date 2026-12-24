import TreeThree.SecondSupport
import TreeThree.SecondLiftAll

/-! At cost t+1 exactly two shapes are ready in an optimum starting
above the minimum. The first two moves are exactly those shapes. -/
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

theorem afterOne (opt : Opt t P (x::xs)) : Opt (t+1) (Live P [x]) xs :=
  Opt.suffix (pre:=[x]) opt

theorem live (p : P z) (no : ¬ Match x z) : Live P [x] z :=
  ⟨p,by simpa⟩

theorem readyOmission (m : Maxed Match cost P s xs) (p : P z)
    (fit : cost z ≤ s) (rz : Ready Match cost xs s z) (q : P w) (sz : cost w = s+1) :
    Match z w ↔ ¬ Present Match xs w := by
  obtain ⟨u,h,a,c⟩ := m.initial law p fit
  have ru : Ready Match cost xs s u := fun v mem e => rz v mem (law.trans a e)
  rw [←m.omittedNext law TrioNext.mono q sz h ru]
  exact ⟨law.trans c,law.trans a⟩

theorem uniqueFull (r : Rule P b) (px : P x) (eq : cost x = t)
    (m : Maxed Match cost (Live P [x]) (t+1) xs)
    (pz : Live P [x] z) (cz : cost z = t+1) (rz : Ready Match cost xs (t+1) z)
    (pw : Live P [x] w) (cw : cost w = t+1) (rw : Ready Match cost xs (t+1) w) :
    shape w = shape z := by
  apply sameLive r px pz.1 pw.1 (by omega) (cw.trans cz.symm)
    (pz.2 _ (.head _)) (pw.2 _ (.head _))
  intro a q c no
  have l := live q no
  rw [cz] at c
  exact (readyOmission m pz cz.le rz l c).trans (readyOmission m pw cw.le rw l c).symm

/-- Grow a cheap survivor to the cost of the forbidden shape without
hitting that shape. -/
theorem reachFirst (r : Rule P b) (p : Live P [x] z) (fit : cost z ≤ cost x) :
    ∃ w, Live P [x] w ∧ Match z w ∧ cost w = cost x := by
  rcases lt_or_eq_of_le fit with lt|eq
  · obtain ⟨v,pv,e,u⟩ := TagPeak.grow r p.1 (show cost z ≤ cost x - 1 by omega)
    obtain ⟨a,c,ha,hc,ne,_⟩ := TagPeak.witnesses r pv
    have ea : cost a = cost x := by rw [ha.2.2]; omega
    have ec : cost c = cost x := by rw [hc.2.2]; omega
    by_cases h : Match x a
    · have no : ¬ Match x c := fun k => ne (law.trans (reverseMatch h ea.symm) k)
      exact ⟨c,live hc.1 no,law.trans e hc.2.1,ec⟩
    exact ⟨a,live ha.1 h,law.trans e ha.2.1,ea⟩
  exact ⟨z,p,law.refl _,eq⟩

theorem readyFull (r : Rule P b) (px : P x) (eq : cost x = t) (big : b < t)
    (m : Maxed Match cost (Live P [x]) (t+1) xs)
    (p : Live P [x] z) (fit : cost z ≤ t+1) (rz : Ready Match cost xs (t+1) z) :
    cost z = t+1 := by
  apply le_antisymm fit
  by_contra! lt
  obtain ⟨w,pw,e,cw⟩ := reachFirst r p (by omega)
  obtain ⟨a,c,ha,hc,ne,f,g⟩ := SecondLift.above r pw.1 cw.symm (by omega) (pw.2 _ (.head _))
  have cheap {u} (h : Lift P w u) : cost u = t+1 := by rw [h.2.2,cw,eq]
  have ready {u} (h : Lift P w u) : Ready Match cost xs (t+1) u :=
    fun v mem f => rz _ mem (law.trans e (law.trans h.2.1 f))
  have same := uniqueFull r px eq m (live hc.1 g) (cheap hc) (ready hc)
    (live ha.1 f) (cheap ha) (ready ha)
  exact ne (shapeEq.mp same).1

theorem suffixUnique (r : Rule P b) (big : b < t) (opt : Opt t P (x::y::xs))
    (mem : z ∈ y::xs) (rz : Ready Match cost (y::xs) (t+1) z) :
    shape y = shape z := by
  have m := (afterOne opt).maxed
  have px := opt.2.1 x (.head _)
  have eq := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
  have ry := TagPeak.headReady (afterOne opt)
  have full {u} (p : u ∈ y::xs) (h : Ready Match cost (y::xs) (t+1) u) :=
    readyFull r px eq big m (m.2.1 u p) (h _ p (law.refl _)) h
  exact uniqueFull r px eq m (m.2.1 _ mem) (full mem rz) rz
    (m.2.1 _ (.head _)) (full (.head _) ry) ry

theorem twoReady (r : Rule P b) (big : b < t) (opt : Opt t P (x::y::xs)) :
    Profile.number Match cost (x::y::xs) (t+1) = 2 := by
  have first : Ready Match cost (x::y::xs) (t+1) x :=
    fun a m f => (TagPeak.headReady opt a m f).trans (Nat.le_succ _)
  have second : Ready Match cost (x::y::xs) (t+1) y := by
    intro a m f
    rcases List.mem_cons.mp m with rfl|m
    · exact opt.1.1.trans (Nat.le_succ _)
    exact TagPeak.headReady (afterOne opt) _ m f
  have no : xs.countP (fun v => decide (Ready Match cost (x::y::xs) (t+1) v)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z h e
    have rz : Ready Match cost (y::xs) (t+1) z :=
      fun a m f => of_decide_eq_true e a (.tail _ m) f
    have l := suffixUnique r big opt (.tail _ h) rz
    exact opt.1.2.2.2.1 z h (shapeEq.mp l).1
  unfold Profile.number
  rw [List.countP_cons,List.countP_cons,no]
  simp [first,second]

#print axioms uniqueFull
#print axioms readyFull
#print axioms suffixUnique
#print axioms twoReady
end TreeThree.Second
end
