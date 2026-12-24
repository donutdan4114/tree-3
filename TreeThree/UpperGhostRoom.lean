import TreeThree.UpperGhostRaw
import TreeThree.ShiftBounds

/-! The fixed chain row works for either winner by the one-turn
comparison. Use the weighted terminal map on every tree in the
unrestricted turn-nine continuation, including all pure trees. -/
namespace TreeThree.UpperGhost
open TreeResearch Upper ExtraCap Trim
open GlobalExchange NativeBranches FundingShapes
open DModel (Obj raw)
open Small (E)
open OpeningLift (anyTree)
open PayloadCode (Free Ordered)

def z : Obj := .blue (DPrelude.green 2) (EChain.blue_not_stem _ 2)
def tree6 : Obj := .one (fun _ : Fin 1 => .one (fun _ : Fin 1 => z))
def tree7 : Obj := .one (Fin.cases z (fun _ : Fin 2 => .bare))
abbrev P := DGoal.F
noncomputable abbrev Y := Fifth.chain5
abbrev Z := EJPrelude.M 2
theorem order : Shift.Order P Y (DPrelude.green 2) := .inl ⟨rfl,rfl,rfl⟩
theorem e7 : real (raw tree7) = Seven.leaves Z 0 0 := by
  unfold Seven.leaves
  congr 1
  unfold tree7 SixClass.twoSides T5.frame
  rw [DModel.raw]
  congr 1
  funext i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl

variable {a : Code} (pool : Pool a 4)
theorem encode6 : pool.write tree6 = bud (bud (tip (pool.tag 3))) := rfl
theorem encode7 : pool.write tree7 = green [tip (pool.tag 3),tip (pool.tag 0),tip (pool.tag 0)] := rfl
theorem orderP : Ordered P := fun ha hb ax ay le =>
    PayloadOrder.reflect (Fifth.ok order.row.follow).1 ha hb ax ay le

/-- A representative in the terminal grammar. Unlike DModel.view,
this also covers trees that contain no blue vertex. -/
def RepOK (T : Small.Bi) (x : Obj) :=
  E T (real (raw x)) ∧ E (real (raw x)) T ∧ (raw x).nodes.length = T.n ∧
  Free P x ∧ Free Y x

theorem object {T} (h : Seven.permit anyTree P Y Z 0 0 T) : ∃ x, RepOK T x := by
  have k := h.1.1.1.1
  obtain ⟨x,f,g,eq⟩ := DModel.general k.2.1 k.2.2
  exact ⟨x,f,g,eq,fun e => h.1.1.1.2 (ProfileTrees.law.trans e g),
    fun e => h.1.1.2 (ProfileTrees.law.trans e g)⟩

theorem play {n : Nat} {xs : List Small.Bi} (leg : TreeLegal n xs)
    (adm : ∀ T∈xs, Seven.permit anyTree P Y Z 0 0 T) :
    ∃ ys, Legal Emb cost n ys ∧ ys.length = xs.length ∧
      ∀ t∈ys, ∃ T∈xs, ∃ x, RepOK T x ∧ t=pool.write x := by
  induction xs generalizing n with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨x,f,g,eq,a,b⟩ := object (adm _ (.head _))
    obtain ⟨ys,l,k,p⟩ := ih leg.2.2 (fun _ m => adm _ (.tail _ m))
    refine ⟨pool.write x::ys,⟨?_,?_,l⟩,by simp [k],?_⟩
    · exact (pool.size order.row.follow _ a b).trans (eq.le.trans leg.1)
    · intro t m e
      obtain ⟨S,mem,y,⟨_,u,_,c,d⟩,rfl⟩ := p t m
      have cmp := (NativeBranches.exact ..).mp (pool.writeReflect order.row.follow orderP a c b d e)
      exact leg.2.1 _ mem (ProfileTrees.law.trans f (ProfileTrees.law.trans cmp u))
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,x,⟨f,g,eq,a,b⟩,rfl⟩
    obtain ⟨S,mem,y,h,rfl⟩ := p t m
    exact ⟨S,.tail _ mem,y,h,rfl⟩

include pool in
theorem realRoom : 9 + ShiftBounds.value P Y (DPrelude.green 2) 9 ≤ Trim.bound (Lang a) 6 := by
  have ord := order.row
  have next := ord.follow
  obtain ⟨v6,_⟩ := SixClass.valid ord (.inl rfl)
  obtain ⟨v7,fee⟩ := Seven.valid ord 0 0
  change SixClass.allowed Small.hit P Y (SixClass.double Z) (Seven.leaves Z 0 0) at v7
  change (Seven.leaves Z 0 0).n = 7 at fee
  rw [←e7] at v7 fee
  obtain ⟨xs,leg,all,len⟩ := (peakSpec 9 (Seven.permit anyTree P Y Z 0 0)).1
  obtain ⟨ys,legal,sz,each⟩ := play pool leg all
  change 9 + peak 9 (Seven.permit anyTree P Y Z 0 0) ≤ _
  rw [←len,←sz]
  have p6 : Free P tree6 := v6.1.2
  have q6 : Free Y tree6 := v6.2
  have p7 : Free P tree7 := v7.1.1.2
  have q7 : Free Y tree7 := v7.1.2
  have va := pool.writeValid next p7 q7
  have fc := (pool.size next _ p7 q7).trans fee.le
  have no : ¬ Emb (pool.write tree6) (pool.write tree7) :=
    fun e => v7.2 ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p6 p7 q6 q7 e))
  have cash : cost (bud (tip (pool.tag 3))) ≤ 5 := by
    have h := pool.fee 3 (by decide)
    simp [bud,green,tip,cost]
    omega
  rw [encode6,encode7] at no
  rw [encode7] at va fc
  apply early (pool.valid 3 (by decide)) cash va fc no legal
  intro t k
  obtain ⟨T,m,x,⟨_,g,_,u,v⟩,rfl⟩ := each _ k
  rw [←encode6,←encode7]
  have adm := all T m
  unfold Seven.permit at adm
  rw [←e7] at adm
  refine ⟨pool.writeValid next u v,?_,?_⟩
  · intro e
    exact adm.1.2 (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p6 u q6 v e)) g)
  intro e
  exact adm.2 (ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p7 u q7 v e)) g)

open FriedmanOrderBridge (TREE)
open Bracket (score)
theorem maxRoom {h} (r : Ready h) : score (ClockMath.binary (TREE 3+6)) + 1 ≤ h := by
  obtain ⟨_,⟨b⟩,cap⟩ := r
  exact (ShiftBounds.score9 order).trans ((realRoom b).trans cap)

theorem middle : TREE 3 + 6 ≤ FourLabels.middle := by
  have a := maxRoom ExtraCap.three
  have b := maxRoom ExtraCap.fork
  have c := maxRoom ExtraCap.payload
  have d := maxRoom ExtraCap.four
  have cap : score (ClockMath.binary (TREE 3+6)) ≤ FourLabels.limit := by
    unfold FourLabels.limit PayloadBound.limit SingleCeiling.limit
    omega
  have lo : 7 ≤ FourLabels.limit := by
    have := Bracket.enough.trans (BandTail.lower.trans FourLabels.upper)
    omega
  exact (ClockMath.binaryInv _ _).mp ((Bracket.inverse lo _).mp cap)

#print axioms realRoom
#print axioms maxRoom
#print axioms middle
end TreeThree.UpperGhost
