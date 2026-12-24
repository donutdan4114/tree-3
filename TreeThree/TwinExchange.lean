import TreeThree.TwinReplay
import TreeThree.TwinCode
import TreeThree.NineClocks
import MarkedPruning

/-! If a late marked tree is large, prune it down to the tag.
Each of the resulting moves fits before the unmarked replay. -/
namespace TreeThree.Twin
open GlobalExchange (peak peakSpec Affordable splitLegal)
open TreeResearch NativeBranches FundingShapes EJ
open Small (E hit)
open Shift (Clean Payload)
open DModel (raw view)
open T5 (arms frame)
open TwinRows (Inside lowValid)
open NineQuad (Remain)

variable {p Y T U : Small.Bi} {w P : Bi} {xs : List Small.Bi} {t : Nat}

private theorem low (r : Shift.Order p Y w) (b : Has P) (c : Clean P) :
    Remain p Y w .twin (real P) ∧ Inside w (real P) :=
  ⟨lowValid r b c,fun e => c.avoid r.payload ((NativeBranches.exact ..).mpr e)⟩

theorem padded (start : 10 ≤ t) (r : Shift.Order p Y w) (h : Remain p Y w .twin T) (lo : Inside w T)
    (play : TreeLegal t (T::xs)) (all : ∀ U ∈ xs, Remain p Y w .twin U) :
    ∃ ys, TreeLegal (t+(t-3)) ys ∧ ys.length = 5+xs.length ∧
      ∀ U ∈ ys, Remain p Y w .twin U ∧ Inside w U := by
  let A := raw (view T)
  have ok := h.1.1.1.1.1.1
  have b : Has A := DModel.mark ok
  have c : Clean A := lowClean r h lo
  have sz : A.nodes.length ≤ t := (DModel.size ok).le.trans play.1
  obtain ⟨ys,leg,len,each⟩ := replay r b c play.2.2 (fun U m =>
    ⟨all U m,fun e => play.2.1 U m (ProfileTrees.law.trans (DModel.original ok).1 e)⟩)
  let pre := (pad A).map real
  have five : pre.length = 5 := (List.length_map ..).trans (padLen A)
  have post : TreeLegal (t+(t-3)+pre.length) ys := relax leg (by omega)
  have joined := DecimalExchange.join (relax (padLegal sz) (by omega : t+7 ≤ t+(t-3))) post (by
    intro U m V n cmp
    obtain ⟨X,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,rfl,_⟩ := each V n
    exact padSep b c i k ((NativeBranches.exact ..).mpr cmp))
  refine ⟨pre++ys,joined,by rw [List.length_append,five,len],?_⟩
  intro U m
  rcases List.mem_append.mp m with v|v
  · obtain ⟨X,k,rfl⟩ := List.mem_map.mp v
    exact low r (padBlue b c k) (padClean b c k)
  obtain ⟨i,_,rfl,_⟩ := each U v
  exact low r (blue b c i) (clean b c i)

private theorem down (r : Shift.Order p Y w) (ok : Remain p Y w .twin T)
    (a : E (real (unary B w)) U) (b : E U T) : Remain p Y w .twin U := by
  have base : hit (real (unary B w)) := (TwinRows.valid r .root).1.1.1.1.1.1.1.1
  change Nine.permit hit p Y w .twin T at ok
  change Nine.permit hit p Y w .twin U
  rw [← NineClocks.remaining] at ok ⊢
  exact ⟨fun h => base (MultiOrder.ideal _ _ _ a h),
    fun V m e => ok.2 V m (ProfileTrees.law.trans e b)⟩

theorem affordable (r : Shift.Order p Y w) (start : 10 ≤ t) :
    Affordable t (Remain p Y w .twin) (Inside w) := by
  intro pre y rest legal all len before lo x m outside
  by_contra! big
  let j := t + pre.length
  have high : 10 ≤ j := by unfold j; omega
  obtain ⟨early,post,cross⟩ := splitLegal legal
  have here : ∀ U ∈ rest, Remain p Y w .twin U :=
    fun U n => all U (List.mem_append_right _ (.tail _ n))
  obtain ⟨ys,ok,size,each⟩ := padded high r (all y (List.mem_append_right _ (.head _))) lo post here
  obtain ⟨e⟩ : E (real (unary B w)) x := Classical.byContradiction outside
  have sz : (real (unary B w)).n = 4 := r.payload.size
  obtain ⟨us,yes,n,keep⟩ := MarkedPruning.reserve e j (by omega) big.le
  have enough : j-3 ≤ us.length := by omega
  have joined := DecimalExchange.join yes (relax ok (Nat.add_le_add_left enough j)) (by
    intro U u V v d
    exact (each V v).2 (ProfileTrees.law.trans (keep U u).2.1 d))
  have game := DecimalExchange.join early joined (by
    intro U u V v d
    rcases List.mem_append.mp v with k|k
    · exact cross U u x (.tail _ m) (ProfileTrees.law.trans d (keep V k).2.2)
    exact before U u (TwinRows.ideal w U V d (each V k).2))
  have cap := (peakSpec t (Remain p Y w .twin)).2 _ game (by
    intro V v
    rcases List.mem_append.mp v with f|f
    · exact all V (List.mem_append_left _ f)
    rcases List.mem_append.mp f with k|k
    · exact down r (here x m) (keep V k).2.1 (keep V k).2.2
    exact (each V k).1)
  simp only [List.length_append,List.length_cons] at cap len
  omega

#print axioms padded
#print axioms affordable
end TreeThree.Twin
