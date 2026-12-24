import TreeThree.MarkedNextFund

/-! The first turn has access to a fixed ten-move green prefix.
At later turns, prune a surviving wide tree down to the minimum
three-sided frame and pay any remaining replay costs with six pairs. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}


private theorem greenTest (h : Alphabet.fits (Patterns.realize (leaf B))
    (Patterns.realize X) = false) : ¬ Has X := by
  intro e
  have sub := (NativeBranches.exact ..).mp e
  rw [←Patterns.realize_eq,←Patterns.realize_eq] at sub
  rw [Alphabet.fits_iff.mpr sub] at h
  contradiction

private theorem frontRow (r : Shift.Order p Y w) (a : ¬Has A) (d : ¬Has D) :
    Wide p Y w (real (frame (unary B w) (arms A (EightCover.two D (leaf C))))) := by
  apply wideValid r _ (by decide)
  intro i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact a
  · exact d
  exact Eight.green

theorem frontWide (r : Shift.Order p Y w) (m : X ∈ NinePurePrefix.front (unary B w)) :
    Wide p Y w (real X) := by
  simp only [NinePurePrefix.front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wideValid r (fun _ => Eight.green) (by decide)
  all_goals apply frontRow r <;> apply greenTest <;> decide +kernel

theorem narrowIdeal (w : Bi) (T U : Small.Bi) (e : E T U) (h : Narrow w U) : Narrow w T :=
  fun d => h (ProfileTrees.law.trans d e)

theorem early (r : Shift.Order p Y w) (g : Double p Y w T)
    {rest : List Small.Bi} (ok : TreeLegal 10 (T::rest))
    (all : ∀ V ∈ rest, Complex p Y w V) : 10 + rest.length ≤ peak 10 (Complex p Y w) := by
  obtain ⟨A,V,a,v,eq⟩ := duoCases r g
  have fit : 5 + (A.nodes.length + V.nodes.length) ≤ 10 := by
    rw [←duoSize r.payload,eq.size]
    exact ok.1
  obtain ⟨ys,play,len,each⟩ := replayDouble r a v ok.2.2 (fun U m =>
    ⟨all U m,fun hit => ok.2.1 U m (ProfileTrees.law.trans eq.2 hit)⟩)
  let front := (NinePurePrefix.front (unary B w)).map real
  have count : front.length = 10 := rfl
  have wide (U) (m : U ∈ front) : Wide p Y w U := by
    obtain ⟨X,mem,rfl⟩ := List.mem_map.mp m
    exact frontWide r mem
  have few (R) (m : R ∈ ys) : Double p Y w R := by
    obtain ⟨i,_,rfl,_⟩ := each R m
    exact Item.valid r a v i
  have first : TreeLegal 10 front := relax (NinePurePrefix.play r.payload) (by decide)
  have tail : TreeLegal (10+front.length) ys := relax play (by omega)
  have joined := DecimalExchange.join first tail (fun X m Z n e =>
    (wide X m).2 (narrowIdeal w X Z e (few Z n).2))
  have cap := (peakSpec 10 (Complex p Y w)).2 _ joined (by
    intro U m
    rcases List.mem_append.mp m with h|h
    · exact (wide U h).1
    exact (few U h).1)
  rwa [List.length_append,count,len] at cap

private theorem retainThree (r : Shift.Order p Y w) (g : Complex p Y w T)
    (lo : E (real (three w)) U) (hi : E U T) : Complex p Y w U := by
  have h : Enters (test w C) (three w) := by
    apply frameEnter
    refine ⟨Fin.castSucc,Fin.castSucc_injective _,?_⟩
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl <;> exact EChain.self _
  exact retain r g.1 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) lo) hi

theorem widthAffordable (r : Shift.Order p Y w) (start : 10 ≤ t) :
    Affordable t (Complex p Y w) (Narrow w) := by
  intro pre y rest play all len before small x mem late
  by_contra! big
  let j := t + pre.length
  obtain ⟨front,post,cross⟩ := GlobalExchange.splitLegal play
  have here : ∀ U ∈ rest, Complex p Y w U :=
    fun U n => all U (List.mem_append_right _ (.tail _ n))
  have g : Double p Y w y := ⟨all y (List.mem_append_right _ (.head _)),small⟩
  have high : 11 ≤ j := by
    by_contra! tiny
    unfold j at tiny
    have eq : t = 10 := by omega
    subst t
    have post' : TreeLegal 10 (y::rest) := by
      rw [show 10+pre.length=10 by omega] at post
      exact post
    have cap := early r g post' here
    simp only [List.length_append,List.length_cons] at len
    omega
  obtain ⟨ys,ok,size,each⟩ := funded r high g post here
  obtain ⟨e⟩ := Classical.byContradiction late
  have sz := threeSize r.payload
  obtain ⟨us,yes,n,keep⟩ := MarkedPruning.reserve e j (by omega) big.le
  have enough : j-7 ≤ us.length := by omega
  have joined := DecimalExchange.join yes (relax ok (Nat.add_le_add_left enough j)) (by
    intro U a V b hit
    exact (each V b).2 (ProfileTrees.law.trans (keep U a).2.1 hit))
  have game := DecimalExchange.join front joined (by
    intro U a V b hit
    rcases List.mem_append.mp b with k|k
    · exact cross U a x (.tail _ mem) (ProfileTrees.law.trans hit (keep V k).2.2)
    exact before U a (narrowIdeal w U V hit (each V k).2))
  have cap := (peakSpec t (Complex p Y w)).2 _ game (by
    intro V b
    rcases List.mem_append.mp b with f|f
    · exact all V (List.mem_append_left _ f)
    rcases List.mem_append.mp f with k|k
    · exact retainThree r (here x mem) (keep V k).2.1 (keep V k).2.2
    exact (each V k).1)
  simp only [List.length_append,List.length_cons] at cap len
  omega

#print axioms frontWide
#print axioms early
#print axioms widthAffordable
end TreeThree.MarkedNext
