import TreeThree.ElevenFirst
import TreeThree.QuadPhaseTriple

/-! Every optimum uses the four-sided moves before the triples.
The proof replaces a late oversized quadruple by a chain of prunings,
then replays the entire suffix as triples. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

open MixedOrder (Fits frameEnter)
open QuadPhase (root rootSize total upGreen)

def low (w : Bi) (T : Small.Bi) := ¬ E (real (blades w 4)) T

theorem ideal (w : Bi) (T U : Small.Bi) (e : E T U) (h : low w U) : low w T :=
  fun m => h (ProfileTrees.law.trans m e)

theorem wideTriple (r : Shift.Order p Y w) (h : Triple w T) : Wide p Y w T := by
  obtain ⟨us,c,eq⟩ := h
  exact retainWide r (MarkedNext.wideValid r c le_rfl).1.1
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp
      (frameEnter (fitsLeaves c le_rfl) _)) eq.1) eq.2

theorem inside (r : Shift.Order p Y w) :
    Inside (Wide p Y w) (low w) = Triple w := by
  funext T
  apply propext
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨n,us,c,b,eq⟩ := MarkedNext.wideCases r g
    have a : ¬4 ≤ n := fun le => h (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (frameEnter (fitsLeaves c le) _)) eq.1)
    have : n = 3 := by omega
    subst n
    exact ⟨us,c,eq⟩
  exact fun h => ⟨wideTriple r h,noSmall r.payload h⟩

theorem expand (s : Shift.Payload w) : Phase.Extends (Triple w) := by
  intro T g
  obtain ⟨us,c,_,eq⟩ := QuadPhase.beginAt g
  let vs : Fin 3 → Bi := Fin.cases (unary C (us 0)) (fun i : Fin 2 => us i.succ)
  have clean : ∀ i, ¬Has (vs i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact upGreen (c 0)
    | succ i => exact c i.succ
  have h : Fits us vs := by
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact SevenArms.up _
    | succ i => exact EChain.self _
  have self := (NativeBranches.exact ..).mp (EChain.self (root w vs))
  refine ⟨real (root w vs),⟨vs,clean,self,self⟩,?_,ProfileTrees.law.trans eq.2
    ((NativeBranches.exact ..).mp (frameEnter h _))⟩
  change (root w vs).nodes.length = _
  rw [←eq.size,rootSize s,rootSize s,total,total]
  change 5 + ((unary C (us 0)).nodes.length + (us 1).nodes.length + (us 2).nodes.length) = _
  rw [T5.unarySize]
  omega

theorem affordable (r : Shift.Order p Y w) :
    Affordable 10 (Wide p Y w) (low w) := by
  intro pre y rest play all len before small x mem later
  by_contra! big
  let j := 10 + pre.length
  have opt : Best 10 (Wide p Y w) (pre++y::rest) := ⟨play,all,len⟩
  have tri : Triple w y := by
    rw [←inside r]
    exact ⟨all _ (List.mem_append_right _ (.head _)),small⟩
  have hi := late r opt tri
  obtain ⟨front,post,cross⟩ := splitLegal play
  obtain ⟨ys,ok,size,each⟩ := QuadPhase.padded r.payload (by omega) tri post (suffixRules r opt tri)
  obtain ⟨e⟩ := Classical.byContradiction later
  have sz : (real (blades w 4)).n = 9 := NineTriple.leafSize r.payload 4
  obtain ⟨us,yes,n,keep⟩ := MarkedPruning.reserve e j (by omega) big.le
  have enough : j-8 ≤ us.length := by omega
  have joined := DecimalExchange.join yes (relax ok (Nat.add_le_add_left enough j)) (by
    intro U a V b hit
    exact noSmall r.payload (each V b) (ProfileTrees.law.trans (keep U a).2.1 hit))
  have game := DecimalExchange.join front joined (by
    intro U a V b hit
    rcases List.mem_append.mp b with k|k
    · exact cross U a x (.tail _ mem) (ProfileTrees.law.trans hit (keep V k).2.2)
    exact before U a (ideal w U V hit (noSmall r.payload (each V k))))
  have l : E (real (blades w 3)) (real (blades w 4)) :=
    (NativeBranches.exact ..).mp (frameEnter (fitsLeaves (us:=gs 4)
      (fun _ => Eight.green) (by decide : 3 ≤ 4)) _)
  have cap := (peakSpec 10 (Wide p Y w)).2 _ game (by
    intro V b
    rcases List.mem_append.mp b with f|f
    · exact all V (List.mem_append_left _ f)
    rcases List.mem_append.mp f with k|k
    · exact retainWide r (all x (List.mem_append_right _ (.tail _ mem))).1.1
        (ProfileTrees.law.trans l (keep V k).2.1) (keep V k).2.2
    exact wideTriple r (each V k))
  simp only [List.length_append,List.length_cons] at cap len
  omega

abbrev high (p Y : Small.Bi) (w : Bi) := Outside (Wide p Y w) (low w)

theorem cut (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best 10 (high p Y w) pre ∧
      Best (10 + peak 10 (high p Y w)) (Triple w) tail :=
  Phase.cut (ideal w) (affordable r) rfl (inside r) (expand r.payload) opt

#print axioms expand
#print axioms affordable
#print axioms cut
end TreeThree.Eleven
