import TreeThree.MarkedNextCode

/-! Move a surviving large complex tree forward by pruning it down
to a seven-vertex witness. Three extra single-arm moves followed by
the compressed replay would strictly improve the original play. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

private noncomputable def lift (w A : Bi) (d : Nat) :=
  real (pair (unary B w) (stem C d (Twin.tag A)))

private noncomputable def pad (w A : Bi) := [lift w A 2,lift w A 1,lift w A 0]

private theorem liftSize (s : Payload w) (A : Bi) (d : Nat) :
    (lift w A d).n = 5 + A.nodes.length + 2 + d := by
  change (pair (unary B w) (stem C d (Twin.tag A))).nodes.length = _
  rw [T5Wide.pairSize s.size]
  induction d with
  | zero => rw [FundingShapes.stem,Twin.tag,T5.unarySize,T5.unarySize]; omega
  | succ d ih => rw [FundingShapes.stem,T5.unarySize]; omega

private theorem padPlay (s : Payload w) (fit : 5 + A.nodes.length ≤ t) :
    TreeLegal (t+4) (pad w A) := by
  have cap (d : Nat) (small : d ≤ 2) : (lift w A d).n ≤ t + 4 := by
    rw [liftSize s]
    omega
  have less (i j : Nat) (lt : i < j) : ¬ E (lift w A j) (lift w A i) := by
    intro e
    have h := ProfileTrees.mono e
    rw [liftSize s,liftSize s] at h
    omega
  refine ⟨cap 2 le_rfl,?_,(cap 1 (by decide)).trans (Nat.le_succ _),?_,
    (cap 0 (by decide)).trans (by omega),by simp,trivial⟩
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact less 1 2 (by decide)
    exact less 0 2 (by decide)
  intro U m
  obtain rfl := List.mem_singleton.mp m
  exact less 0 1 (by decide)

private theorem padMem (m : T ∈ pad w A) : ∃ d, T = lift w A d := by
  simp only [pad,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

private theorem properties (c : Clean A) (d : Nat) :
    Clean (stem C d (Twin.tag A)) ∧ Enters (Twin.tag A) (stem C d (Twin.tag A)) := by
  induction d with
  | zero => exact ⟨Twin.tagClean c,EChain.self _⟩
  | succ d ih => exact ⟨ShiftGood.unitClean ih.1,into ih.2 (SevenArms.up _)⟩

theorem padded (r : Shift.Order p Y w) (high : 10 ≤ t) (g : Simple p Y w T)
    {rest : List Small.Bi} (ok : TreeLegal t (T::rest)) (all : ∀ V ∈ rest, Game p Y w V)
    (later : U ∈ rest) (long : ¬ Short w U) :
    ∃ after, TreeLegal (t+(t-6)) after ∧ after.length = 3+rest.length ∧
      ∀ V ∈ after, Simple p Y w V := by
  obtain ⟨i,d⟩ := witness long
  have miss : ¬ E T (real (test w i)) :=
    fun e => ok.2.1 U later (ProfileTrees.law.trans e d)
  rcases simpleCases r g with eq|eq|⟨A,c,eq⟩
  · exact (miss (ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp (main _)))).elim
  · have sub : Enters (unary C (unary B w)) (test w i) :=
      SevenArms.rise (xs:=arms (unary B w) (EightCover.two (leaf i) (leaf C))) (i:=0)
        (EChain.self _)
    exact (miss (ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp sub))).elim
  have fit : 5 + A.nodes.length ≤ t := by
    rw [←T5Wide.pairSize r.payload.size]
    exact (ProfileTrees.mono eq.1).trans ok.1
  obtain ⟨ys,play,len,each⟩ := replay r c ok.2.2 (fun V m =>
    ⟨all V m,fun hit => ok.2.1 V m (ProfileTrees.law.trans eq.2 hit)⟩)
  have count : (pad w A).length = 3 := rfl
  have tail : TreeLegal (t+(t-6)+(pad w A).length) ys := relax play (by omega)
  have joined := DecimalExchange.join (relax (padPlay r.payload fit) (by omega : t+4 ≤ t+(t-6)))
    tail (by
      intro V m R n e
      obtain ⟨k,rfl⟩ := padMem m
      obtain ⟨j,_,rfl,_⟩ := each R n
      exact Piece.separate r.payload c j (properties c k).2 ((NativeBranches.exact ..).mpr e))
  refine ⟨pad w A ++ ys,joined,by rw [List.length_append,count,len],?_⟩
  intro V m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨k,rfl⟩ := padMem a
    exact side r (properties c k).1
  obtain ⟨j,_,rfl,_⟩ := each V a
  exact Piece.valid r c j

theorem retain (r : Shift.Order p Y w) (g : Game p Y w T)
    {i : Fin 2} (lo : E (real (test w i)) U) (hi : E U T) : Complex p Y w U := by
  have sub : E (real (unary B w)) U :=
    ProfileTrees.law.trans ((NativeBranches.exact ..).mp (main _)) lo
  refine ⟨⟨?_,fun miss => miss sub⟩,fun miss => miss i lo⟩
  have base : Small.hit (real (unary B w)) := (TwinRows.valid r .root).1.1.1.1.1.1.1.1
  have ok : Nine.permit Small.hit p Y w .twin T := g.1
  change Nine.permit Small.hit p Y w .twin U
  rw [←NineClocks.remaining] at ok ⊢
  exact ⟨fun h => base (MultiOrder.ideal _ _ _ sub h),
    fun V m e => ok.2 V m (ProfileTrees.law.trans e hi)⟩

theorem affordable (r : Shift.Order p Y w) (start : 10 ≤ t) :
    Affordable t (Game p Y w) (Short w) := by
  intro pre y rest play all len before small x mem late
  by_contra! big
  let j := t + pre.length
  have high : 10 ≤ j := by unfold j; omega
  obtain ⟨early,post,cross⟩ := GlobalExchange.splitLegal play
  have here : ∀ U ∈ rest, Game p Y w U := fun U n => all U (List.mem_append_right _ (.tail _ n))
  obtain ⟨ys,ok,size,each⟩ := padded r high ⟨all y (List.mem_append_right _ (.head _)),small⟩
    post here mem late
  obtain ⟨i,⟨e⟩⟩ := witness late
  have sz := testSize r.payload i
  obtain ⟨us,yes,n,keep⟩ := MarkedPruning.reserve e j (by omega) big.le
  have enough : j-6 ≤ us.length := by omega
  have joined := DecimalExchange.join yes (relax ok (Nat.add_le_add_left enough j)) (by
    intro U a V b hit
    exact (each V b).2 i (ProfileTrees.law.trans (keep U a).2.1 hit))
  have game := DecimalExchange.join early joined (by
    intro U a V b hit
    rcases List.mem_append.mp b with k|k
    · exact cross U a x (.tail _ mem) (ProfileTrees.law.trans hit (keep V k).2.2)
    exact before U a (ideal w U V hit (each V k).2))
  have cap := (peakSpec t (Game p Y w)).2 _ game (by
    intro V b
    rcases List.mem_append.mp b with f|f
    · exact all V (List.mem_append_left _ f)
    rcases List.mem_append.mp f with k|k
    · exact (retain r (here x mem) (keep V k).2.1 (keep V k).2.2).1
    exact (each V k).1)
  simp only [List.length_append,List.length_cons] at cap len
  omega

#print axioms padded
#print axioms affordable
end TreeThree.MarkedNext
