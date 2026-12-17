import DoubleMarks
import OuterReserveIdeal

/-! Fixed-frame witnesses of noncombness, including incomparable unary
marks in different branches and arbitrary repeated two-vertex arms. -/
namespace DoubleMarksWitness
open MarkedFrame NativeBranches NativeComb CompilerMarkers
open OuterReserveObstruction
open SortedFans (edgeTree)

inductive HasRun : Frame → Prop
  | here : HasRun (.node (some i) fan kids)
  | under : c∈kids → HasRun c → HasRun (.node run fan kids)

inductive HasFan : Frame → Prop
  | here : fan≠.none → HasFan (.node run fan kids)
  | under : c∈kids → HasFan c → HasFan (.node run fan kids)

inductive SplitRuns : Frame → Prop
  | here (i j : Fin kids.length) : i≠j → HasRun (kids.get i) → HasRun (kids.get j) →
      SplitRuns (.node run fan kids)
  | under : c∈kids → SplitRuns c → SplitRuns (.node run fan kids)

def Mixed (F : Frame) := HasFan F ∨ SplitRuns F

theorem descend {p : Values} {run fan kids c} {S : Mono} (hc : c∈kids) (e : Enters S (model p c)) :
    Enters S (model p (.node run fan kids)) := by
  rw [modelNode]
  have under := MarkedSpines.childBase (s:=model p c) (List.mem_map.mpr ⟨c,hc,rfl⟩) (fan.leaves p) (fan.edges p)
  exact compose e (compose under (MarkerRank.intoStem ..))

theorem runEdge {p : Values} (positive : ∀ i, 0<p i) {F : Frame} (h : HasRun F) :
    Enters edgeTree (model p F) := by
  induction h with
  | @here i fan kids =>
    rw [modelNode]; apply MarkedSpines.stemMap (a:=1)
    · have := positive i; dsimp [runSize,spacing]; omega
    · exact leafAt _
  | under hc _ ih => exact descend hc ih

theorem fanStar {p : Values} {F : Frame} (norm : F.Normal) (h : HasFan F) :
    Enters (marker 3 1) (model p F) := by
  induction h with
  | @here fan run kids marked =>
    rw [Frame.Normal] at norm
    rw [modelNode]
    apply fun emb => compose emb (MarkerRank.intoStem ..)
    let arms := NativeCharts.arms (fan.leaves p) (fan.edges p) (kids.map (model p))
    have enough : 3≤arms.length := by
      have base := norm.2.1 marked; simp [arms,NativeCharts.arms]; omega
    apply (constructorLaw 0 0 (fun _ : Fin 3 => leaf) arms.get).mpr
    exact Or.inl ⟨rfl,fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt enough⟩,
      fun _ _ eq => Fin.ext (congrArg (fun i : Fin arms.length => i.val) eq),fun _ => leafAt _⟩
  | under hc _ ih => rw [Frame.Normal] at norm; exact descend hc (ih (norm.2.2 _ hc))

def fixedIndex (l e : Nat) (xs : List Mono) (i : Fin xs.length) :
    Fin (NativeCharts.arms l e xs).length := ⟨l+e+i.val,by simp [NativeCharts.arms]; omega⟩

theorem fixedGet (l e : Nat) (xs : List Mono) (i : Fin xs.length) :
    (NativeCharts.arms l e xs).get (fixedIndex l e xs i)=xs.get i := by
  rw [List.get_eq_getElem,OuterReserveSaturation.getArm]
  have far : ¬(fixedIndex l e xs i).val<l+e := by dsimp [fixedIndex]; omega
  rw [if_neg (by dsimp [fixedIndex]; omega),dif_neg far]
  simp [fixedIndex,Nat.sub_sub,Nat.add_comm]

theorem splitFork {p : Values} (positive : ∀ i, 0<p i) {F : Frame} (h : SplitRuns F) :
    Enters doubleEdge (model p F) := by
  induction h with
  | @here run fan kids i j ne hi hj =>
    rw [modelNode]; apply fun emb => compose emb (MarkerRank.intoStem ..)
    let xs := kids.map (model p)
    let pick (a : Fin kids.length) : Fin xs.length := ⟨a.val,by simp [xs]⟩
    let index (a : Fin kids.length) := fixedIndex (fan.leaves p) (fan.edges p) xs (pick a)
    let f (k : Fin 2) := index (if k.val=0 then i else j)
    apply (constructorLaw 0 0 (pairKids edgeTree edgeTree) (NativeCharts.arms _ _ xs).get).mpr
    refine Or.inl ⟨rfl,f,?_,?_⟩
    · intro a b eq
      have bind : (if a.val=0 then i else j)=(if b.val=0 then i else j) := by
        have := congrArg Fin.val eq; dsimp [f,index,fixedIndex,pick] at this
        apply Fin.ext; omega
      have aa := a.isLt; have bb := b.isLt; apply Fin.ext
      split at bind <;> split at bind <;> first | omega | exact (ne bind).elim | exact (ne bind.symm).elim
    · intro a
      have ex := fixedGet (fan.leaves p) (fan.edges p) xs (pick (if a.val=0 then i else j))
      change Enters _ ((NativeCharts.arms _ _ xs).get (fixedIndex _ _ xs (pick (if a.val=0 then i else j))))
      rw [ex]
      simp only [pairKids,ite_self]
      split
      · simpa [pick,xs,List.get_eq_getElem] using runEdge positive hi
      · simpa [pick,xs,List.get_eq_getElem] using runEdge positive hj
  | under hc _ ih => exact descend hc ih

theorem noncomb {p : Values} (positive : ∀ i, 0<p i) {F : Frame} (normal : F.Normal) (mixed : Mixed F) :
    ¬CombLevels.Full (real (model p F)) := by
  intro valid
  have clean := fullClean valid
  rcases mixed with fan|split
  · exact clean.1 (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp (fanStar normal fan)))
  · exact clean.2 (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp (splitFork positive split)))

#print axioms noncomb
end DoubleMarksWitness
