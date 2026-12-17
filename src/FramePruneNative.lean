import FramePrune
import OuterReserveSaturation
import NativeChartOrder

namespace FramePruneNative
open MarkedSelection MarkedFrame FramePrune
open NativeCharts (Form build base)
open NativeBranches (Enters graft constructorLaw real)
open NativeComb (Mono leaf ident compose leafAt)
open NativeChartOrder (appendSub repeatSub stemOrder baseOrder)
open NativeWQO (Sub)
open OuterReserveSaturation (cap)
open SortedFans (edgeTree)

def clipped (v : Nat) (p : Values) (F : Frame) := build (cap v (expand p F))

theorem clippedNode (v : Nat) (p : Values) (r : Option (Fin 3)) (f : Fan) (kids : List Frame) :
    clipped v p (.node r f kids)=MarkerRank.stem (min (runSize p r) v)
      (base (min (f.leaves p) v) (min (f.edges p) v) (kids.map (clipped v p))) := by
  simp only [clipped,expand,cap,build,List.map_map,Function.comp_def]; rfl

theorem noArms : base 0 0 []=leaf := by
  unfold base leaf
  apply congrArg (graft 0); funext i; exact i.elim0

theorem clippedStub (v : Nat) (p : Values) : clipped v p stub=leaf := by
  rw [stub,clippedNode]; simp [runSize,Fan.leaves,Fan.edges,MarkerRank.stem,noArms]

theorem forkArms (s : Mono) : base 0 0 [s,leaf]=NativeComb.push true s := by
  unfold base NativeComb.push
  apply congrArg (graft 0)
  funext i
  have lt : i.val<2 := i.isLt
  by_cases z : i.val=0
  · have eq : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext z
    subst i; rfl
  · have eq : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext (show i.val=1 by omega)
    subst i; rfl

theorem repeatInto {s t : Mono} (hit : Enters s t) {a b : Nat} (le : a≤b) :
    Sub Enters (List.replicate a s) (List.replicate b t) := by
  induction b generalizing a with
  | zero =>
    have az : a=0 := by omega
    subst a; exact .nil
  | succ b ih => cases a with
    | zero => exact NativeWQO.nilSub _
    | succ a => simp only [List.replicate_succ]; exact .take hit (ih (by omega))

private theorem rootMatch {xs ys : List Mono} (hit : Sub Enters xs ys) :
    Enters (graft 0 xs.get) (graft 0 ys.get) := by
  obtain ⟨f,inj,each⟩ := BinaryClassification.subPositions hit
  exact (constructorLaw ..).mpr (Or.inl ⟨rfl,f,inj,each⟩)

theorem withFan {s t l e : Nat} {xs ys : List Mono} (sub : Sub Enters xs ys)
    (space : (t=0 ∧ s+3≤l) ∨ (s≤l ∧ t+3≤e) ∨ (t=0 ∧ s+3≤e)) :
    Enters (base s t (leaf::leaf::leaf::xs)) (base l e ys) := by
  apply rootMatch
  change Sub Enters (List.replicate s leaf ++ List.replicate t edgeTree ++ (List.replicate 3 leaf ++ xs))
    (List.replicate l leaf ++ List.replicate e edgeTree ++ ys)
  rcases space with ⟨rfl,lo⟩|⟨lo,hi⟩|⟨rfl,hi⟩
  · have h := appendSub (appendSub (repeatSub leaf lo) (NativeWQO.nilSub (R:=Enters) (List.replicate e edgeTree))) sub
    simpa only [List.replicate_zero,List.append_nil,←List.append_assoc,List.replicate_append_replicate] using h
  · have mid := appendSub (repeatSub edgeTree (Nat.le_refl t)) (repeatInto (leafAt edgeTree) (show 3≤e-t by omega))
    rw [List.replicate_append_replicate,show t+(e-t)=e by omega] at mid
    have h := appendSub (appendSub (repeatSub leaf lo) mid) sub
    simpa only [←List.append_assoc] using h
  · have h := appendSub (appendSub (NativeWQO.nilSub (R:=Enters) (List.replicate l leaf))
      (repeatInto (leafAt edgeTree) hi)) sub
    simpa only [List.replicate_zero,List.append_nil,List.nil_append,←List.append_assoc,List.replicate_append_replicate] using h

theorem singletonChild {x : Mono} {ts : List Mono} (sub : Sub Enters [x] ts) : ∃t∈ts, Enters x t := by
  obtain ⟨f,_,h⟩ := BinaryClassification.subPositions sub
  let z : Fin [x].length := ⟨0,by simp⟩
  exact ⟨ts.get (f z),ts.get_mem _,h z⟩

theorem noFanMap {v k l e : Nat} {r : Option (Fin 3)} {p : Values} (xs : List Frame) (ys : List Mono)
    (run : min (runSize p r) v≤k) (center : l+e+ys.length≠1)
    (sub : Sub Enters (xs.map (clipped v p)) ys) :
    Enters (clipped v p (noFan r xs)) (MarkerRank.stem k (base l e ys)) := by
  cases xs with
  | nil =>
    rw [noFan,clippedNode]
    apply stemOrder run
    simp only [Fan.leaves,Fan.edges,Nat.zero_min,List.map_nil]
    rw [noArms]; exact leafAt _
  | cons x tail => cases tail with
    | nil =>
      obtain ⟨y,mem,hit⟩ := singletonChild sub
      cases r with
      | none =>
        change Enters (clipped v p x) _
        exact compose hit (compose (MarkedSpines.childBase mem l e) (MarkerRank.intoStem ..))
      | some i =>
        rw [noFan]; simp only [Option.isSome_some,if_true,clippedNode,List.map_cons,List.map_nil,clippedStub]
        apply stemOrder run
        simp only [Fan.leaves,Fan.edges,Nat.zero_min]
        rw [forkArms]; apply MarkedSpines.forkBase mem hit
        have := List.length_pos_of_mem mem; omega
    | cons y tail =>
      rw [noFan,clippedNode]
      apply stemOrder run
      simpa only [Fan.leaves,Fan.edges,Nat.zero_min] using baseOrder (Nat.zero_le l) (Nat.zero_le e) sub

theorem nodeMap {v k l e : Nat} {r a b : Option (Fin 3)} (p : Values)
    (xs : List Frame) (ys : List Mono)
    (rr : r.isSome=true → 4*v+256<k) (ll : a.isSome=true → 4*v+256<l) (ee : b.isSome=true → 4*v+256<e)
    (center : l+e+ys.length≠1) (sub : Sub Enters (xs.map (clipped v p)) ys) :
    Enters (clipped v p (join r (fan a b) xs)) (MarkerRank.stem k (base l e ys)) := by
  have run : min (runSize p r) v≤k := by cases r <;> simp [runSize] at * <;> omega
  by_cases free : fan a b=.none
  · rw [join,if_pos free]; exact noFanMap _ _ run center sub
  rw [join,if_neg free,clippedNode]
  simp only [List.map_cons,clippedStub]
  apply stemOrder run
  apply withFan sub
  cases a with
  | none => cases b with
    | none => exact (free rfl).elim
    | some j =>
      apply Or.inr; apply Or.inr; have := ee rfl
      simp [fan,Fan.edges,Fan.leaves]; omega
  | some i => cases b with
    | none =>
      apply Or.inl; have := ll rfl
      simp [fan,Fan.edges,Fan.leaves]; omega
    | some j =>
      apply Or.inr; apply Or.inl; have := ll rfl; have := ee rfl
      by_cases h : i≤j <;> simp [fan,h,Fan.leaves,Fan.edges] <;> omega

theorem extraction (v : Nat) (p : Values) (P : Pick) (ok : Valid (4*v+256) P)
    (well : NativeCharts.WellFormed (erase P)) : Enters (clipped v p (prune P)) (build (erase P)) := by
  cases P with
  | node k l e r a b kids =>
    rw [Valid] at ok
    rw [erase,NativeCharts.WellFormed] at well
    rw [prune,erase,build]
    apply nodeMap p _ _ ok.1 ok.2.1 ok.2.2.1 (by simpa using well.1)
    have mapped (cs : List Pick) (step : ∀c∈cs, Enters (clipped v p (prune c)) (build (erase c))) :
        Sub Enters (((cs.filter busy).map prune).map (clipped v p)) ((cs.map erase).map build) := by
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        have subs := ih (fun d m => step d (List.mem_cons_of_mem _ m))
        by_cases h : busy c=true
        · simp only [List.filter_cons,h,if_true,List.map_cons]
          exact .take (step c (by simp)) subs
        · simp only [List.filter_cons,h,if_false,List.map_cons]
          exact .skip subs
    exact mapped kids (fun c hc => extraction v p c (ok.2.2.2 c hc) (well.2 _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))
termination_by sizeOf P
decreasing_by subst P; exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf; omega)

theorem pristine {X : TreeResearch.Tree 1} {v : Nat} (small : X.n≤v)
    (p : Values) (P : Pick) (ok : Valid (4*v+256) P) (well : NativeCharts.WellFormed (erase P))
    (into : Nonempty (TreeResearch.Embedding X (real (model p (prune P))))) :
    Nonempty (TreeResearch.Embedding X (real (build (erase P)))) := by
  obtain ⟨e⟩ := OuterReserveSaturation.native small into
  obtain ⟨x⟩ := (NativeBranches.exact ..).mp (extraction v p P ok well)
  exact ⟨x.comp e⟩

#print axioms extraction
#print axioms pristine
end FramePruneNative
