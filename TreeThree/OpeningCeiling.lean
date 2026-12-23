import TreeThree.Bracket
import TreeThree.JointHorizon
import TreeThree.OpeningTwo

/-! After a maximizing pair, the third move is a terminal of total
weight three in the collapsed code. Its bag costs two. The only
possibilities are two singletons, or a single tree of size two. -/
namespace TreeThree.OpeningCeiling
open TreeResearch GlobalExchange Small Opening Upper
open FriedmanOrderBridge (TREE)

def void : Code := .tree .empty []
def twig : Code := .tree .empty (fill .unit [] [void])
def nextCode (vs : List Code) : Code := .tree .unit [bagCover U vs]
def fork := nextCode [void,void]
def pathCode := nextCode [twig]

private theorem emptyForest {xs : List Raw} (ok : ∀ x ∈ xs, Valid U x)
    (costs : (xs.map cost).sum = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := (ok x (.head _)).tree_pos
    rw [List.map_cons,List.sum_cons] at costs
    omega

private theorem atOne {x : Raw} (ok : Valid U x) (c : cost x = 1) : Covers U void x := by
  cases ok with
  | @node _ _ t y xs arity label all =>
    rcases arity with rfl | rfl
    · change Valid .unit y at label
      cases label
      rw [cost,cost] at c
      have := emptyForest all (by omega)
      subst xs
      exact Covers.tree (starChange .unit .empty [] []) Covers.unit .nil
    · change Valid .empty y at label
      cases label

private theorem atTwo {x : Raw} (ok : Valid U x) (c : cost x = 2) : Covers U twig x := by
  cases ok with
  | @node _ _ t y xs arity label all =>
    rcases arity with rfl | rfl
    · change Valid .unit y at label
      cases label
      rw [cost,cost] at c
      cases xs with
      | nil => simp at c
      | cons z zs =>
        rw [List.map_cons,List.sum_cons] at c
        have h := all z (.head _)
        have hp := h.tree_pos
        have sub : ∀ x ∈ zs, Valid U x := fun x m => all x (.tail _ m)
        have := emptyForest sub (by omega)
        subst zs
        exact Covers.tree (starChange .unit .empty [] [void]) Covers.unit
          (.cons (atOne h (by omega)) .nil)
    · change Valid .empty y at label
      cases label

private theorem terminal {xs : List Raw} {vs : List Code}
    (h : Across (fun x v => Covers U v x) xs vs) :
    Covers D (nextCode vs) (.node (some 0) (.bag xs) []) :=
  Covers.tree (finiteChange .unit (.bag U) (bagCover U vs) [] [] [] rfl)
    (Covers.bag h) .nil

theorem casesTwo {xs : List Raw} (ok : ∀ x ∈ xs, Valid U x)
    (costs : cost (.bag xs) = 2) :
    Covers D fork (.node (some 0) (.bag xs) []) ∨
    Covers D pathCode (.node (some 0) (.bag xs) []) := by
  rw [cost] at costs
  cases xs with
  | nil => simp at costs
  | cons x xs =>
    have h := ok x (.head _)
    have hp := h.tree_pos
    rw [List.map_cons,List.sum_cons] at costs
    cases xs with
    | nil =>
      simp only [List.map_nil,List.sum_nil] at costs
      exact .inr (terminal (.cons (atTwo h (by omega)) .nil))
    | cons y ys =>
      have g := ok y (.tail _ (.head _))
      have gp := g.tree_pos
      rw [List.map_cons,List.sum_cons] at costs
      cases ys with
      | nil => exact .inl (terminal (.cons (atOne h (by omega)) (.cons (atOne g (by omega)) .nil)))
      | cons z zs =>
        rw [List.map_cons,List.sum_cons] at costs
        omega

private theorem entry {vs : List Code}
    (mem : vs ∈ Joint.pool (fun i => Joint.cuts U (min i 2)) 2) :
    nextCode vs ∈ Joint.cuts D 3 := by
  unfold D
  rw [Joint.cuts]
  refine List.mem_flatMap.mpr ⟨2,by decide,List.mem_flatMap.mpr
    ⟨[],Joint.nil_mem ..,Joint.mem_roots.mpr (.inr ⟨[],.bag U,[],bagCover U vs,rfl,rfl,?_,rfl⟩)⟩⟩
  change bagCover U vs ∈ Joint.cuts (.bag U) 2
  rw [Joint.cuts]
  exact List.mem_map_of_mem mem

private theorem leafCut : void ∈ Joint.cuts U 1 := by
  unfold U
  rw [Joint.cuts]
  exact List.mem_flatMap.mpr ⟨0,by decide,List.mem_flatMap.mpr
    ⟨[],Joint.nil_mem ..,Joint.mem_roots.mpr (.inl ⟨.empty,by rw [Joint.cuts]; exact .head _,rfl⟩)⟩⟩

private theorem twigCut : twig ∈ Joint.cuts U 2 := by
  unfold U
  rw [Joint.cuts]
  exact List.mem_flatMap.mpr ⟨0,by decide,List.mem_flatMap.mpr
    ⟨[void],Joint.cons_mem.mpr ⟨1,by decide,by decide,leafCut,Joint.nil_mem ..⟩,
     Joint.mem_roots.mpr (.inl ⟨.empty,by rw [Joint.cuts]; exact .head _,rfl⟩)⟩⟩

theorem forkCut : fork ∈ Joint.cuts D 3 :=
  entry (Joint.cons_mem.mpr ⟨1,by decide,by decide,leafCut,
    Joint.cons_mem.mpr ⟨1,by decide,by decide,leafCut,Joint.nil_mem ..⟩⟩)

theorem pathCut : pathCode ∈ Joint.cuts D 3 :=
  entry (Joint.cons_mem.mpr ⟨2,by decide,by decide,twigCut,Joint.nil_mem ..⟩)


open Upper.Collapse (code Avoid pack packValid)

private theorem coded {T : Bi} (zero : T.colour (NativeAddresses.root T) = 0) (s : T.n = 3) :
    Covers D fork (code 0 T) ∨ Covers D pathCode (code 0 T) := by
  have v : Valid D (code 0 T) := packValid 0 _
  have c := (Upper.Collapse.size 0 T).trans s
  have eq : code 0 T = .node (some 0)
      (.bag (Upper.Collapse.forest ⟨T,NativeAddresses.root T⟩)) [] := by
    rw [code,pack,if_pos zero]
  rw [eq] at v c ⊢
  rw [cost,List.map_nil,List.sum_nil] at c
  cases v with
  | node _ label _ =>
    change Valid (.bag U) _ at label
    cases label with
    | bag ok => exact casesTwo ok (by omega)

private theorem avoid {T : Bi} {y : Bit} (h : ¬ E (edge 0 y) T) : Avoid 0 y T :=
  fun i j a b c d => h (edge_iff.mpr ⟨i,j,c,d,a,b⟩)

private theorem treeCap {Y : Bit} {S : Bi} {xs : List Bi} {p : Code}
    (cov : Covers D p (code 0 S)) (hs : Avoid 0 Y S)
    (law : TreeLegal 4 xs)
    (rest : ∀ T ∈ xs, Avoid 0 Y T ∧ ¬E S T) :
    Sequence p 4 xs.length := by
  have leg {n : Nat} {ts : List Bi} (h : TreeLegal n ts)
      (good : ∀ T ∈ ts, Avoid 0 Y T) : Legal Emb cost n (ts.map (code 0)) := by
    induction ts generalizing n with
    | nil => trivial
    | cons T ts ih =>
      refine ⟨(Upper.Collapse.size 0 T) ▸ h.1,?_,ih h.2.2 (fun _ m => good _ (.tail _ m))⟩
      intro z hz e
      obtain ⟨W,m,rfl⟩ := List.mem_map.mp hz
      exact h.2.1 W m (Upper.Collapse.reflect (good T (.head _)) (good W (.tail _ m)) e)
  obtain ⟨r,refl,rep⟩ := cov
  have all (z : Raw) (m : z ∈ xs.map (code 0)) : Represents p r z := by
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨ok,no⟩ := rest T k
    exact rep _ (packValid 0 _) (fun e => no (Upper.Collapse.reflect hs ok e))
  obtain ⟨ys,ok,v,len,_⟩ := Upper.lift (leg law (fun T k => (rest T k).1)) refl all
  exact ⟨ys,ok,v,len.trans (List.length_map _)⟩

def fromBranches (f : Code → Nat → Nat) := max (f fork 4) (f pathCode 4)

def branch := fromBranches Joint.bound

def Controls (f : Code → Nat → Nat) :=
  ∀ {p n k}, Sequence p n k → n + k ≤ f p n

private theorem compare {f} (pay : Controls f) {y : Bit} {T : Bi} (size : T.n = 3)
    (zero : ∀ i, T.meet i ⟨0,T.nonempty⟩ = ⟨0,T.nonempty⟩)
    (label : T.colour ⟨0,T.nonempty⟩ = 0) (h : ¬ E (edge 0 y) T) :
    4 + score OpeningLift.anyTree (edge 0 y,T) ≤ fromBranches f := by
  have zr : NativeAddresses.root T = ⟨0,T.nonempty⟩ :=
    (NativeAddresses.above T _).symm.trans (zero _)
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after OpeningLift.anyTree (edge 0 y,T))).1
  have good (S) (k : S ∈ xs) : Avoid 0 y S ∧ ¬ E T S :=
    ⟨avoid (all S k).2.1,(all S k).2.2⟩
  rw [score,←len]
  rcases coded (T:=T) (by rwa [zr]) size with c|c
  · exact (pay (treeCap c (avoid h) ok good)).trans (Nat.le_max_left _ _)
  · exact (pay (treeCap c (avoid h) ok good)).trans (Nat.le_max_right _ _)

/-- Only these two cuts, both at turn 4, are required for the collapsed bound. -/
theorem restrictedBy {f} (pay : Controls f) : TREE 3 + 1 ≤ fromBranches f := by
  have d : 4 + score OpeningLift.anyTree OpeningHC.D ≤ fromBranches f :=
    compare pay rfl (by decide) rfl (Pairs.valid (OpeningTwo.sub (p:=OpeningHC.D)
      (by simp [OpeningTwo.two]))).2.2.2.2
  have e : 4 + score OpeningLift.anyTree OpeningHC.E₀ ≤ fromBranches f :=
    compare pay rfl (by decide) rfl (Pairs.valid (OpeningTwo.sub (p:=OpeningHC.E₀)
      (by simp [OpeningTwo.two]))).2.2.2.2
  rw [OpeningTwo.exactTwo.1]
  omega

theorem restricted : TREE 3 + 1 ≤ branch :=
  restrictedBy (f:=Joint.bound) (fun h => Joint.cap h)

def limit := min (Joint.bound three 1) branch - 1

theorem upper : TREE 3 ≤ limit := by
  have h := Joint.native
  rw [←FriedmanOrderBridge.TREE_eq_native] at h
  have k := restricted
  unfold limit
  omega

theorem monotone : limit ≤ Joint.limit := by
  have h : branch ≤ Joint.bound D 3 := Nat.max_le.mpr ⟨Joint.step forkCut,Joint.step pathCut⟩
  unfold limit Joint.limit
  omega

#print axioms casesTwo
#print axioms restricted
#print axioms upper
#print axioms monotone

/- The previous first list has 27 entries counting repeated descriptions. -/
set_option maxHeartbeats 1000000 in
theorem oldLength : (Joint.cuts D 3).length = 27 := by
  simp (config := {decide := true}) only [D,U,Joint.roots,Joint.pool,Joint.cuts,
    List.range_succ,List.range_zero,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.append_nil,List.nil_append,Nat.reduceSub,Nat.min_def,
    if_true,if_false,List.cons_append,Nat.sub_zero,Nat.zero_sub,Nat.add_zero,List.drop,
    List.length_cons,List.length_nil,Nat.reduceAdd]

theorem discarded : Code.tree .empty [.bag U] ∈ Joint.cuts D 3 ∧
    Code.tree .empty [.bag U] ≠ fork ∧ Code.tree .empty [.bag U] ≠ pathCode := by
  refine ⟨?_,?_⟩
  case refine_2 => constructor <;> intro h <;> cases h
  unfold D
  rw [Joint.cuts]
  exact List.mem_flatMap.mpr ⟨0,by decide,List.mem_flatMap.mpr
    ⟨[],Joint.nil_mem ..,Joint.mem_roots.mpr (.inl ⟨.empty,by rw [Joint.cuts]; exact .head _,rfl⟩)⟩⟩

def high := Bracket.last limit

theorem interval :
    Bracket.low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ high ∧ high ≤ Bracket.high := by
  have h := upper
  have m := monotone
  have c : 8 ≤ TREE 3 := Bracket.enough.trans BandTail.lower
  have below := Bracket.inverse (by omega : 7 ≤ limit) (TREEn.u 0)
  have cap := (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)
  refine ⟨Bracket.interval.1,below.mp (Bracket.formula ▸ h),?_⟩
  exact (Bracket.inverse (by omega : 7 ≤ Joint.limit) high).mp (cap.trans m)

theorem bounds :
    Bracket.score Bracket.low ≤ TREE 3 ∧ TREE 3 ≤ Bracket.score high ∧
    Bracket.score high ≤ Bracket.score Bracket.high ∧ Bracket.score high ≤ limit ∧
    limit ≤ Joint.limit := by
  obtain ⟨_,a,b⟩ := interval
  have c : 8 ≤ limit := Bracket.enough.trans (BandTail.lower.trans upper)
  refine ⟨Bracket.bounds.2.1,?_,Bracket.mono b,?_,monotone⟩
  · rw [Bracket.formula]
    exact Bracket.mono a
  · exact (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)

theorem packed : TREE 3 = Packed.value (Bracket.score high) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.1

#print axioms oldLength
#print axioms discarded
#print axioms bounds
#print axioms packed
end TreeThree.OpeningCeiling
