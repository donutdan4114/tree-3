import MarkedComparison

namespace MarkedReflection
open MarkedFrame MarkedShape MarkedComparison MarkedWeights
open NativeComb (Mono leaf)
open NativeBranches (Enters graft)
abbrev tip := Plan.node 0 []
abbrev twig := Plan.node 1 []
def arms (l e : Nat) (cs : List Plan) := List.replicate l tip ++ List.replicate e twig ++ cs
def render (p : Values) : Frame → Plan
  | .node r fan cs =>
    .node (runSize p r) (arms (fan.leaves p) (fan.edges p) (cs.map (render p)))

theorem tipTree : tree tip=leaf := by
  rw [treeNode]; apply congrArg (graft 0); funext i; exact i.elim0
theorem twigTree : tree twig=SortedFans.edgeTree := by
  rw [treeNode]; apply congrArg MarkerRank.unary; exact (treeNode 0 []).symm.trans tipTree

theorem graftList (cs : List Plan) : graft 0 (fun i : Fin cs.length => tree (cs.get i))=
    graft 0 (cs.map tree).get := by
  apply graftCast (List.length_map _).symm
  intro i; simp [List.get_eq_getElem]

theorem native (p : Values) (F : Frame) : tree (render p F)=model p F := by
  cases F with
  | node r f cs =>
    rw [render,treeNode,modelNode,graftList]; congr 1
    change graft 0 ((arms _ _ _).map tree).get=graft 0 (NativeCharts.arms _ _ _).get
    have eq : ((cs.map (render p)).map tree)=cs.map (model p) := by
      rw [List.map_map]; apply List.map_congr_left
      intro c hc; exact native p c
    have listEq : (arms (f.leaves p) (f.edges p) (cs.map (render p))).map tree =
        NativeCharts.arms (f.leaves p) (f.edges p) (cs.map (model p)) := by
      simp only [arms,NativeCharts.arms,List.map_append,List.map_replicate,tipTree,twigTree,eq]
    rw [listEq]
termination_by sizeOf F
decreasing_by subst F; have := List.sizeOf_lt_of_mem hc; simp_wf; omega

theorem childCount {f : Fan} {cs : List Frame} (nf : f≠.none → 3≤cs.length) (p : Values) :
    2≤(arms (f.leaves p) (f.edges p) (cs.map (render p))).length ↔ 2≤cs.length := by
  have h : f=.none ∨ f≠.none := Classical.em _
  rcases h with rfl|nz
  · simp [arms,Fan.leaves,Fan.edges]
  · have := nf nz
    simp [arms]; omega

theorem regular (p : Values) (F : Frame) (n : F.Normal) : Regular (render p F) := by
  cases F with
  | node r f cs =>
    rw [Frame.Normal] at n; rw [render,Regular]
    constructor
    · by_cases z : f=.none
      · subst f; simpa [arms,Fan.leaves,Fan.edges] using n.1
      · have h := n.2.1 z; simp [arms]; omega
    · intro c hc
      simp only [arms,List.mem_append,List.mem_map] at hc
      rcases hc with (ha|ha)|⟨x,hx,rfl⟩
      · rw [List.eq_of_mem_replicate ha]; simp [tip,Regular]
      · rw [List.eq_of_mem_replicate ha]; simp [twig,Regular]
      · exact regular p x (n.2.2 x hx)
termination_by sizeOf F
decreasing_by subst F; have := List.sizeOf_lt_of_mem hx; simp_wf; omega

theorem sumCat (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

def frameMass : Frame → Nat
  | .node _ _ cs => flag (2≤cs.length)+(cs.map frameMass).sum

theorem massEq (p : Values) (F : Frame) (n : F.Normal) : mass (render p F)=frameMass F := by
  cases F with
  | node r f cs =>
    rw [Frame.Normal] at n; rw [render,massNode,frameMass]
    have count := childCount n.2.1 p
    have inner : ((cs.map (render p)).map mass)=cs.map frameMass := by
      rw [List.map_map]; apply List.map_congr_left
      intro z hz; exact massEq p z (n.2.2 z hz)
    have small (k : Nat) : mass (.node k [])=0 := by simp [massNode,flag]
    rw [Nat.le_antisymm (flagMono count.mp) (flagMono count.mpr)]
    simp only [arms,List.map_append,List.map_replicate,tip,twig,small,inner,sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add]
termination_by sizeOf F
decreasing_by subst F; have := List.sizeOf_lt_of_mem hz; simp_wf; omega

def hits (p : Values) (k : Nat) (xs : List (Fin 3)) := (xs.filter (fun i => decide (k≤p i))).length

theorem hitsCat (p : Values) (k : Nat) (xs ys : List (Fin 3)) :
    hits p k (xs++ys)=hits p k xs+hits p k ys := by simp [hits,List.filter_append]

theorem oneHit (p : Values) (k : Nat) (i : Fin 3) : hits p k [i]=flag (k≤p i) := by
  by_cases h : k≤p i <;> simp [hits,flag,h]

theorem runHits (p : Values) (k : Nat) (hk : 0<k) (r : Option (Fin 3)) :
    flag (spacing*k≤runSize p r)=hits p k r.toList := by
  cases r with
  | none => simp [runSize,hits,flag,spacing]; omega
  | some i => rw [Option.toList_some,oneHit]; apply Nat.le_antisymm <;> apply flagMono <;> simp only [runSize,spacing] <;> omega

theorem nonleafTip : nonleaf tip=0 := by rw [nonleaf,tipTree]; rfl
theorem nonleafTwig : nonleaf twig=1 := by rw [nonleaf,twigTree]; rfl

theorem fixedNonleaf (ys : List Plan) : (ys.map nonleaf).sum≤ys.length := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    have h : nonleaf x≤1 := by unfold nonleaf flag; split <;> decide
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem fanHits (p : Values) (k : Nat) (hk : 0<k) (f : Fan) (order : f.Ordered p) (cs : List Plan) (small : cs.length≤32) :
    flag (spacing*k≤(arms (f.leaves p) (f.edges p) cs).length) +
      flag (spacing*k≤((arms (f.leaves p) (f.edges p) cs).map nonleaf).sum)=hits p k f.marks := by
  have short := fixedNonleaf cs
  simp only [arms,List.length_append,List.length_replicate,List.map_append,List.map_replicate,
    nonleafTip,nonleafTwig,sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
  have calcFlag (u z : Nat) (sz : z≤32) : flag (spacing*k≤spacing*u+z)=flag (k≤u) := by
    have eq : (spacing*k≤spacing*u+z) ↔ k≤u := by unfold spacing; omega
    exact Nat.le_antisymm (flagMono eq.mp) (flagMono eq.mpr)
  have zero (z : Nat) (sz : z≤32) : flag (spacing*k≤z)=0 := by
    simp [flag,spacing]; omega
  cases f with
  | none => simp [Fan.leaves,Fan.edges,Fan.marks,hits,zero _ small,zero _ (Nat.le_trans short small)]
  | single i => simp [Fan.leaves,Fan.edges,Fan.marks,oneHit,calcFlag _ _ small,zero _ (Nat.le_trans short small)]
  | double i j =>
    change p i≤p j at order
    have ar : spacing*(p j-p i)+spacing*p i=spacing*p j := by unfold spacing; omega
    have eq : hits p k [i,j]=flag (k≤p i)+flag (k≤p j) := by
      change hits p k ([i]++[j])=_; rw [hitsCat,oneHit,oneHit]
    simp only [Fan.edges,Fan.leaves,Fan.marks,ar,calcFlag _ _ small,calcFlag _ _ (Nat.le_trans short small),eq]
    omega

theorem exactScore (p : Values) (k : Nat) (hk : 0<k) (F : Frame) (bounded : F.fixed≤32)
    (order : F.Ordered p) : score (spacing*k) (render p F)=hits p k F.marks := by
  cases F with
  | node r f cs =>
    rw [Frame.fixed] at bounded; rw [Frame.Ordered] at order
    have small : (cs.map (render p)).length≤32 := by rw [List.length_map]; have := kidsBound cs; omega
    have tiny (a : Nat) (sz : a≤1) : score (spacing*k) (.node a [])=0 := by
      simp [score,flag,spacing]; omega
    have inner (xs : List Frame) (all : ∀x∈xs,x∈cs) :
        ((xs.map (render p)).map (score (spacing*k))).sum=hits p k (xs.flatMap Frame.marks) := by
      induction xs with
      | nil => simp [hits]
      | cons x xs ih =>
        have mem := all x (by simp)
        have bound : x.fixed≤32 := by have := NativeChildren.memberBound (List.mem_map_of_mem (f:=Frame.fixed) mem); omega
        have g := exactScore p k hk x bound (order.2 x mem)
        rw [List.map_cons,List.map_cons,List.sum_cons,List.flatMap_cons,hitsCat,g,
          ih (fun y hy => all y (List.mem_cons_of_mem x hy))]
    have inside := inner cs (fun _ h => h)
    have site := fanHits p k hk f order.1 (cs.map (render p)) small
    have sum : ((arms (f.leaves p) (f.edges p) (cs.map (render p))).map (score (spacing*k))).sum=hits p k (cs.flatMap Frame.marks) := by
      simp only [arms,List.map_append,List.map_replicate,tip,twig,tiny 0 (by decide),tiny 1 (by decide),
        sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add,inside]
    rw [render,score,Frame.marks,hitsCat,hitsCat,runHits p k hk r,sum]
    omega
termination_by sizeOf F
decreasing_by subst F; have := List.sizeOf_lt_of_mem mem; simp_wf; omega

theorem thresholds {p q : Values} {F : Frame} (normal : F.Normal) (bounded : F.fixed≤32)
    (src : F.Ordered p) (dst : F.Ordered q) (e : Enters (model p F) (model q F)) (k : Nat) (hk : 0<k) :
    hits p k F.marks≤hits q k F.marks := by
  rw [←native,←native] at e
  have count := scoreMono (spacing*k) _ _ (regular p F normal) (regular q F normal)
    ((massEq p F normal).trans (massEq q F normal).symm) e
  rwa [exactScore p k hk F bounded src,exactScore q k hk F bounded dst] at count

#print axioms thresholds
end MarkedReflection
