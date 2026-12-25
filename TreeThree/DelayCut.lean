import TreeThree.DelayCost

/-! Induction on the size of the free arm gives a full-cost cut. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}

/-- The cut has an exact component, is fully paid, and excludes every
played high pair from the entire remaining suffix. -/
def CutAt (n : Nat) (A : Tree 1) (xs : List Trio) :=
  ∃ pre x tail C, xs = pre ++ x::tail ∧ (∀ u ∈ pre, ¬ Reach n A u) ∧
    Both x (row (n+1) A C) ∧ Big (n+1) C ∧
    reserve ≤ 2*pre.length + (3*(n+4)+4) + 3 ∧
    cost x = 3*(n+4)+4+pre.length ∧ ∀ y ∈ x::tail, ¬ High n A y

private theorem reachesLater (e : pre ++ ys = tail ++ x::xs) (h : ∀ u ∈ pre, ¬ Reach n A u)
    (r : Reach n A x) : pre.length ≤ tail.length ∧ ∀ y ∈ x::xs, y ∈ ys := by
  induction pre generalizing tail with
  | nil =>
    rw [List.nil_append] at e
    exact ⟨Nat.zero_le _,fun y i => e.symm ▸ List.mem_append_right _ i⟩
  | cons u pre ih =>
    cases tail with
    | nil =>
      have a := (List.cons.inj e).1
      exact (h u (.head _) (a.symm ▸ r)).elim
    | cons v tail =>
      obtain ⟨l,k⟩ := ih (List.cons.inj e).2 (fun z i => h _ (.tail _ i))
      exact ⟨Nat.succ_le_succ l,k⟩

theorem CutAt.limit (k : CutAt n A (pre ++ x::xs)) (r : Reach n A x) :
    reserve ≤ 2*pre.length + (3*(n+4)+4) + 3 ∧ ∀ y ∈ x::xs, ¬ High n A y := by
  obtain ⟨_,_,_,_,e,h,_,_,d,_,b⟩ := k
  obtain ⟨l,t⟩ := reachesLater e.symm h r
  exact ⟨by omega,fun y i => b y (t y i)⟩

private theorem earliest (r : ∃ u ∈ xs, Reach n A u) :
    ∃ pre x tail, xs = pre ++ x::tail ∧ (∀ u ∈ pre, ¬ Reach n A u) ∧ Reach n A x := by
  induction xs with
  | nil => simp at r
  | cons x xs ih =>
    by_cases h : Reach n A x
    · exact ⟨[],x,xs,rfl,by simp,h⟩
    obtain ⟨u,i,a⟩ := r
    obtain ⟨pre,y,tail,e,m,j⟩ := ih ⟨u,(List.mem_cons.mp i).resolve_left (fun z => h (z ▸ a)),a⟩
    exact ⟨x::pre,y,tail,by rw [e]; rfl,List.forall_mem_cons.mpr ⟨h,m⟩,j⟩

theorem Small.below (a : Small n A) (d : Big (n+1) D) (e : E D A) : Small n D :=
  ⟨d,⟨fun u => a.2.1.1 (ProfileTrees.law.trans u e),
    fun u => a.2.1.2 (ProfileTrees.law.trans u e)⟩,(ProfileTrees.mono e).trans a.2.2⟩

theorem cutAt (eq : n+1 = leaves-1) (o : Opt (3*(n+4)+4) (Remaining n) xs)
    (a : Small n A) : CutAt n A xs := by
  induction A using (measure fun T : Tree 1 => T.n).wf.induction with
  | h A ih =>
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have sp := spikeBig hn
  obtain ⟨u,i,g⟩ := placed hn a o
  have h : Both u (row (n+1) (spike n) A) := ⟨g.2,g.1⟩
  have ru : Reach n A u := ⟨_,_,Inside.swap h,a.1,sp,ProfileTrees.law.refl _⟩
  obtain ⟨pre,x,tail,rfl,early,r⟩ := earliest ⟨u,i,ru⟩
  obtain ⟨D,C,b,d,c,e⟩ := r
  have size : D.n = A.n := by
    by_contra ne
    have lt : D.n < A.n := lt_of_le_of_ne (ProfileTrees.mono e) ne
    have k := ih D lt (a.below d e)
    have z := (k.limit ⟨_,_,b,d,c,ProfileTrees.law.refl _⟩).2
    have j := (List.mem_append.mp i).resolve_left (fun p => early u p ru)
    exact z u j ⟨_,_,h,sp,a.1,.inl (ProfileTrees.law.refl _),.inr (.inr ⟨e,lt⟩)⟩
  have w : Both x (row (n+1) A C) :=
    ⟨TrioNext.law.trans b.1 (MixOrder.vec (ProfileTrees.law.refl _) e (ProfileTrees.law.refl _)),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) (TrioNext.reverse e size)
        (ProfileTrees.law.refl _)) b.2⟩
  have stop : StopRule n A tail := by
    rintro p y t rfl ⟨F,V,z,f,v,ef,l⟩
    have k := ih F l (a.below f ef)
    rw [show pre ++ x::(p ++ y::t) = (pre ++ x::p) ++ y::t by simp] at k o
    have no := (k.limit ⟨_,_,z,f,v,ProfileTrees.law.refl _⟩).2
    exact fun u i => stoppedBelow hn a ef l (o.2.1 u (List.mem_append_right _ i)) (no u i)
  obtain ⟨l,cost,all⟩ := firstReach eq o early a c w stop
  have low : ¬ High n A x := Reach.low hn a.2.1 ⟨_,_,b,d,c,e⟩
  exact ⟨_,_,_,_,rfl,early,w,c,l,cost,List.forall_mem_cons.mpr ⟨low,all⟩⟩

#print axioms CutAt.limit
#print axioms Small.below
#print axioms cutAt
end TreeThree.AfterSpike
end
