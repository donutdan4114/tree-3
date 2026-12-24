import TreeThree.SingleSideSeparate

/-! For either order of the fork and path choices, a longest play
exists in the full Three game. No assumption on the winning choice
is carried over from the play used to witness existence. -/
noncomputable section
namespace TreeThree.SingleSide
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)
open UpperSteps (After Shallow branch edge double sizes term)
open FiveRows (side sideSize)
open SideSteps (One Many)
open RayShape (ray chain)
variable {b : Bool}

theorem replace {us ts : List Trio}
    (opt : Opt s TrioMore.Three (pre++xs++ts))
    (p : Play (s+pre.length) us) (h : ∀ v ∈ us, TrioMore.Three v)
    (len : us.length = xs.length)
    (early : ∀ u ∈ pre, ∀ v ∈ us, ¬ Match u v)
    (late : ∀ v ∈ us, ∀ w ∈ ts, ¬ Match v w) :
    Opt s TrioMore.Three (pre++us++ts) := by
  obtain ⟨a,b,c⟩ := splitLegal opt.1
  obtain ⟨f,_,_⟩ := splitLegal a
  rw [List.length_append,←len,←List.length_append] at b
  refine ⟨DecimalExchange.join (DecimalExchange.join f p early) b ?_,?_,?_⟩
  · intro u i
    rcases List.mem_append.mp i with m|m
    · exact c u (List.mem_append_left _ m)
    exact late u m
  · intro v m
    rcases List.mem_append.mp m with i|i
    · rcases List.mem_append.mp i with j|j
      · exact opt.2.1 _ (List.mem_append_left _ (List.mem_append_left _ j))
      exact h v j
    exact opt.2.1 _ (List.mem_append_right _ i)
  intro ls l g
  simpa only [List.length_append,len] using opt.2.2 _ l g

theorem attain (eq : k = leaves-1) (b : Bool) :
    ∃ a c d e f ts, Opt Trio.initial TrioMore.Three
      (a::c::d::e::f::beginRow k b ts) := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨xs,play,all,len⟩ := (TrioMore.tripleSpec Trio.initial).1
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play all len
  have long := BinaryDelay.length (by decide : 42 ≤ Trio.initial) opt
  have bound := BinaryDelay.reach (by decide : 42 ≤ Trio.initial)
  match xs with
  | [] => rw [List.length_nil] at long; omega
  | [_] => rw [List.length_cons,List.length_nil] at long; omega
  | a::c::zs =>
    have i := JointForce.first eq opt
    have j := JointForce.monoRow eq opt
    obtain ⟨d,e,f,rest,leaf,unary,pairs,tail,rfl,l,h,u,m,p,q,r,t⟩ := SideSteps.stages eq opt
    obtain ⟨ys,n,z⟩ := choose eq b m
    let ts := leaf++(unary++(pairs++tail))
    simp only [List.cons_append,List.append_assoc] at opt
    have hit (y) (a : y ∈ ts) : Fixed k (branch k) y ∨ Fixed k (up (B k)) y ∨
        MiddleCut.Pairs k y ∨ MarkedCut.Later k y := by
      simp only [ts,List.mem_append] at a
      exact a.imp (p.2.1 _) (fun k => k.imp (q.2.1 _) (fun l => l.imp (r.2.1 _) (t.2.1 _)))
    have o := replace (pre:=[a,c,d,e,f]) (xs:=rest) (ts:=ts) (us:=beginRow k b ys)
      (s:=Trio.initial) (by simpa only [List.append_assoc,List.cons_append,List.nil_append,ts] using opt)
      n.1 (fun y v => MiddleCut.productThree hk (productOf hk (n.2.1 _ v))) z
      (fun y v x w => prior hk i j l h u (n.2.1 _ w) y v)
      (fun y v x w => future hk (n.2.1 _ v) (hit x w))
    refine ⟨a,c,d,e,f,ys++ts,?_⟩
    simpa only [beginRow,List.cons_append,List.nil_append] using o

#print axioms replace
#print axioms attain
end TreeThree.SingleSide
end
