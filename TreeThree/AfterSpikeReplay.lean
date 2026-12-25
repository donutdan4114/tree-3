import TreeThree.AfterSpikeChange

/-! After the replacement prefix, one new pair per old pair suffices. -/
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
open MiddleSingle (Large)
open StrictSeeds (spike form)
open MixPair (pack packSize)
open Inside (Rest)
open TrioNext (Opt)
variable {n s : Nat} {A C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

theorem replay (b : Base n A C) (p : Play s xs) (h : ∀ x ∈ xs, Rest n x)
    (miss : ∀ x ∈ xs, ¬ Match (row (n+1) A C) x) :
    ∃ ys, Play (s+4*(n+4)) ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, Change n A C x y := by
  induction xs generalizing s with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,q⟩ := change b (h _ (.head _)) (miss _ (.head _))
    obtain ⟨ys,u,l,m⟩ := ih p.2.2 (fun x i => h x (.tail _ i)) (fun x i => miss x (.tail _ i))
    rw [show s+1+4*(n+4) = s+4*(n+4)+1 by omega] at u
    refine ⟨y::ys,⟨(q.cost b).trans (Nat.add_le_add_right p.1 _),?_,u⟩,by simp [l],?_⟩
    · intro z i e
      obtain ⟨w,j,c⟩ := m z i
      exact p.2.1 w j (q.back b c e)
    intro z i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨_,.head _,q⟩
    obtain ⟨w,j,c⟩ := m z i
    exact ⟨_,.tail _ j,c⟩

theorem replacement (b : Base n A C) :
    Rest n (row (n+1) (spike n) (up A)) ∧ Warm n A (row (n+1) (spike n) (up A)) ∧
      cost (row (n+1) (spike n) (up A)) = 3*(n+4)+3 := by
  have hn := b.hn
  have sa := b.sa
  have sz := spikeSize n
  have u : Big (n+1) (up A) := ⟨JointWarm.Middle.raise (by omega) b.a.1,by rw [upSize]; omega⟩
  refine ⟨(Inside.rest hn _ _ (spikeBig hn) u).mpr (.inr ?_),⟨_,_,
    ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,.inl (ProfileTrees.law.refl _),
    .inr (upIn _),b.miss,?_⟩,?_⟩
  · intro e
    obtain ⟨i,h⟩ := Inside.down (by omega : 1 < n+2) e
    exact b.miss h
  · intro e
    have := ProfileTrees.mono e
    rw [upSize] at this; omega
  rw [row,cost3,bSize,upSize,spikeSize]; omega

theorem cannot (b : Base n A C) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs))
    (openAt : Both x (row (n+1) A C))
    {us : List Trio} (legal : Play (3*(n+4)+4) us) (enough : 4*(n+4) ≤ us.length)
    (all : ∀ u ∈ us, Rest n u ∧ Warm n A u ∧ ¬ Match (row (n+1) (spike n) (up A)) u) :
    False := by
  obtain ⟨ys,q,len,step⟩ := replay b opt.1.2.2 (fun v m => opt.2.1 v (.tail _ m))
    (fun v m e => opt.1.2.1 _ m (TrioNext.law.trans openAt.1 e))
  obtain ⟨ok,w,price⟩ := replacement b
  let z := row (n+1) (spike n) (up A)
  have play : Play (3*(n+4)+3) (z::us) := ⟨price.le,fun u i => (all u i).2.2,legal⟩
  have good (v) (m : v ∈ z::us) : Rest n v ∧ Warm n A v := by
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨ok,w⟩
    exact ⟨(all _ m).1,(all _ m).2.1⟩
  have fits : 3*(n+4)+3+1+4*(n+4) ≤ 3*(n+4)+3+(z::us).length := by
    rw [List.length_cons]; omega
  have total := DecimalExchange.join play (TreeResearch.relax q fits) (by
    intro y i v j
    obtain ⟨_,_,c⟩ := step _ j
    exact c.excludes b (good y i).2)
  have more := opt.2.2 _ total (List.forall_mem_append.mpr ⟨fun v m => (good v m).1,by
    intro u i
    obtain ⟨_,_,c⟩ := step _ i
    exact c.valid b⟩)
  simp only [List.length_append,List.length_cons,len] at more
  omega

#print axioms replay
#print axioms replacement
#print axioms cannot
end TreeThree.AfterSpike
end
