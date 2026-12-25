import TreeThree.AfterSpikeBack

/-! Four copies pay the linear factor in the next batch. -/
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

open ArmReplay (stemSize)
variable {c : Encoder n C} {b : Frame}

def batch (n : Nat) (b : Frame) : Nat → List Trio
  | 0 => []
  | j+1 => frameRow n b j :: batch n b j

theorem batchLen (n b j) : (batch n b j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [batch,List.length_cons,ih]

theorem batchMem (h : y ∈ batch n b q) : ∃ p < q, y = frameRow n b p := by
  induction q with
  | zero => contradiction
  | succ q ih =>
    rw [batch,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨_,Nat.lt_succ_self _,rfl⟩
    obtain ⟨p,u,e⟩ := ih h
    exact ⟨p,by omega,e⟩

theorem batchPlay (h : Render c x b) (cap : cost x ≤ s)
    (fit : 4*s + 2*(n+4)^2 + 5 + 3 ≤ t) (l : q ≤ 4) : Play t (batch n b q) := by
  induction q generalizing t with
  | zero => trivial
  | succ q ih =>
    rw [batch]
    refine ⟨(h.fee (p:=q)).trans (by omega),?_,ih (by omega) (by omega)⟩
    intro y m e
    obtain ⟨p,u,rfl⟩ := batchMem m
    have z := TrioNext.mono e
    rw [frameRow,frameRow,row,row,cost3,cost3,stemSize,stemSize] at z
    omega

theorem fourfold (hn : 5 ≤ n) (c : Encoder n C)
    (play : Play s xs) (all : ∀ x ∈ xs, Rest n x)
    (miss : ∀ x ∈ xs, ¬ Match (row (n+1) (spike n) C) x)
    (fit : 4*s + 2*(n+4)^2 + 5 + 3 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = 4*xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ b, Render c x b ∧ ∃ p, y = frameRow n b p := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,h⟩ := render c (all x (.head _)) (miss x (.head _))
    obtain ⟨ys,q,l,r⟩ := ih (t:=t+(batch n b 4).length) play.2.2
      (fun y m => all y (.tail _ m)) (fun y m => miss y (.tail _ m)) (by rw [batchLen]; omega)
    have u := batchPlay h play.1 fit (le_refl 4)
    refine ⟨_,DecimalExchange.join u q ?_,?_,?_⟩
    · intro a m z w e
      obtain ⟨p,_,rfl⟩ := batchMem m
      obtain ⟨y,v,a,g,k,rfl⟩ := r z w
      exact play.2.1 _ v (h.back hn g e)
    · rw [List.length_append,batchLen,l,List.length_cons]; omega
    intro z m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨p,_,rfl⟩ := batchMem a
      exact ⟨x,.head _,b,h,p,rfl⟩
    obtain ⟨y,v,g⟩ := r z a
    exact ⟨y,.tail _ v,g⟩


#print axioms batchLen
#print axioms batchMem
#print axioms batchPlay
#print axioms fourfold
end TreeThree.AfterSpike
end
