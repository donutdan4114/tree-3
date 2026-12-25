import TreeThree.DelayShift

/-! Translate one term at a time up to the first proper predecessor. -/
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

/-- The first encounter with an arm strictly below A ends the translation. -/
def StopRule (n : Nat) (A : Tree 1) (xs : List Trio) :=
  ∀ pre x tail, xs = pre ++ x::tail → Proper n A x → ∀ y ∈ x::tail, Stopped n A y

theorem Gate.translate (b : Gate n s A C) (p : Play t xs) (m : ∀ x ∈ xs, Remaining n x)
    (miss : ∀ x ∈ xs, ¬ Match (row (n+1) A C) x) (stop : StopRule n A xs) :
    ∃ ys, Play (t+(s+3)) ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, Shift n A C x y := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    by_cases r : Proper n A x
    · exact ⟨_,TreeResearch.relax p (Nat.le_add_right _ _),rfl,fun y i =>
        ⟨y,i,.keep (m y i) (stop [] x xs rfl r y i)⟩⟩
    obtain ⟨y,h,a⟩ := b.shift (m _ (.head _)) (miss _ (.head _)) r
    obtain ⟨ys,q,l,k⟩ := ih p.2.2 (fun z i => m z (.tail _ i)) (fun z i => miss z (.tail _ i))
      (fun pre z tail e => stop (x::pre) z tail (by rw [e]; rfl))
    rw [show t+1+(s+3) = t+(s+3)+1 by omega] at q
    refine ⟨y::ys,⟨(h.info b).2.2.trans (Nat.add_le_add_right p.1 _),?_,q⟩,by simp [l],?_⟩
    · intro z i e
      obtain ⟨w,j,f⟩ := k _ i
      exact p.2.1 w j (h.back b a f e)
    intro z i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨_,.head _,h⟩
    obtain ⟨w,j,f⟩ := k _ i
    exact ⟨_,.tail _ j,f⟩

def Ready (n : Nat) (A C : Tree 1) (x : Trio) :=
  Remaining n x ∧ ¬ High n A x ∧ ∀ u, Filler n A C u → ¬ Match u x

theorem Gate.play (b : Gate n s A C) (p : Play s (x::xs)) (m : ∀ u ∈ xs, Remaining n u)
    (g : Both x (row (n+1) A C)) (stop : StopRule n A xs) :
    ∃ ys, Play (2*s+4) ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, Ready n A C y ∧ ∃ u ∈ xs, Shift n A C u y := by
  obtain ⟨ys,q,l,k⟩ := b.translate p.2.2 m
    (fun u i e => p.2.1 _ i (TrioNext.law.trans g.1 e)) stop
  rw [show s+1+(s+3) = 2*s+4 by omega] at q
  refine ⟨ys,q,l,fun y i => ?_⟩
  refine ⟨?_,k _ i⟩
  obtain ⟨_,_,f⟩ := k _ i
  exact ⟨(f.info b).1,(f.info b).2.1,fun _ h => f.reject b h⟩

#print axioms Gate.translate
#print axioms Gate.play
end TreeThree.AfterSpike
end
