import TreeThree.InsideBack

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open MixPair (pack packSize)
open StrictSeeds (pair)
variable {i j : Fin 4} {p q : Nat}
variable {c : Codes n} {b a : Box} {s t : Nat} {xs : List Trio}

def copies (n : Nat) (b : Box) : Nat → List Trio
  | 0 => []
  | j+1 => out n b j :: copies n b j

theorem copiesLen (n b j) : (copies n b j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [copies,List.length_cons,ih]

theorem copiesMem (h : y ∈ copies n b q) : ∃ p < q, y = out n b p := by
  induction q with
  | zero => contradiction
  | succ q ih =>
    rw [copies,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨_,Nat.lt_succ_self _,rfl⟩
    obtain ⟨p,u,e⟩ := ih h
    exact ⟨p,by omega,e⟩

theorem copiesPlay (h : Image c x b) (cap : cost x ≤ s)
    (fit : 4*s + 10*(n+4) + 3 ≤ t) (l : q ≤ 4) : Play t (copies n b q) := by
  induction q generalizing t with
  | zero => trivial
  | succ q ih =>
    rw [copies]
    refine ⟨(h.bound (p:=q)).trans (by omega),?_,ih (by omega) (by omega)⟩
    intro y m e
    obtain ⟨p,u,rfl⟩ := copiesMem m
    have z := TrioNext.mono e
    rw [out,out,row,row,cost3,cost3,labelSize,labelSize] at z
    omega

theorem replay (hn : 5 ≤ n) (c : Codes n) (nz : j ≠ 0)
    (play : Play s xs) (all : ∀ x ∈ xs, Large (n+1) x)
    (miss : ∀ x ∈ xs, ¬ Match (pair n i j) x)
    (fit : 4*s + 10*(n+4) + 3 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = 4*xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ b, Image c x b ∧ ∃ p, y = out n b p := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,h⟩ := choose c nz (all x (.head _)) (miss x (.head _))
    obtain ⟨ys,q,l,r⟩ := ih (t:=t+(copies n b 4).length) play.2.2
      (fun y m => all y (.tail _ m)) (fun y m => miss y (.tail _ m)) (by rw [copiesLen]; omega)
    have u := copiesPlay h play.1 fit (le_refl 4)
    refine ⟨_,DecimalExchange.join u q ?_,?_,?_⟩
    · intro a m z w e
      obtain ⟨p,_,rfl⟩ := copiesMem m
      obtain ⟨y,v,a,g,k,rfl⟩ := r z w
      exact play.2.1 _ v (h.back hn g e)
    · rw [List.length_append,copiesLen,l,List.length_cons]; omega
    intro z m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨p,_,rfl⟩ := copiesMem a
      exact ⟨x,.head _,b,h,p,rfl⟩
    obtain ⟨y,v,g⟩ := r z a
    exact ⟨y,.tail _ v,g⟩

#print axioms copiesLen
#print axioms copiesMem
#print axioms copiesPlay
#print axioms replay
end TreeThree.Inside
end
