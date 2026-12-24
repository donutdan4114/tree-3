import TreeThree.MiddlePacket
import TreeThree.MiddleBase
import TreeThree.StarTypesReplay

/-! A full group of k+1 images earns exactly the allowance increment
needed to replay the next source term. All images keep the literal upper arm. -/
noncomputable section
namespace TreeThree.MiddleCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B)
open QuadPhase (Trio Match Play cost)
open MarkedCut (Product mid)
open MiddlePacket (Image R)
open StarTypes (copies pad)

variable {k s r t n : Nat} {C D : Tree 1} {p x : Trio} {xs : List Trio}

theorem pairsOfLiteral (hk : 6 ≤ k) (h : Product k p) (a : p 0 = B k) :
    Pairs k p := by
  refine ⟨h,?_⟩
  obtain ⟨W,T,V,g,w,u,v⟩ := h
  intro high
  have big := (raised g w u v).mp high
  obtain ⟨f,inj,e⟩ := g.2
  obtain ⟨l,z⟩ := Finite.surjective_of_injective inj 0
  have enter := e l
  rw [z,a] at enter
  rcases (by decide : ∀ l : Fin 3, l=0 ∨ l=1 ∨ l=2) l with rfl|rfl|rfl
  · exact StarWarm.noSmall big enter
  · exact (bTop hk).2 (ProfileTrees.law.trans u.1 enter)
  exact (bTop hk).2 (ProfileTrees.law.trans v.1 enter)

private theorem groupPlay (h : ∀ j, Image k C D x j (pad p j))
    (size : cost ![B k,C,D] ≤ s) (fit : (k+1)*cost x+4*s ≤ r) (le : n ≤ k+1) :
    Play r (copies p n) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    rw [copies]
    refine ⟨((h n).price size (by omega)).trans fit,?_,ih (by omega) (by omega)⟩
    intro y m
    obtain ⟨j,l,rfl⟩ := StarTypes.member m
    exact (h n).step (h j) l

theorem replayImages (hk : 6 ≤ k) (c : mid k C) (d : mid k D)
    (size : cost ![B k,C,D] ≤ s) (play : Play t xs)
    (all : ∀ x ∈ xs, Product k x) (avoid : ∀ x ∈ xs, ¬ Match ![B k,C,D] x)
    (fit : (k+1)*t+4*s ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = (k+1)*xs.length ∧
      ∀ p ∈ ys, ∃ x ∈ xs, ∃ i, Image k C D x i p := by
  induction xs generalizing t r with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,h⟩ := Image.choose hk c d (all x List.mem_cons_self) (avoid x List.mem_cons_self)
    have cap := (Nat.add_le_add_right (Nat.mul_le_mul_left (k+1) play.1) (4*s)).trans fit
    have first := groupPlay h size cap le_rfl
    obtain ⟨ys,later,len,seen⟩ := ih (r:=r+(copies p (k+1)).length) play.2.2
      (fun y m => all y (List.mem_cons_of_mem _ m))
      (fun y m => avoid y (List.mem_cons_of_mem _ m))
      (by rw [StarTypes.length,Nat.mul_succ]; omega)
    refine ⟨_,DecimalExchange.join first later ?_,?_,?_⟩
    · intro u m v n e
      obtain ⟨j,_,rfl⟩ := StarTypes.member m
      obtain ⟨y,l,i,g⟩ := seen v n
      exact play.2.1 y l ((h j).reflect g e)
    · rw [List.length_append,StarTypes.length,len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    intro u m
    rcases List.mem_append.mp m with l|l
    · obtain ⟨j,_,rfl⟩ := StarTypes.member l
      exact ⟨x,List.mem_cons_self,j,h j⟩
    obtain ⟨y,n,g⟩ := seen _ l
    exact ⟨y,List.mem_cons_of_mem _ n,g⟩

theorem replay (hk : 6 ≤ k) (c : mid k C) (d : mid k D)
    (size : cost ![B k,C,D] ≤ s) (play : Play (s+1) xs)
    (all : ∀ x ∈ xs, Product k x) (avoid : ∀ x ∈ xs, ¬ Match ![B k,C,D] x)
    (fit : (k+1)*(s+1)+4*s ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = (k+1)*xs.length ∧
      ∀ p ∈ ys, Pairs k p ∧ ∀ P Q, E (R k C) P → E (R k C) Q →
        (R k C).n < P.n → (R k C).n < Q.n → ¬ Match ![B k,P,Q] p := by
  obtain ⟨ys,ok,len,seen⟩ := replayImages hk c d size play all avoid fit
  refine ⟨ys,ok,len,?_⟩
  intro p m
  obtain ⟨x,_,i,h⟩ := seen p m
  exact ⟨pairsOfLiteral hk h.product h.literal,fun _ _ => h.separate⟩

#print axioms pairsOfLiteral
#print axioms replayImages
#print axioms replay

end TreeThree.MiddleCut
end
