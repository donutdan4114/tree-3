import TreeThree.AfterSpikePayload
import TreeThree.StrictSeedsTen

/-! A legal row of spike-avoiding arms strictly extending a prescribed
small arm. The two grafted seeds share the same row after one unary
term. The unary seed uses a fork and then the unary lift of that row. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn tipSize chain chainSize bush bushSize up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (A B J graft arms leaves noSmall smallNo)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open PairStart (Big row aa ff dd)
open StrictSeeds (spike form)
variable {n : Nat} {T V W X Y : Tree 1}
variable {i : Fin 4}

def Above (n : Nat) (S T : Tree 1) :=
  Big (n+1) T ∧ ¬ E (spike n) T ∧ E S T ∧ S.n < T.n

theorem raised (hn : 5 ≤ n) (nz : i ≠ 0) :
    Above n (form n i) (up (form n i)) := by
  have h := StrictSeeds.valid hn i
  refine ⟨⟨JointWarm.Middle.raise (by omega) h.1,by rw [upSize]; have := h.2; omega⟩,
    ?_,upIn _,by rw [upSize]; omega⟩
  intro e
  have hit : E (form n 0) (form n i) :=
    SecondLift.branchDive (by omega : 2 ≤ n+2) e
  exact nz (StrictSeeds.distinct hn hit).symm

private def Rich (n : Nat) (T : Tree 1) :=
  Big (n+1) T ∧ ¬ E (spike n) T ∧ E (aa (n+1)) T ∧ E (ff (n+1)) T ∧
    ¬ E (dd (n+1)) T ∧ n+6 ≤ T.n

private theorem richRow (hn : 5 ≤ n) :
    ∃ xs : List (Tree 1), TreeLegal (n+7) xs ∧ 2^60 ≤ xs.length ∧
      ∀ T ∈ xs, Rich n T := by
  obtain ⟨xs,play,long,all⟩ := payload
  refine ⟨_,StarWarm.graftPlay (i:=n+1) play (by omega),by rwa [List.length_map],?_⟩
  intro T m
  obtain ⟨V,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,f,size,miss⟩ := all V q
  have low : ¬ E (A (n+1)) V :=
    fun e => miss (ProfileTrees.law.trans (StarWarm.more (by omega)) e)
  exact ⟨PairStart.graftBig (by omega) (by omega) miss,
    OneSpare.noTwo (by simp) low,MixedWarm.extend a,MixedWarm.extend f,
    OneSpare.noUnaryGraft low,by rw [StarWarm.price]; omega⟩

private theorem graftRow (hn : 5 ≤ n) (g : i = 2 ∨ i = 3) :
    ∃ xs : List (Tree 1), TreeLegal (n+6) xs ∧ 2^60 ≤ xs.length ∧
      ∀ T ∈ xs, Above n (form n i) T := by
  obtain ⟨xs,p,l,h⟩ := richRow hn
  have valid := StrictSeeds.valid hn i
  have size := StrictSeeds.size n i
  refine ⟨up (form n i)::xs,⟨by rw [upSize,size]; omega,?_,p⟩,
    by rw [List.length_cons]; omega,?_⟩
  · intro T m e
    exact (h T m).2.2.2.2.1 (ProfileTrees.law.trans (RayShape.extend valid.1.1) e)
  intro T m
  rcases List.mem_cons.mp m with rfl|m
  · exact raised hn (by rcases g with rfl|rfl <;> decide)
  obtain ⟨ok,no,a,f,_,lt⟩ := h T m
  refine ⟨ok,no,?_,by omega⟩
  rcases g with rfl|rfl
  · exact a
  exact f

private def side (n : Nat) := fork (J (n+1)) tip

private theorem sideHit (n) : E (dd (n+1)) (side n) :=
  align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
    (fun _ => ProfileTrees.law.refl _)

private theorem sideSize (n) : (side n).n = n+6 := by
  rw [side,forkSize,tipSize,jSize]
  omega

private theorem sideAbove (hn : 5 ≤ n) : Above n (dd (n+1)) (side n) := by
  have h : Inside.Clear n (side n) := by
    apply Inside.Clear.node (by omega : 2 < n+2)
    intro i
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
    · exact Inside.Clear.least hn
    change Inside.Clear n tip
    exact Inside.Clear.small (noSmall (by rw [tipSize,jSize]; omega : tip.n < (J (n+1)).n))
      (noSmall (by rw [tipSize,bSize]; omega))
  have hit := sideHit n
  have m := (PairStart.first (k:=n+1) (by omega)).2.2
  exact ⟨⟨⟨ProfileTrees.law.trans m.1.1 hit,h.1⟩,by rw [sideSize]; omega⟩,
    fun e => h.2.1 (.inl e),hit,by rw [sideSize,(PairStart.small _).2.2]; omega⟩

private theorem unaryRow (hn : 5 ≤ n) :
    ∃ xs : List (Tree 1), TreeLegal (n+6) xs ∧ 2^60 ≤ xs.length ∧
      ∀ T ∈ xs, Above n (dd (n+1)) T := by
  obtain ⟨xs,p,l,h⟩ := richRow hn
  have tail : TreeLegal (n+8) (xs.map up) :=
    StarWarm.mapped (f:=up) (i:=1) (fun e => GuardPair.down e)
      (fun _ => by rw [upSize]; omega) p (by omega)
  have size := (PairStart.small (n+1)).2.2
  refine ⟨side n :: up (dd (n+1)) :: xs.map up,⟨(sideSize n).le,?_,
    by rw [upSize]; omega,?_,tail⟩,by rw [List.length_cons,List.length_cons,List.length_map]; omega,?_⟩
  · intro T m e
    rcases List.mem_cons.mp m with rfl|m
    · exact noSmall (by rw [size,sideSize]; omega : (dd (n+1)).n < (side n).n) (GuardPair.dive e)
    obtain ⟨V,i,rfl⟩ := List.mem_map.mp m
    exact (h V i).2.2.2.2.1 (ProfileTrees.law.trans (sideHit n) (GuardPair.dive e))
  · intro T m e
    obtain ⟨V,i,rfl⟩ := List.mem_map.mp m
    exact (h V i).2.2.2.2.1 (GuardPair.down e)
  intro T m
  rcases List.mem_cons.mp m with rfl|m
  · exact sideAbove hn
  rcases List.mem_cons.mp m with rfl|m
  · have a := raised (i:=1) hn (by decide)
    rw [show form n 1 = dd (n+1) from rfl] at a
    exact a
  obtain ⟨V,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨ok,no,_,_,_,sz⟩ := h V i
  exact ⟨⟨JointWarm.Middle.raise (by omega) ok.1,by rw [upSize]; omega⟩,
    fun e => no (SecondLift.branchDive (by omega : 2 ≤ n+2) e),
    RayShape.extend ok.1.1,by rw [upSize]; omega⟩

theorem armsPlay (hn : 5 ≤ n) (nz : i ≠ 0) :
    ∃ xs : List (Tree 1), TreeLegal (n+6) xs ∧ 2^60 ≤ xs.length ∧
      ∀ T ∈ xs, Above n (form n i) T := by
  have alt : i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3) i nz
  rcases alt with rfl|h
  · rw [show form n 1 = dd (n+1) from rfl]
    exact unaryRow hn
  exact graftRow hn h

#print axioms raised
#print axioms armsPlay
end TreeThree.AfterSpike
end
