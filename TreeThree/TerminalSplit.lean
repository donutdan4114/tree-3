import TreeThree.TerminalCut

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
variable {G : Tree 1}

/-- Every optimum separates into a prefix with no literal T and a
variable one-tree game. Each part is optimal at its inherited allowance. -/
theorem terminalSplit (eq : n+1 = leaves-1) (a : Big (n+1) A) (af : Free n A)
    (an : A.n = n+8) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+9) (TopTail n A T) xs) :
    ∃ pre tail, xs=pre++tail ∧
      Opt (3*(n+4)+9) (fun x => TopTail n A T x ∧ ¬ Reach n T x) pre ∧
      Opt (3*(n+4)+9+pre.length) (fun x => TopTail n A T x ∧ Reach n T x) tail := by
  classical
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨pre,tail,rfl,hi,start⟩ := splitAt (Reach n T) xs
  obtain ⟨p,d,_⟩ := splitLegal o.1
  obtain ⟨u,v⟩ := List.forall_mem_append.mp o.2.1
  have lo : ∀ x ∈ tail, Reach n T x := by
    rcases start with rfl|⟨y,rest,rfl,h⟩
    · simp
    exact List.forall_mem_cons.mpr ⟨h,(terminalCut eq a af an t tf miss tn o hi h).2⟩
  refine ⟨pre,tail,rfl,⟨p,fun x i => ⟨u x i,hi x i⟩,?_⟩,⟨d,fun y i => ⟨v y i,lo y i⟩,?_⟩⟩
  · intro ys q h
    by_contra! more
    have play := DecimalExchange.join (ys:=tail) q (relax d (by omega))
      (fun x m y i e => (h x m).2 (reachBack hn t (h x m).1 e (lo y i)))
    have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨fun x m => (h x m).1,v⟩)
    rw [List.length_append,List.length_append] at cap
    omega
  intro ys q h
  have play := DecimalExchange.join p q (fun x m y i e =>
    hi x m (reachBack hn t (u x m) e (h y i).2))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨u,fun x i => (h x i).1⟩)
  rw [List.length_append,List.length_append] at cap
  omega


#print axioms terminalSplit
end TreeThree.AfterSpike
end
