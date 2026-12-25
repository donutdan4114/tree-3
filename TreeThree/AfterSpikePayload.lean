import TreeThree.InsideMarkers

/-! Two small branching trees precede the two- and one-fork combs.
Discarding the final comb leaves every retained term above both
three-vertex shapes. -/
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
open CombLevels (Word tree forks letters)

private theorem longRun : 2^60 + 8 ≤ Layers.run 1 2 7 := by
  have first (m : Nat) : CombReplay.tower (m+2) ≤ Layers.step 2 (m+6) := by
    rw [Layers.step, if_neg (by omega), if_neg (by omega),
        show m+6-(2*2+2)=m by omega]
    change _ ≤ Bound.ack 4 m + 5
    rw [←Bound.ack_four]
    exact Nat.add_le_add_left (by decide : 3 ≤ 5) _
  rw [Layers.run,Layers.run,Layers.run]
  have bound : 64 ≤ Layers.step 2 7 := (by decide : 64 ≤ CombReplay.tower (1+2)).trans (first 1)
  have second {t : Nat} (wide : 64 ≤ t) : 2^60+8 ≤ Layers.step 1 t := by
    rw [Layers.step,if_neg (by omega),if_neg (by omega)]
    change _ ≤ Bound.ack 3 (t-4) + 3
    rw [Bound.ack_three]
    exact (by decide : 2^60 + 8 ≤ 2^61).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact second bound

private theorem forkAt (i : Nat) (xs : List Bool) :
    E (bush 2) (NativeBranches.real
      (NativeComb.tree (List.replicate i false ++ true::xs))) := by
  induction i with
  | zero =>
    apply (NativeBranches.exact ..).mp
    apply (NativeBranches.constructorLaw ..).mpr
    refine .inl ⟨rfl,id,fun _ _ e => e,?_⟩
    intro j
    apply (NativeBranches.exact ..).mpr
    exact ProfileTrees.law.trans (RayShape.back tip) (tipIn _)
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,NativeComb.tree]
    apply (NativeBranches.exact ..).mp
    exact CompilerMarkers.enterChild _ (NativeComb.arms false _) (NativeComb.zero false)
      ((NativeBranches.exact ..).mpr ih)

private theorem branched {w : Word} (f : 1 ≤ forks w) : E (bush 2) (tree w) := by
  obtain ⟨i,l⟩ := w
  cases l with
  | nil => contradiction
  | cons a l =>
    simp only [tree,letters,ChartCore.spine,List.flatMap_cons,List.append_assoc,List.cons_append]
    exact forkAt i _

private theorem tall {w : Word} (no : ¬ E (tree w) (bush 2)) :
    E (chain 2) (tree w) := by
  by_contra bad
  have h := RayShape.starOf bad
  have pos := (tree w).nonempty
  have back := TrioNext.reverse h (by rw [bushSize]; omega)
  have small : (tree w).n-1 < 3 :=
    Nat.lt_of_not_ge (fun u => StarWarm.combLow w (ProfileTrees.law.trans (StarWarm.more u) back))
  exact no (ProfileTrees.law.trans h (StarWarm.more (by omega)))

private theorem combs : ∃ xs : List Word, TreeLegal 7 (xs.map tree) ∧
    2^60 ≤ xs.length ∧ ∀ w ∈ xs, E (chain 2) (tree w) ∧ E (bush 2) (tree w) := by
  obtain ⟨xs,play,low,len⟩ := Layers.blocks 1 2 7
  have long := longRun.trans_eq len.symm
  clear len
  have ne : xs ≠ [] := by
    rintro rfl
    rw [List.length_nil] at long
    omega
  have eq := List.dropLast_append_getLast ne
  rw [←eq,List.map_append] at play
  obtain ⟨legal,_,sep⟩ := splitLegal play
  refine ⟨_,legal,?_,?_⟩
  · rw [List.length_dropLast]; omega
  intro w h
  have mem : w ∈ xs := by
    rw [←eq]
    exact List.mem_append_left _ h
  refine ⟨tall ?_,branched (low w mem)⟩
  intro e
  exact sep _ (List.mem_map_of_mem h) (tree (xs.getLast ne)) (.head _)
    (ProfileTrees.law.trans e (branched (low _ (List.getLast_mem ne))))

def three := graft 2 (chain 1)
def two := fork (chain 1) (chain 1)

private theorem threeAbove : E (chain 2) three ∧ E (bush 2) three := by
  refine ⟨?_,RayShape.anyBush _ (by decide)⟩
  exact align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
    (fun _ => ProfileTrees.law.refl _)

private theorem twoAbove : E (chain 2) two ∧ E (bush 2) two := by
  refine ⟨?_,RayShape.anyBush _ (by decide)⟩
  exact align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
    (fun _ => ProfileTrees.law.refl _)

theorem payload : ∃ xs : List (Tree 1), TreeLegal 5 xs ∧ 2^60 ≤ xs.length ∧
    ∀ T ∈ xs, E (chain 2) T ∧ E (bush 2) T ∧ 4 ≤ T.n ∧ ¬ E (bush 7) T := by
  obtain ⟨ws,play,long,both⟩ := combs
  have a : three.n = 5 := by rw [three,StarWarm.price,chainSize]
  have b : two.n = 5 := by rw [two,forkSize,chainSize]
  refine ⟨three::two::ws.map tree,⟨a.le,?_,by omega,?_,play⟩,?_,?_⟩
  · intro T m e
    rcases List.mem_cons.mp m with rfl|m
    · have bad : 3 ≤ 2 := RayShape.arity e (b.trans a.symm).le
      omega
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    exact StarWarm.combLow w (ProfileTrees.law.trans (StarWarm.high _ _) e)
  · intro T m e
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    exact OuterReserveObstruction.avoidsFork (letters w)
      ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans Inside.doubleEdge e))
  · rw [List.length_cons,List.length_cons,List.length_map]; omega
  intro T m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨threeAbove.1,threeAbove.2,by omega,smallNo (by omega)⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨twoAbove.1,twoAbove.2,by omega,smallNo (by omega)⟩
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,v⟩ := both w i
  refine ⟨u,v,?_,fun e => StarWarm.combLow _ (ProfileTrees.law.trans (StarWarm.more (by decide)) e)⟩
  have h := ProfileTrees.mono u
  rw [chainSize] at h
  apply Nat.le_of_not_lt
  intro q
  have sz : (chain 2).n = (tree w).n := by rw [chainSize]; omega
  exact RayShape.banFork _ (ProfileTrees.law.trans v (TrioNext.reverse u sz))

#print axioms payload
end TreeThree.AfterSpike
end
