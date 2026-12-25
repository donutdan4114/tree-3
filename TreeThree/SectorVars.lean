import TreeThree.DelayMain

/-! A supply above the ternary marker, with a full-degree root at every
step.  The active child starts at size five. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node project chain chainSize bush bushSize tip tipSize up upIn upSize)
open StarWarm (graft leaves noSmall smallNo)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
open PairStart (Big)
open OneSpare (twoSize twoBack sons)
variable {n : Nat} {T W X Y : Tree 1}

private theorem sectorFirst (m : Nat) : CombReplay.tower (m+2) ≤ Layers.step 2 (m+6) := by
  rw [Layers.step,if_neg (by omega),if_neg (by omega),show m+6-(2*2+2)=m by omega]
  change _ ≤ Bound.ack 4 m + 5
  rw [← Bound.ack_four]
  exact Nat.add_le_add_left (by decide : 3 ≤ 5) _

private theorem sectorCap : 2^60 ≤ CombReplay.tower 4 := by
  rw [show 4=3+1 by rfl,CombReplay.tower]
  exact Nat.pow_le_pow_right (by decide) (by decide : 60 ≤ CombReplay.tower 3)

private theorem sectorSecond {p t : Nat} (wide : p+5 ≤ t) : 2^p+8 ≤ Layers.step 1 t := by
  rw [Layers.step,if_neg (by omega),if_neg (by omega)]
  change _ ≤ Bound.ack 3 (t-4) + 3
  rw [Bound.ack_three]
  have huge (p : Nat) : 2^p+8 ≤ 2^(p+4) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (n:=p) (by decide : 0 < 2)
    omega
  exact (huge p).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sectorRHS (t : Nat) :
    Layers.run 1 2 t = Layers.step 1 (Layers.step 2 t) := by
  rw [Layers.run,Layers.run,Layers.run]

private theorem sectorActual : CombReplay.tower 4 ≤ Layers.step 2 8 := by
  simpa only [show 2+2=4 by decide,show 2+6=8 by decide] using sectorFirst 2

private theorem sectorEndpoint : reserve + 8 ≤ Layers.run 1 2 8 := by
  rw [sectorRHS,reserve]
  have enough : 1000*Trio.initial+5 ≤ 2^60 := by decide
  exact sectorSecond (enough.trans (sectorCap.trans sectorActual))

private theorem sectorCombs : ∃ xs : List (Tree 1), TreeLegal 8 xs ∧
    reserve ≤ xs.length ∧ ∀ X ∈ xs, 2 ≤ X.n ∧ ¬ E (bush 3) X := by
  obtain ⟨ws,ok,low,len⟩ := Layers.blocks 1 2 8
  have h := sectorEndpoint.trans_eq len.symm
  refine ⟨_,ok,by rw [List.length_map]; omega,?_⟩
  intro X m
  obtain ⟨w,a,rfl⟩ := List.mem_map.mp m
  refine ⟨?_,StarWarm.combLow w⟩
  rw [CombLevels.cost,CombLevels.weight]
  have := low _ a
  omega

/-- Each of the last three starters has two nonleaf children, so it
cannot enter a ternary root with a single active binary payload. -/
private def sectorStart :=
  [up (bush 3),bush 5,bush 4,OneSpare.two 1 (chain 2),
    OneSpare.two 1 (bush 2),OneSpare.two 1 (chain 1)]

private theorem sectorChild (h : T.n ≤ 3) (i : Fin 3) : (sons 1 T i).n ≤ 3 := by
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · exact h
  · change (chain 1).n ≤ 3
    simp
  · change tip.n ≤ 3
    simp

private theorem sectorTwo (h : T.n ≤ 3) :
    ¬ E (up (bush 3)) (OneSpare.two 1 T) ∧ ¬ E (bush 4) (OneSpare.two 1 T) := by
  have no (j : Fin 3) : ¬ E (bush 3) (sons 1 T j) :=
    smallNo (by have := sectorChild h j; omega)
  constructor
  · intro e
    rcases project e with ⟨_,_,f⟩|⟨i,a⟩
    · exact no _ (f 0)
    exact no i (ProfileTrees.law.trans (upIn _) a)
  intro e
  obtain ⟨i,a⟩ := Inside.down (by decide : 3 < 4) e
  exact no i (ProfileTrees.law.trans (StarWarm.more (by decide)) a)

private theorem sectorStar (k : Nat) : ¬ E (up (bush 3)) (bush k) := by
  intro e
  have no : ¬ E (bush 3) tip := smallNo (by simp)
  rcases project e with ⟨_,_,f⟩|⟨_,a⟩
  · exact no (f 0)
  exact no (ProfileTrees.law.trans (upIn _) a)

private theorem sectorStartPlay : TreeLegal 5 sectorStart := by
  unfold sectorStart
  refine ⟨by simp,?_,by simp,?_,by simp,?_,by simp [twoSize],?_,
    by simp [twoSize],?_,by simp [twoSize],by simp,trivial⟩
  · intro X h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact sectorStar _
    · exact sectorStar _
    all_goals exact (sectorTwo (by simp)).1
  · intro X h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact noSmall (by simp)
    all_goals exact fun e => (sectorTwo (by simp)).2 (ProfileTrees.law.trans
      (StarWarm.more (by decide)) e)
  · intro X h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact (sectorTwo (by simp)).2
  · intro X h e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact RayShape.banPath _ (twoBack (by simp) e)
    exact noSmall (by simp : (chain 1).n < (chain 2).n) (twoBack (by simp) e)
  intro X h e
  obtain rfl := List.mem_singleton.mp h
  exact RayShape.banFork _ (twoBack (by simp) e)

private theorem sectorStartAbove (m : T ∈ sectorStart) :
    E (bush 3) T ∧ 5 ≤ T.n ∧ ¬ E (bush 7) T := by
  simp only [sectorStart,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨upIn _,by simp,smallNo (by simp)⟩
  · exact ⟨StarWarm.more (by decide),by simp,smallNo (by simp)⟩
  · exact ⟨StarWarm.more (by decide),by simp,smallNo (by simp)⟩
  all_goals exact ⟨RayShape.anyBush _ (by decide),by simp [twoSize],smallNo (by simp [twoSize])⟩

private theorem sectorStartMiss (m : T ∈ sectorStart) (a : ¬ E (bush 3) X) :
    ¬ E T (graft 2 X) := by
  simp only [sectorStart,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact StarWarm.noStem a
  · exact StarWarm.avoid (by decide) (fun e => a
      (ProfileTrees.law.trans (StarWarm.more (by decide)) e))
  · exact StarWarm.avoid (by decide) (fun e => a
      (ProfileTrees.law.trans (StarWarm.more (by decide)) e))
  all_goals exact OneSpare.noTwo (by simp) a

private theorem sectorActive : ∃ xs : List (Tree 1), TreeLegal 5 xs ∧
    reserve ≤ xs.length ∧ ∀ T ∈ xs, E (bush 3) T ∧ 5 ≤ T.n ∧ ¬ E (bush 7) T := by
  obtain ⟨vs,p,len,low⟩ := sectorCombs
  refine ⟨sectorStart ++ vs.map (graft 2),?_,?_,?_⟩
  · apply DecimalExchange.join sectorStartPlay
    · exact StarWarm.graftPlay p (by decide)
    intro T h Y m
    obtain ⟨W,a,rfl⟩ := List.mem_map.mp m
    exact sectorStartMiss h (low W a).2
  · rw [List.length_append,List.length_map]
    exact len.trans (Nat.le_add_left _ _)
  intro T m
  rcases List.mem_append.mp m with a|a
  · exact sectorStartAbove a
  obtain ⟨W,h,rfl⟩ := List.mem_map.mp a
  obtain ⟨sz,l⟩ := low W h
  exact ⟨StarWarm.high _ _,by rw [StarWarm.price]; omega,
    StarWarm.avoid (by decide) (fun e => l
      (ProfileTrees.law.trans (StarWarm.more (by decide)) e))⟩

/-- A variable larger than the ternary marker, with no extra unary stem. -/
def SectorArm (n : Nat) (W : Tree 1) :=
  Big (n+1) W ∧ ¬ E (spike n) W ∧ E (m0 n) W ∧ n+6 < W.n ∧
    ∃ f : Fin (n+2) → Tree 1, W = node f

/-- In particular such an arm cannot enter the replay for a rival
seventh pair, whose two surviving variables miss the marker. -/
theorem SectorArm.notPack (h : SectorArm n W) (hn : 5 ≤ n)
    (x : ¬ E (m0 n) X) (y : ¬ E (m0 n) Y) :
    ¬ E W (MixPair.pack (m0 n) X Y) := by
  obtain ⟨_,_,m,l,f,rfl⟩ := h
  intro e
  obtain ⟨i,a⟩ := Inside.down (by omega : 3 < n+2) e
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact noSmall (by rw [(markerSizes n).2.1]; omega : (m0 n).n < (node f).n) a
  · exact x (ProfileTrees.law.trans m a)
  exact y (ProfileTrees.law.trans m a)

theorem sectorWide (hn : 5 ≤ n) :
    ∃ vs : List (Tree 1), TreeLegal (n+7) vs ∧ reserve ≤ vs.length ∧
      ∀ V ∈ vs, SectorArm n V := by
  obtain ⟨xs,p,len,all⟩ := sectorActive
  refine ⟨xs.map (graft (n+1)),StarWarm.graftPlay p (by omega),by rwa [List.length_map],?_⟩
  intro V m
  obtain ⟨T,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨hit,sz,lo⟩ := all T h
  have miss : ¬ E (StarWarm.A (n+1)) T :=
    fun e => lo (ProfileTrees.law.trans (StarWarm.more (by omega : 7 ≤ n+1+1)) e)
  exact ⟨PairStart.graftBig (by omega) (by omega) lo,OneSpare.noTwo (by simp) miss,
    MixedWarm.extend hit,by rw [StarWarm.price]; omega,_,rfl⟩

theorem sectorVariables (eq : n+1 = leaves-1) :
    ∃ vs : List (Tree 1), TreeLegal (n+7) vs ∧ reserve ≤ vs.length ∧
      ∀ V ∈ vs, Big (n+1) V ∧ ¬ E (spike n) V ∧ E (m0 n) V := by
  obtain ⟨vs,p,l,h⟩ := sectorWide (n:=n) (by unfold leaves at eq; omega)
  refine ⟨vs,p,l,?_⟩
  intro V m
  obtain ⟨a,b,c,_⟩ := h V m
  exact ⟨a,b,c⟩

#print axioms SectorArm.notPack
#print axioms sectorWide
#print axioms sectorVariables
end TreeThree.AfterSpike
end
