import TreeThree.DelayHigh

/-! Eight descending root degrees, each with decreasing unary stems.
The common guarded child prevents descent into smaller-degree cores
and the root degree rules out alignment at a ternary replay packet. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (child tipIn)
open GuardPair (forkSize left)
open StarWarm (graft arms leaves noSmall)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open PairStart (Big row)
open StrictSeeds (spike)
open ArmReplay (stem stemIn stemSize)
variable {n s t u i j k l p q : Nat} {A C T V G : Tree 1}

private theorem coreGuard (k : Nat) (G : Tree 1) :
    E G (graft (k+3) G) := by
  simpa [graft,arms] using child (arms (k+3) G) 0

private theorem coreBack (e : E (stem (graft (k+3) G) p) (stem (graft (l+3) G) q)) :
    k ≤ l := by
  have h := ProfileTrees.law.trans (stemIn _ p) e
  clear e
  induction q with
  | succ q ih => exact ih (SecondLift.branchDive (by omega : 2 ≤ k+3+1) h)
  | zero =>
    by_contra! bad
    obtain ⟨a,r⟩ := Inside.down (by omega : l+3+1 < k+3+1) h
    have m : E (arms (l+3) G a) G := by
      cases a using Fin.cases with
      | zero => exact ProfileTrees.law.refl _
      | succ _ => exact tipIn _
    exact noSmall (by rw [StarWarm.price]; omega : G.n < (graft (k+3) G).n)
      (ProfileTrees.law.trans r m)

private theorem coreAvoid (a : ¬ E (guard n C) T) (b : ¬ E (guard n C) V) :
    ¬ E (stem (graft (k+3) (guard n C)) p) (box n C T V) := by
  intro e
  have h := ProfileTrees.law.trans (stemIn _ p) e
  obtain ⟨i,m⟩ := Inside.down (by omega : 3 < k+3+1) h
  rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) i with rfl|rfl|rfl
  · exact noSmall (by rw [StarWarm.price]; omega :
      (guard n C).n < (graft (k+3) (guard n C)).n) m
  · exact a (ProfileTrees.law.trans (coreGuard _ _) m)
  exact b (ProfileTrees.law.trans (coreGuard _ _) m)

private def filler (n s : Nat) (C : Tree 1) (i : Nat) : Tree 1 :=
  stem (graft (i / (s/2+1)+3) (guard n C)) (i % (s/2+1))

private theorem fillerBack (e : E (filler n s C i) (filler n s C j)) : i ≤ j := by
  unfold filler at e
  have r := coreBack e
  by_contra! h
  have z := le_antisymm r (Nat.div_le_div_right h.le)
  have p := ProfileTrees.mono e
  rw [stemSize,stemSize,z] at p
  have m := Nat.mod_add_div i (s/2+1)
  rw [z] at m
  have := Nat.mod_add_div j (s/2+1)
  omega

private theorem digitBound (lt : i < 4*s) : i / (s/2+1) < 8 :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

private theorem fillerBig (hn : 9 ≤ n) (c : Big (n+1) C) (lt : i < 4*s) :
    Big (n+1) (filler n s C i) ∧ E (spike n) (filler n s C i) := by
  have h := spikeBig (n:=n) (by omega)
  have a : MarkedCut.mid (n+1) (guard n C) :=
    MiddlePacket.forkMid (by omega) h.1 c.1.2
  have b : E (spike n) (filler n s C i) :=
    ProfileTrees.law.trans (left _ _) (ProfileTrees.law.trans (coreGuard _ _) (stemIn _ _))
  refine ⟨⟨⟨ProfileTrees.law.trans h.1.1 b,?_⟩,h.2.trans_le (ProfileTrees.mono b)⟩,b⟩
  have := digitBound lt
  apply JointPack.avoidStem (by omega : 6 ≤ n+1)
  exact StarWarm.avoid (by omega : i / (s/2+1)+3+1 < n+1+2) a.2

private theorem fillerPrice (fit : A.n+C.n+(n+4) ≤ s) (large : 20*(n+8) ≤ s)
    (lt : i < 4*s) : cost (row (n+1) A (filler n s C i)) ≤ 2*s-4*(n+8) := by
  rw [row,cost3,bSize,filler,stemSize,StarWarm.price,guard,forkSize,spikeSize]
  have := digitBound lt
  have := Nat.mod_lt i (by omega : 0 < s/2+1)
  omega

private theorem descendingPlay (f : Nat → Trio)
    (price : ∀ i < k, cost (f i) ≤ t)
    (back : ∀ i < k, ∀ j < k, Match (f i) (f j) → i ≤ j) :
    Play t ((List.range k).reverse.map f) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons]
    refine ⟨price k (by omega),?_,ih (fun i l => (price i (by omega)).trans (by omega))
      (fun i u j v => back i (by omega) j (by omega))⟩
    intro y m e
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    have l := List.mem_range.mp (List.mem_reverse.mp h)
    have := back k (by omega) j (by omega) e
    omega

theorem guardFillers (eq : n+1 = leaves-1) (a : Big (n+1) A) (c : Big (n+1) C)
    (fit : A.n+C.n+(n+4) ≤ s) (large : 20*(n+8) ≤ s) :
    ∃ fs, Play (2*s-4*(n+8)) fs ∧ 4*s ≤ fs.length ∧
      ∀ x ∈ fs, ∃ W, x = row (n+1) A W ∧ Big (n+1) W ∧ E (spike n) W ∧ E C W ∧
        ∀ T V, ¬ E (guard n C) T → ¬ E (guard n C) V → ¬ E W (box n C T V) := by
  have hn : 9 ≤ n := by unfold leaves at eq; omega
  let f (i : Nat) := row (n+1) A (filler n s C i)
  refine ⟨(List.range (4*s)).reverse.map f, descendingPlay f
    (fun _ lt => fillerPrice fit large lt) ?_,by simp,?_⟩
  · intro i _ j lt e
    apply fillerBack (n:=n) (s:=s) (C:=C)
    rcases PairStart.compare (by omega) a (fillerBig hn c lt).1 e with p|p
    · exact p.2
    exact ProfileTrees.law.trans p.2 p.1
  intro x m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,v⟩ := fillerBig hn c (List.mem_range.mp (List.mem_reverse.mp h))
  exact ⟨_,rfl,u,v,ProfileTrees.law.trans (GuardPair.right _ _)
    (ProfileTrees.law.trans (coreGuard _ _) (stemIn _ _)),fun _ _ a b => coreAvoid a b⟩

theorem fillers (eq : n+1 = leaves-1) (a : Small n A) (c : Big (n+1) C)
    (fit : A.n+C.n+(n+4) ≤ s) (large : 20*(n+8) ≤ s) :
    ∃ fs, Play (2*s-4*(n+8)) fs ∧ 4*s ≤ fs.length ∧
      ∀ x ∈ fs, ∃ W, x = row (n+1) A W ∧ Big (n+1) W ∧ E (spike n) W ∧
        ∀ T V, ¬ E (guard n C) T → ¬ E (guard n C) V → ¬ E W (box n C T V) := by
  obtain ⟨fs,p,l,h⟩ := guardFillers eq a.1 c fit large
  refine ⟨fs,p,l,fun x i => ?_⟩
  obtain ⟨W,e,b,g,_,k⟩ := h x i
  exact ⟨W,e,b,g,k⟩

#print axioms fillers
#print axioms guardFillers
end TreeThree.AfterSpike
end
