import TreeThree.InsideWarmVariable

/-! Protected supply at excess two. The first three pairs exclude the
next row via its fixed component. Both active trees of every pair
contain one of the three markers. -/
noncomputable section
namespace TreeThree.InsideWarm
open TreeResearch GlobalExchange Inside
open ProfileTrees (E)
open RayShape (node project align tip tipSize tipIn edge chain chainSize bush bushSize)
open StarWarm (A B arms smallNo noSmall leaves)
open StrictSeeds (spike triple threeSons)
open PairStart (Big row)
open OneSpare (two)
variable {n : Nat} {T V C D : Tree 1}

open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open MiddleSingle (Large)
open GuardPair (fork forkSize)

theorem markers (hn : 5 ≤ n) :
    Big (n+1) (spike n) ∧ Big (n+1) (m0 n) ∧ Big (n+1) (m1 n) := by
  have big : 6 ≤ n+1 := by omega
  refine ⟨StrictSeeds.valid hn 0,PairStart.graftBig big (by simp) (smallNo (by simp)),?_⟩
  exact PairStart.graftBig big (by simp [forkSize]) (smallNo (by simp [forkSize]))

theorem exclusions (hn : 5 ≤ n) :
    ¬ E (spike n) (m0 n) ∧ ¬ E (spike n) (m1 n) ∧ ¬ E (m0 n) (m1 n) := by
  refine ⟨OneSpare.noTwo (by simp) (smallNo (by simp; omega)),
    OneSpare.noTwo (by simp) (smallNo (by simp [forkSize]; omega)),?_⟩
  intro e
  have h : E (bush 3) (fork (chain 1) (chain 1)) := StarWarm.reflect e
  obtain ⟨i,p⟩ := Inside.down (by decide : 2 < 3) h
  have no : ¬ E (bush 3) (chain 1) := smallNo (by simp)
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl <;> exact no p

def firstRows (n : Nat) : List Trio :=
  [row (n+1) (spike n) (spike n),row (n+1) (m0 n) (spike n),row (n+1) (m0 n) (m0 n)]

theorem firstPlay (hn : 5 ≤ n) : Play (3*(n+4)+2) (firstRows n) := by
  have hk : 6 ≤ n+1 := by omega
  obtain ⟨s,a,_⟩ := markers hn
  obtain ⟨ss,sa,_⟩ := markerSizes n
  have m := (exclusions hn).1
  unfold firstRows
  refine ⟨?_,?_,?_,?_,?_,by simp,trivial⟩
  · rw [row,cost3,bSize,ss]; omega
  · intro x h e
    rcases List.mem_cons.mp h with rfl|h
    · exact (PairStart.compare hk a s e).elim (fun v => m v.1) (fun v => m v.2)
    obtain rfl := List.mem_singleton.mp h
    exact (PairStart.compare hk a a e).elim (fun v => m v.1) (fun v => m v.1)
  · rw [row,cost3,bSize,ss,sa]; omega
  · intro x h e
    obtain rfl := List.mem_singleton.mp h
    exact (PairStart.compare hk a a e).elim (fun v => m v.2) (fun v => m v.2)
  rw [row,cost3,bSize,sa]; omega

theorem rowMarked (hn : 5 ≤ n) (a : Big (n+1) T) (b : Big (n+1) V)
    (c : Mark n T) (d : Mark n V) :
    Large (n+1) (row (n+1) T V) ∧ Protected n (row (n+1) T V) :=
  ⟨PairStart.ok (by omega) a b,T,V,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,c,d⟩

theorem firstSpec (hn : 5 ≤ n) {x : Trio} (h : x ∈ firstRows n) :
    Large (n+1) x ∧ Protected n x := by
  obtain ⟨s,a,_⟩ := markers hn
  have ms : Mark n (spike n) := .inl (ProfileTrees.law.refl _)
  have ma : Mark n (m0 n) := .inr (.inl (ProfileTrees.law.refl _))
  simp only [firstRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact rowMarked hn s s ms ms
  · exact rowMarked hn a s ma ms
  exact rowMarked hn a a ma ma

theorem firstAvoid (hn : 5 ≤ n) {x : Trio} (h : x ∈ firstRows n)
    (t : Big (n+1) T) : ¬ Match x (row (n+1) (m1 n) T) := by
  have hk : 6 ≤ n+1 := by omega
  have b := (markers hn).2.2
  obtain ⟨_,sb,ab⟩ := exclusions hn
  simp only [firstRows,List.mem_cons,List.not_mem_nil,or_false] at h
  intro e
  rcases h with rfl|rfl|rfl
  · exact (PairStart.compare hk b t e).elim (fun v => sb v.1) (fun v => sb v.2)
  · exact (PairStart.compare hk b t e).elim (fun v => ab v.1) (fun v => sb v.2)
  exact (PairStart.compare hk b t e).elim (fun v => ab v.1) (fun v => ab v.2)

theorem fixedPlay {us : List (Tree 1)} (p : TreeLegal (n+6) us) :
    Play (3*(n+4)+2+(firstRows n).length) (us.map (row (n+1) (m1 n))) := by
  refine StarWarm.mapped (f:=row (n+1) (m1 n)) (i:=2*n+11) ?_ ?_ p
    (by rw [show (firstRows n).length = 3 by rfl]; omega)
  · intro U V e
    have put (W) : row (n+1) (m1 n) W =
        TagTail.put ![B (n+1),m1 n,m1 n] 2 W := by
      funext i
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> rfl
    rw [put,put] at e
    exact Second.putCancel e
  intro V
  rw [row,cost3,bSize,(markerSizes n).2.2.1]; omega

theorem supply (eq : n+1 = leaves-1) :
    ∃ ws, Play (3*(n+4)+2) ws ∧ 1000*(n+4) ≤ ws.length ∧
      ∀ x ∈ ws, Large (n+1) x ∧ Protected n x := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨us,p,len,m⟩ := variableRow hn
  refine ⟨_,DecimalExchange.join (firstPlay hn) (fixedPlay p) ?_,?_,
    List.forall_mem_append.mpr ⟨fun _ h => firstSpec hn h,?_⟩⟩
  · intro x h y q
    obtain ⟨V,a,rfl⟩ := List.mem_map.mp q
    exact firstAvoid hn h (m V a).1
  · rw [List.length_append,List.length_map]
    have cap : 1000*(n+4) ≤ 1000*Trio.initial := by
      unfold leaves at eq
      unfold Trio.initial
      omega
    exact (cap.trans (Nat.lt_two_pow_self.le.trans len)).trans (Nat.le_add_left _ _)
  intro y h
  obtain ⟨V,a,rfl⟩ := List.mem_map.mp h
  exact rowMarked hn (markers hn).2.2 (m V a).1 (.inr (.inr (ProfileTrees.law.refl _))) (m V a).2

#print axioms markers
#print axioms exclusions
#print axioms firstPlay
#print axioms rowMarked
#print axioms firstSpec
#print axioms firstAvoid
#print axioms fixedPlay
#print axioms supply
end TreeThree.InsideWarm
end
