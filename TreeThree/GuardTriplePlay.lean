import TreeThree.GuardTriple
import TreeThree.ExtraWidth

/-! Each tag buys a full pair game. The guard itself can serve as
the first tag since it is strictly smaller than any guarded tree. -/
noncomputable section
namespace TreeThree.GuardTriple
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open GuardPair (fork forkSize left cancel down pad padSize big)
variable {x y : Trio} {xs ys : List Trio} {t k r s : Nat} {A T U : Tree 1}
open GuardPair (Safe)

def gain (n : Nat) := iterate weak (weak n - 1) n

theorem ample {n : Nat} (h : 10 ≤ n) : 11 ≤ gain n := by
  have b := weakGrow n
  exact (show 11 ≤ weak n by omega).trans
    (SafeGrowth.iterSteps weakGrow (by omega : 1 ≤ weak n - 1))

theorem funded {n : Nat} (h : 10 ≤ n) : 4*gain n+6 ≤ pair (3*n+7) := by
  have b := Spine.four (gain n) (ample h)
  have f := GuardPair.allRows (x:=n) (y:=n) (t:=3*n+7) (by omega) (by omega)
  rw [show weak n = (weak n-1)+1 by have := weakGrow n; omega,SafeGrowth.last] at f
  exact b.trans f

theorem row (avoid : Safe A T) (fit : r+T.n+2*A.n+3 ≤ t) :
    ∃ xs, Play t xs ∧ xs.length = pair r ∧ ∀ X ∈ xs, ∃ Y, Pair Y ∧ X = move A T Y := by
  obtain ⟨us,ok,a,len⟩ := (TrioMore.pairSpec r).1
  refine ⟨us.map (move A T),play ok a avoid fit,by rw [List.length_map,len],?_⟩
  intro X m
  obtain ⟨U,h,rfl⟩ := List.mem_map.mp m
  exact ⟨U,a U h,rfl⟩

theorem blocks {tags : List (Tree 1)} {s y : Nat} (ok : TreeLegal s tags)
    (avoid : ∀ T ∈ tags, Safe A T) (nonempty : 0 < tags.length)
    (hy : 10 ≤ y) (fit : 2*A.n + s + 3*y + 10 ≤ t) :
    ∃ xs, Play t xs ∧ 4*iterate gain tags.length y+6 ≤ xs.length ∧
      ∀ X ∈ xs, ∃ T ∈ tags, ∃ U, Pair U ∧ X = move A T U := by
  induction tags generalizing s t y with
  | nil => contradiction
  | cons T tags ih =>
    have bound := ok.1
    obtain ⟨xs,leg,len,seen⟩ := row (t:=t) (r:=3*y+7)
      (avoid T List.mem_cons_self) (by omega)
    rw [List.length_cons,iterate]
    have small : ∀ S ∈ tags, Safe A S := fun S m => avoid S (List.mem_cons_of_mem _ m)
    have b := funded hy
    by_cases pos : 0 < tags.length
    · obtain ⟨ys,after,low,use⟩ := ih ok.2.2 small pos
        (t:=t+xs.length) (y:=gain y) (by have := ample hy; omega) (by omega)
      refine ⟨xs++ys,DecimalExchange.join leg after ?_,by rw [List.length_append]; omega,?_⟩
      · intro X m Y n e
        obtain ⟨U,a,rfl⟩ := seen _ m
        obtain ⟨S,h,V,c,rfl⟩ := use _ n
        exact ok.2.1 S h (reflect a c (small _ h) e).1
      intro X m
      rcases List.mem_append.mp m with u|v
      · exact ⟨T,List.mem_cons_self,seen _ u⟩
      obtain ⟨S,h,w⟩ := use _ v
      exact ⟨S,List.mem_cons_of_mem _ h,w⟩
    · have zero : tags.length = 0 := by omega
      rw [zero,iterate]
      exact ⟨xs,leg,by omega,fun X m => ⟨T,List.mem_cons_self,seen X m⟩⟩

/-- The first tree can also serve as the first tag. Its own fork is
strictly too large to enter it, saving one entire row. -/
theorem allRows {x y t : Nat} (hy : 10 ≤ y) (fit : 3*x+3*y+13 ≤ t) :
    4*iterate gain (weak x) y+6 ≤ triple t := by
  obtain ⟨tags,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change tags.length = weak x at len
  have big := weakGrow x
  cases tags with
  | nil => rw [List.length_nil] at len; omega
  | cons A tags =>
    have bound := ok.1
    have avoid : ∀ T ∈ A::tags, Safe A T := by
      intro T m
      rcases List.mem_cons.mp m with rfl|u
      · exact Or.inl rfl
      exact Or.inr (ok.2.1 _ u)
    obtain ⟨xs,leg,low,seen⟩ := blocks (A:=A) (t:=t)
      ok avoid (by rw [len]; omega) hy (by omega)
    rw [←len]
    apply low.trans
    apply (TrioMore.tripleSpec t).2 xs leg
    intro X m
    obtain ⟨T,_,U,_,rfl⟩ := seen X m
    exact allow _ T U


def length := iterate gain NestedRun.count 11

theorem actual : 4*length+6 ≤ triple Trio.initial :=
  allRows (x:=281474976710640) (y:=11) (t:=Trio.initial) (by decide) (by decide)

#print axioms funded
#print axioms blocks
#print axioms allRows
#print axioms actual
end TreeThree.GuardTriple
end
