import TreeThree.PhaseAll
import TreeThree.ProfileTrees

/-! Every affordable legal alternative in a longest history appears
in its actual remaining suffix, allowing a renumbering of vertices. -/
namespace TreeThree.MustPlay
open TreeResearch GlobalExchange Phase
open Profile (Present)
open ProfileTrees (E)
open Small (Bi hit)
open Opening (after)
open OpeningHC (D)
open DGoal (F L)
open MultiOrder (Only paint)
open FriedmanOrderBridge (TREE)

variable {q t : Nat} {A : Tree q → Prop} {pre tail : List (Tree q)}

def remaining (A : Tree q → Prop) (pre : List (Tree q)) (x : Tree q) :=
  A x ∧ ∀ y ∈ pre, ¬ E y x

/-- Optimality is inherited by the literal suffix with the original
prefix's exclusions and clock. -/
theorem suffix (opt : Best t A (pre ++ tail)) :
    Best (t + pre.length) (remaining A pre) tail := by
  obtain ⟨left,right,cross⟩ := splitLegal opt.1
  have valid : StandardTree.Permit (remaining A pre) tail :=
    fun x m => ⟨opt.2.1 _ (List.mem_append_right _ m),fun y k => cross y k x m⟩
  refine ⟨right,valid,Nat.le_antisymm ((peakSpec _ _).2 tail right valid) ?_⟩
  obtain ⟨ys,leg,allow,len⟩ := (peakSpec (t+pre.length) (remaining A pre)).1
  have joined := DecimalExchange.join left leg (fun x m y k => (allow y k).2 x m)
  have cap := (peakSpec t A).2 _ joined (by
    intro y m
    rcases List.mem_append.mp m with k|k
    · exact opt.2.1 y (List.mem_append_left _ k)
    exact (allow y k).1)
  rw [←opt.2.2,List.length_append,List.length_append,len] at cap
  exact Nat.le_of_add_le_add_left cap

theorem initial {xs : List (Tree q)} (opt : Best t A xs) {x : Tree q} (a : A x)
    (fit : x.n ≤ t) : Present E xs x :=
  (ProfileTrees.optimal opt.1 opt.2.1 opt.2.2).initial ProfileTrees.law a fit

/-- This includes the current turn. A legal alternative skipped now must
occur later, up to mutual embedding. -/
theorem chronological (opt : Best t A (pre ++ tail)) {x : Tree q} (a : A x)
    (fit : x.n ≤ t + pre.length) (free : ∀ y ∈ pre, ¬ E y x) :
    Present E tail x := initial (suffix opt) ⟨a,free⟩ fit

/-- Even the thirteen rows ruled out on turn four have to occur in
the optimal continuation from turn four. -/
theorem menu {xs : List Bi} (opt : Best 4 (after hit D) xs) :
    ∀ p ∈ DFour.menu, Present E xs p := by
  intro p m
  obtain ⟨size,adm⟩ := DFour.valid m
  exact initial opt adm size.le

theorem both {xs : List Bi} (opt : Best 4 (after hit D) xs) :
    Present E xs F ∧ Present E xs L :=
  ⟨menu opt F DGoal.memberF,menu opt L DGoal.memberL⟩

/-- Recover all fifteen rows inside the actual colour block, before
the first entirely green tree. -/
theorem colour {xs : List Bi} (opt : Best 2 hit xs) (start : Forced.Starts xs) :
    ∀ p ∈ DFour.menu, Present E (xs.drop 2) p := by
  obtain ⟨x,y,z,zs,_,rfl,hx,hy,_⟩ := start
  intro p m
  obtain ⟨size,a,f,g⟩ := DFour.valid m
  refine chronological (pre:=[x,y]) (tail:=z::zs) opt a size.le ?_
  intro u h e
  rcases List.mem_cons.mp h with rfl|k
  · exact f (ProfileTrees.law.trans hx.2 e)
  obtain rfl := List.mem_singleton.mp k
  exact g (ProfileTrees.law.trans hy.2 e)

/-- The renaming that exhibits the first four terms also exhibits every
legal four-vertex alternative on turns 4 through W−1. -/
theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2) (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Forced.Starts p ∧ Divided 0 p rest ∧ ∀ z ∈ DFour.menu, Present E (p.drop 2) z := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,h,start,div⟩ := Phase.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,h,start,div,colour div.1 start⟩

#print axioms chronological
#print axioms both
#print axioms three
end TreeThree.MustPlay
