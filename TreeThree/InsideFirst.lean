import TreeThree.InsideReplay
import TreeThree.InsideRay
import TreeThree.InsideGroup
import TreeThree.InsideWarm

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

open TrioNext (Opt)
open StrictSeeds (pair)
open MiddleCut (Pairs)
variable {i j : Fin 4} {xs : List Trio}

theorem available (hn : 5 ≤ n) : Nonempty (Codes n) := by
  apply bundle
  intro a l
  rcases (by decide : ∀ i : Fin 4, i ≠ 0 → i=1 ∨ i=2 ∨ i=3) a l with rfl|rfl|rfl
  · exact InsideGroup.compile hn
  · exact InsideRay.compile hn false
  exact InsideRay.compile hn true

theorem improve (eq : n+1 = leaves-1) (nz : j ≠ 0)
    (leg : Play (3*(n+4)+3) xs) (ok : ∀ x ∈ xs, Large (n+1) x)
    (miss : ∀ x ∈ xs, ¬ Match (pair n i j) x) :
    ∃ ys, Play (3*(n+4)+2) ys ∧ (∀ y ∈ ys, Large (n+1) y) ∧
      1000*(n+4)+4*xs.length ≤ ys.length := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨c⟩ := available hn
  obtain ⟨ws,supply,size,h⟩ := InsideWarm.supply eq
  obtain ⟨ys,p,l,v⟩ := replay hn c nz leg ok miss
    (t:=3*(n+4)+2+ws.length) (by omega)
  refine ⟨_,DecimalExchange.join supply p ?_,List.forall_mem_append.mpr
    ⟨fun x a => (h x a).1,?_⟩,by rw [List.length_append,l]; omega⟩
  · intro x m y a
    obtain ⟨_,_,_,z,_,rfl⟩ := v y a
    exact z.exclude hn (h x m).2
  intro y a
  obtain ⟨_,_,_,z,_,rfl⟩ := v y a
  exact z.large hn _

theorem strictFirst (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+4)+2) (Large (n+1)) (x::xs)) : Both x (pair n 0 0) := by
  obtain ⟨i,j,l,h⟩ := StrictSeeds.sorted (opt.2.1 _ (.head _)) opt.1.1
  by_cases z : j = 0
  · have : i = 0 := by omega
    rwa [this,z] at h
  obtain ⟨ys,a,b,s⟩ := improve eq z opt.1.2.2
    (fun y m => opt.2.1 _ (.tail _ m)) (i:=i)
    (fun y m e => opt.1.2.1 _ m (TrioNext.law.trans h.1 e))
  have := opt.2.2 _ a b
  rw [List.length_cons] at this
  omega

theorem nonempty (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+4)+2) (Large (n+1)) xs) : xs ≠ [] := by
  obtain ⟨ws,p,l,h⟩ := InsideWarm.supply eq
  have := opt.2.2 _ p (fun x m => (h x m).1)
  intro e
  rw [e,List.length_nil] at this
  omega

theorem first (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+2) (Pairs (n+1)) xs) :
    ∃ x tail, xs=x::tail ∧ Both x (pair n 0 0) := by
  obtain ⟨pre,tail,rfl,l,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil => exact (nonempty eq l rfl).elim
  | cons x ys => exact ⟨x,ys++tail,rfl,strictFirst eq l⟩

theorem omitted (eq : n+2 = leaves-1) (opt : Opt (3*(n+5)+2) (Pairs (n+2)) xs) :
    ¬ Profile.Present Match xs (StrictSeeds.probe n) := by
  obtain ⟨x,ys,rfl,l⟩ := first eq opt
  exact (StrictSeeds.recognize eq opt).mp l

#print axioms available
#print axioms improve
#print axioms strictFirst
#print axioms nonempty
#print axioms first
#print axioms omitted
end TreeThree.Inside
end
