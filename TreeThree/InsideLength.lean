import TreeThree.InsideFirst
import TreeThree.FivePairProduct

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

def Rest (n : Nat) (x : Trio) := Large (n+1) x ∧ ¬ Match (pair n 0 0) x

theorem rest (hn : 5 ≤ n) (T V : Tree 1) (t : Big (n+1) T) (v : Big (n+1) V) :
    Rest n (row (n+1) T V) ↔ ¬ E (spike n) T ∨ ¬ E (spike n) V := by
  have hk : 6 ≤ n+1 := by omega
  constructor
  · rintro ⟨_,m⟩
    by_contra! hit
    exact m (MixOrder.vec (ProfileTrees.law.refl _) hit.1 hit.2)
  intro u
  refine ⟨PairStart.ok hk t v,fun e => ?_⟩
  have l := PairStart.compare hk t v (C:=spike n) (D:=spike n) e
  rcases l with h|h
  · exact u.elim (fun q => q h.1) (fun q => q h.2)
  exact u.elim (fun q => q h.2) (fun q => q h.1)

theorem after (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+2) (Large (n+1)) (x::xs)) :
    Opt (3*(n+4)+3) (Rest n) xs := by
  have h := strictFirst eq opt
  have r : TrioNext.Live (Large (n+1)) [x] = Rest n := by
    funext y
    apply propext
    simp only [TrioNext.Live,Rest,List.forall_mem_singleton]
    exact and_congr_right (fun _ => ⟨fun a e => a (TrioNext.law.trans h.1 e),
      fun a e => a (TrioNext.law.trans h.2 e)⟩)
  rw [←r]
  exact TrioNext.Opt.suffix (pre:=[x]) opt

theorem length (eq : n+1 = leaves-1) :
    ∃ g, Trio.Maximum (Rest n) (3*(n+4)+3) g ∧
      FivePair.pairs 2 = 1+g+peak (n+4+3+g) (MarkedCut.mid (n+1)) := by
  obtain ⟨p,h,z⟩ := FivePair.factor eq (le_refl 2)
  obtain ⟨xs,a,b,rfl⟩ := h.1
  have opt := TrioNext.ofMaximum h a b rfl
  cases xs with
  | nil => exact (nonempty eq opt rfl).elim
  | cons x xs =>
    have u := after eq opt
    refine ⟨xs.length,⟨⟨_,u.1,u.2.1,rfl⟩,u.2.2⟩,?_⟩
    rw [z,List.length_cons,show n+1+3+2+(xs.length+1) = n+4+3+xs.length by omega]
    omega

#print axioms rest
#print axioms after
#print axioms length
end TreeThree.Inside
end
