import TreeThree.PairStartSplit

/-! With just one spare vertex the cut fails on every optimum.
An immediate compulsory move witnesses each side of the reversal. -/
noncomputable section
namespace TreeThree.PairStart
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open MiddleCut (Pairs bTop literal)
open MiddleSingle (Large Single Tall tall line)
open RayShape (chain chainSize)
open StarWarm (graft price reflect noLarger)

theorem scarce (hk : 6 ≤ k) (opt : Opt (3*(k+3)+1) (Pairs k) (x::xs)) :
    Single k x ∧ ∃ y ∈ xs, Large k y := by
  have p := opt.2.1 x (.head _)
  have single : Single k x := by
    obtain ⟨T,V,g,_,_,_⟩ := p.orient
    have h := opt.1.1
    rw [g.price,bSize] at h
    exact ⟨p,fun a => by have := (tall g).mp a; omega⟩
  obtain ⟨D,g,d⟩ := single.view
  have size : D.n ≤ k+4 := by
    have l := (TrioNext.mono g.2).trans opt.1.1
    rw [MiddleSingle.lineCost] at l
    omega
  obtain ⟨a,f,_⟩ := first hk
  obtain ⟨sa,sf,_⟩ := small k
  have full : D.n = k+4 := by
    by_contra smaller
    have e : E D (J k) := by
      have h := ProfileTrees.mono d.1
      exact TrioNext.reverse d.1 (by rw [jSize] at h ⊢; omega)
    obtain ⟨y,m,into,_⟩ := opt.maxed.initial TrioNext.law (MiddleSingle.lineOK hk a.1).1
      (by rw [MiddleSingle.lineCost,sa]; omega)
    rcases List.mem_cons.mp m with rfl|m
    · exact noSmall (by omega : D.n < (aa k).n)
        (MiddleSingle.lineBack hk d (TrioNext.law.trans into g.1))
    exact opt.1.2.1 y m (TrioNext.law.trans g.1
      (TrioNext.law.trans (MiddleSingle.lineMap (ProfileTrees.law.trans e a.1.1)) into))
  obtain ⟨C,c,l,miss⟩ : ∃ C, Big k C ∧ C.n = k+4 ∧ ¬ E D C := by
    by_cases h : E D (aa k)
    · exact ⟨_,f,sf,fun e => (avoid hk).1 (ProfileTrees.law.trans
        (TrioNext.reverse h (by omega)) e)⟩
    exact ⟨_,a,sa,h⟩
  have tail := TrioNext.Opt.suffix (pre:=[x]) (tail:=xs) opt
  have live : Live (Pairs k) [x] (row k C C) := by
    refine ⟨(ok hk c c).1,?_⟩
    intro z m e
    rw [List.mem_singleton.mp m] at e
    have h := compare hk c c (C:=J k) (D:=D) (TrioNext.law.trans g.2 e)
    exact h.elim (fun q => miss q.2) (fun q => miss q.2)
  obtain ⟨y,m,into,_⟩ := tail.maxed.initial TrioNext.law live
    (by rw [row,cost3,bSize,l,List.length_singleton]; omega)
  exact ⟨single,y,m,(tail.2.1 _ m).1,(ok hk c c).2.map into⟩

theorem sharp (hk : 6 ≤ k) (opt : Opt (3*(k+3)+1) (Pairs k) xs) :
    ∃ x tail, xs = x::tail ∧ Single k x ∧ ∃ y ∈ tail, Large k y := by
  cases xs with
  | cons x tail => exact ⟨x,tail,rfl,scarce hk opt⟩
  | nil =>
    obtain ⟨x,m,_⟩ := opt.maxed.initial TrioNext.law (MiddleSingle.lineOK hk (JointWarm.mid hk)).1
      (by rw [MiddleSingle.lineCost,jSize]; omega)
    contradiction

#print axioms scarce
#print axioms sharp
end TreeThree.PairStart
end
