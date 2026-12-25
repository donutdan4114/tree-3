import TreeThree.DelayCut

/-! A long constrained interval, the third and fourth pairs, and the length identity. -/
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

/-- All free components are at least b+4 throughout a long opening interval. -/
theorem wide (eq : n+1 = leaves-1) (o : Opt (3*(n+4)+4) (Remaining n) (pre ++ x::xs))
    (early : pre.length < reserve/4) : WideOnly n x := by
  intro T V g t v f
  by_contra! bad
  have k := cutAt eq o (A:=V) ⟨v,f,by omega⟩
  have l := (k.limit ⟨_,_,Inside.swap g,v,t,ProfileTrees.law.refl _⟩).1
  have := reserveSize eq
  omega

theorem longDelay (eq : n+1 = leaves-1) (o : Opt (3*(n+4)+4) (Remaining n) xs) :
    reserve ≤ xs.length ∧ ∀ u ∈ xs.take (reserve/4), WideOnly n u := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have a : Small n (m1 n) := ⟨(InsideWarm.markers hn).2.2,(InsideWarm.exclusions hn).2,
    (markerSizes n).2.2.1.le⟩
  obtain ⟨ws,p,len,h⟩ := highSupply eq a
  refine ⟨len.trans (o.2.2 _ p (fun y i => (h y i).1)),?_⟩
  intro u i
  obtain ⟨pre,tail,e⟩ := List.append_of_mem i
  have ll : (xs.take (reserve/4)).length = min (reserve/4) xs.length := List.length_take
  rw [e,List.length_append,List.length_cons] at ll
  have l := List.take_append_drop (reserve/4) xs
  rw [e,List.append_assoc,List.cons_append] at l
  rw [← l] at o
  exact wide eq o (by omega)

theorem afterSquare (o : Opt (3*(n+4)+4) (Remaining n) (x::xs)) (h : Both x (square n)) :
    Opt (3*(n+4)+5) (OpenSlot n) xs := by
  have r : TrioNext.Live (Remaining n) [x] = OpenSlot n := by
    funext y
    apply propext
    simp only [TrioNext.Live,OpenSlot,List.forall_mem_singleton]
    exact and_congr_right (fun _ => ⟨fun a e => a (TrioNext.law.trans h.1 e),
      fun a e => a (TrioNext.law.trans h.2 e)⟩)
  rw [←r]
  exact TrioNext.Opt.suffix (pre:=[x]) o

theorem delayStart (eq : n+1 = leaves-1) (o : Opt (3*(n+4)+4) (Remaining n) xs) :
    ∃ x y tail, xs = x::y::tail ∧ Both x (square n) ∧
      (∃ V, Both y (row (n+1) (spike n) V) ∧ Big (n+1) V ∧ Free n V ∧ V.n = n+8) ∧
      Opt (3*(n+4)+5) (OpenSlot n) (y::tail) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have := reserveSize eq
  have l := (longDelay eq o).1
  cases xs with
  | nil => simp at l; omega
  | cons x xs =>
    cases xs with
    | nil => simp at l; omega
    | cons y tail =>
      have a := squareFromDelay hn (o.2.1 x (.head _)) o.1.1
        (wide (pre:=[]) eq o (by rw [List.length_nil]; omega))
      have b := afterSquare o a
      have w := wide (pre:=[x]) (x:=y) (xs:=tail) eq o (by simp only [List.length_cons,List.length_nil]; omega)
      exact ⟨x,y,tail,rfl,a,nextFromDelay hn (b.2.1 _ (.head _)) b.1.1 w,b⟩

theorem delayLength (eq : n+1 = leaves-1) :
    ∃ g, Trio.Maximum (OpenSlot n) (3*(n+4)+5) g ∧
      FivePair.pairs 2 = 3+g+peak (n+4+5+g) (MarkedCut.mid (n+1)) := by
  obtain ⟨p,h,z⟩ := length eq
  obtain ⟨us,a,b,rfl⟩ := h.1
  obtain ⟨x,y,tail,rfl,_,_,u⟩ := delayStart eq (TrioNext.ofMaximum h a b rfl)
  refine ⟨(y::tail).length,⟨⟨_,u.1,u.2.1,rfl⟩,u.2.2⟩,?_⟩
  rw [z,List.length_cons,show n+4+4+((y::tail).length+1) = n+4+5+(y::tail).length by omega]
  omega

#print axioms wide
#print axioms longDelay
#print axioms afterSquare
#print axioms delayStart
#print axioms delayLength
end TreeThree.AfterSpike
end
