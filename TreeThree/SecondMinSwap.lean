import TreeThree.SecondMinLift

/-! If no selected shape of cost b+2 contains z, the first move x
cannot have two lifts avoiding z. Otherwise trade x for z, and play
both of those lifts in place of the former second move. -/
noncomputable section
namespace TreeThree.SecondMin
open TreeResearch TrioNext TagTail Second
open QuadPhase (Trio Match cost Play)
open TagPeak (Lift)
open scoped Classical
variable {x y z : Trio} {xs : List Trio} {P : Trio → Prop} {b t : Nat}

private theorem mapStep (play : Play t xs) (f : Trio → Trio)
    (cheap : ∀ w ∈ xs, cost (f w) ≤ cost w)
    (reflect : ∀ u ∈ xs, ∀ v ∈ xs, Match (f u) (f v) → Match u v) :
    Play (t+1) (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨((cheap w (.head _)).trans play.1).trans (Nat.le_succ _),?_,
      ih play.2.2 (fun u m => cheap _ (.tail _ m))
        (fun u m v n => reflect _ (.tail _ m) _ (.tail _ n))⟩
    intro v m e
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    exact play.2.1 u n (reflect w (.head _) u (.tail _ n) e)

/-- At the minimum allowance a new first move z may replace the former
first move x. Map any later copy of z back to x. Since x is of minimum
cost, no other old suffix term can precede it in the embedding order. -/
theorem noSwap (r : Rule P b) (opt : Opt b P (x::y::xs))
    (pz : P z) (cz : cost z = b) (no : ¬ Match x z)
    (out : Outside P (b+2) (x::y::xs) z) : ¬ Rich P z x := by
  rintro ⟨a,c,ha,hc,ne,na,nc⟩
  have px := opt.2.1 x (.head _)
  have cx := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
  have nz : ¬ Match z x := fun h => no (reverseMatch h (cz.trans cx.symm))
  have allowed (w) (m : w ∈ xs) := opt.2.1 w (.tail _ (.tail _ m))
  have first (w) (m : w ∈ xs) := opt.1.2.1 w (.tail _ m)
  have back (w) (m : w ∈ xs) : ¬ Match w x := by
    intro h
    have := TrioNext.mono h
    have := r.floor (allowed w m)
    exact first w m (reverseMatch h (by omega))
  have collapse (w) (m : w ∈ xs) (h : Match z w) : Match w z := by
    rcases (TrioNext.mono h).eq_or_lt with eq|hi
    · exact reverseMatch h eq
    obtain ⟨v,f,g⟩ := between r pz (allowed w m) h hi
    have size := f.2.2.trans (congrArg (·+1) cz)
    rcases (shadow r opt f.1 size).mp (out.up f.2.1) with a|a
    · exact (first w m (law.trans a g)).elim
    exact (opt.1.2.2.2.1 w m (law.trans (shapeEq.mp a).1 g)).elim
  let swap (w : Trio) := if Match z w then x else w
  have leg : Play (b+2+1) (xs.map swap) := by
    apply mapStep opt.1.2.2.2.2
    · intro w m
      unfold swap
      split
      · exact cx.le.trans (r.floor (allowed w m))
      exact le_rfl
    intro u m v n
    by_cases p : Match z u <;> by_cases q : Match z v
    · exact fun _ => law.trans (collapse u m p) q
    · exact fun h => (first v n (by simpa [swap,p,q] using h)).elim
    · exact fun h => (back u m (by simpa [swap,p,q] using h)).elim
    simp [swap,p,q]
  have fresh (w) (m : w ∈ xs.map swap) :
      P w ∧ ¬ Match z w ∧ ∀ u, Lift P x u → ¬ Match u w := by
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    by_cases h : Match z v
    · rw [show swap v = x by simp [swap,h]]
      refine ⟨px,nz,fun u l e => ?_⟩
      have := TrioNext.mono e
      have := l.2.2
      omega
    rw [show swap v = v by simp [swap,h]]
    exact ⟨allowed v n,h,fun _ l e => first v n (law.trans l.2.1 e)⟩
  have longer : Play b (z::a::c::xs.map swap) := by
    have ca := ha.2.2
    have cc := hc.2.2
    refine ⟨cz.le,?_,by omega,?_,by omega,fun w m => (fresh w m).2.2 _ hc,leg⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact na
      rcases List.mem_cons.mp m with rfl|m
      · exact nc
      exact (fresh w m).2.1
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ne
    exact (fresh w m).2.2 _ ha
  have cap := opt.2.2 _ longer (by
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact pz
    rcases List.mem_cons.mp m with rfl|m
    · exact ha.1
    rcases List.mem_cons.mp m with rfl|m
    · exact hc.1
    exact (fresh w m).1)
  simp at cap

#print axioms noSwap
end TreeThree.SecondMin
end
