import TreeThree.T5ShortFront

/-! A strict loss at turn five in either fourth-move game. Replacing
G(z) by five preliminary moves makes four extra vertices available for
each later term. No classification of pure payloads is required. -/
namespace TreeThree.T5Short
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E)
open DModel (view raw)
open DGoal (F L Eligible)
open T5 (Setup)
open EJPrelude (M blocker)

noncomputable def cost (p : Small.Bi) (z : Bi) := peak 6 (allowed p z)
noncomputable def code (z : Bi) (T : Small.Bi) := real (body z (view T))

variable {p q S T : Small.Bi} {a w y : Bi}

theorem reflect (s : Setup p q a (unary B w) y) (rev : E p (real (unary B a)))
    (h : allowed p (unary B w) S) (k : allowed p (unary B w) T)
    (cmp : E (code (unary B w) S) (code (unary B w) T)) : E S T := by
  have native := recover s (input rev h) (input rev k) ((NativeBranches.exact ..).mpr cmp)
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp native
  obtain ⟨f⟩ := (DModel.original h.1.1).1
  obtain ⟨g⟩ := (DModel.original k.1.1).2
  exact ⟨g.comp (e.comp f)⟩

theorem replay (s : Setup p q a (unary B w) y) (rev : E p (real (unary B a)))
    {t : Nat} {xs : List Small.Bi} (lo : 2 ≤ t) (ok : TreeLegal t xs)
    (all : ∀ T ∈ xs, allowed p (unary B w) T) :
    TreeLegal (t+4) (xs.map (code (unary B w))) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have first := all T (.head _)
    have post : ∀ U ∈ xs, allowed p (unary B w) U := fun U h => all U (.tail _ h)
    refine ⟨fee s (view T) t lo (by rw [DModel.size first.1.1]; exact ok.1),?_,
      ih (t:=t+1) (by omega) ok.2.2 post⟩
    intro U h cmp
    obtain ⟨V,m,rfl⟩ := List.mem_map.mp h
    exact ok.2.1 _ m (reflect s rev first (post _ m) cmp)

theorem gain (s : Setup p q a (unary B w) y) (rev : E p (real (unary B a))) :
    5 + cost p (unary B w) ≤ DFour.residual p := by
  let z := unary B w
  let pre := (front z y).map real
  have before : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (play s)
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 6 (allowed p z)).1
  have post : TreeLegal (5+pre.length) (xs.map (code z)) :=
    replay s rev (by decide : 2 ≤ 6) ok all
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp n
    exact separate s (input rev (all T k)) A h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 5 (Eligible p)).2 _ joined (by
    intro X m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨U,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨g,e⟩ := frontGood s U k
      exact (T5.readyAt s g e).1
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp r
    exact eligible s (bodyHas s _) (bodyGood s (input rev (all T k))))
  rw [List.length_append,List.length_map,List.length_map,len] at cap
  exact cap

theorem chain : 5 + cost F (M 2) ≤ DFour.residual F := by
  apply gain T5.chain
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem stars : 5 + cost L blocker ≤ DFour.residual L := by
  apply gain T5.stars
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem strict : 1 + cost F (M 2) < DFour.residual F ∧
    1 + cost L blocker < DFour.residual L := by
  have a := chain
  have b := stars
  omega

#print axioms gain
#print axioms chain
#print axioms stars
#print axioms strict
end TreeThree.T5Short
