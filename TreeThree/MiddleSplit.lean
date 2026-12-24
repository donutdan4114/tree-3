import TreeThree.MiddleOffer

/-! A proper upper arm cannot follow the first literal upper star.
The product clock can therefore be read as two successive games. -/
noncomputable section
namespace TreeThree.MiddleCut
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

theorem split (eq : k = leaves-1) (opt : Opt (Trio.initial+2) (Product k) xs) :
    ∃ pre tail, xs = pre++tail ∧ Opt (Trio.initial+2) (Strict k) pre ∧
      Opt (Trio.initial+2+pre.length) (Pairs k) tail := by
  apply TrioCutOpt.cut (H:=Raised k) (fun a b => a.map b)
    (expand (by subst k; decide : 6 ≤ k)) opt
  rintro pre y rest rfl hi miss z m mark
  have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::rest) opt
  have large := delayed eq opt ⟨(sub.2.1 _ (.head _)).1,miss⟩
  exact afford eq large hi sub miss (sub.2.1 z (.tail _ m)) mark

theorem many (eq : k = leaves-1) (opt : Opt (Trio.initial+2) (Strict k) xs) :
    2^(1000*Trio.initial) ≤ xs.length := by
  obtain ⟨ws,a,l,h⟩ := warm eq
  exact l.trans (opt.2.2 ws a h)

theorem stages (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::xs)) :
    ∃ pre pairs tail, xs = pre++pairs++tail ∧
      Opt (Trio.initial+2) (Strict k) pre ∧
      Opt (Trio.initial+2+pre.length) (Pairs k) pairs ∧
      Opt (Trio.initial+2+pre.length+pairs.length) (Later k) tail ∧
      2^(1000*Trio.initial) ≤ pre.length := by
  obtain ⟨ps,tail,g,a,b,_⟩ := MarkedCut.stages eq opt
  obtain ⟨pre,pairs,rfl,h,l⟩ := split eq a
  rw [List.length_append,←Nat.add_assoc] at b
  exact ⟨pre,pairs,tail,g,h,l,b,many eq h⟩

#print axioms split
#print axioms many
#print axioms stages
end TreeThree.MiddleCut
end
