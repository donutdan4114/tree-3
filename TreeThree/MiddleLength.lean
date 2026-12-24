import TreeThree.MiddleFree
import TreeThree.MiddleSingle

/-! Three successive optimal games replace the whole product.
The last one has a single variable tree of bounded degree. -/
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

open MiddleSingle (Large Single)

theorem enough (eq : k = leaves-1) (h : 2^(1000*Trio.initial) ≤ s) :
    5*(k+3)+5 ≤ Trio.initial+2+s := by
  have l := Nat.lt_two_pow_self (n:=1000*Trio.initial)
  have : 5*(k+3)+5 ≤ 1000*Trio.initial := by subst k; decide
  omega

theorem parts (eq : k = leaves-1) (opt : Opt (Trio.initial+2) (Product k) xs) :
    ∃ pre pairs tail, xs = pre++(pairs++tail) ∧
      Opt (Trio.initial+2) (Strict k) pre ∧
      Opt (Trio.initial+2+pre.length) (Large k) pairs ∧
      Opt (Trio.initial+2+pre.length+pairs.length) (Single k) tail ∧
      2^(1000*Trio.initial) ≤ pre.length := by
  obtain ⟨pre,rest,rfl,a,b⟩ := split eq opt
  have len := many eq a
  obtain ⟨pairs,tail,rfl,c,d⟩ :=
    MiddleSingle.split (by subst k; decide : 6 ≤ k) (enough eq len) b
  exact ⟨_,_,_,rfl,a,c,d,len⟩

theorem endpoint (eq : k = leaves-1)
    (opt : Opt Trio.initial Three (x::y::(pre++xs))) (h : Opt (Trio.initial+2) (Strict k) pre) :
    ∃ u ls v, pre = u::(ls++[v]) ∧ Both u (start k) ∧ Both v (stop k) := by
  cases pre with
  | nil =>
    have l := many eq h
    exact (Nat.not_le_of_lt (by rw [List.length_nil]; exact Nat.two_pow_pos _) l).elim
  | cons z zs =>
    have a := DoubleStar.third eq (z:=z) (xs:=zs++xs) opt
    obtain ⟨ls,v,e,l⟩ := last eq h a
    exact ⟨z,ls,v,by rw [e],a,l⟩

theorem factor (eq : k = leaves-1) {n : Nat}
    (m : Trio.Maximum (Product k) (Trio.initial+2) n) :
    ∃ a b, Trio.Maximum (Strict k) (Trio.initial+2) a ∧
      Trio.Maximum (Large k) (Trio.initial+2+a) b ∧ 2^(1000*Trio.initial) ≤ a ∧
      n = a+b+peak (Trio.initial+2+a+b-2*(k+3)) (mid k) := by
  obtain ⟨xs,p,ok,rfl⟩ := m.1
  obtain ⟨pre,pairs,tail,rfl,h,l,r,len⟩ := parts eq (TrioNext.ofMaximum m p ok rfl)
  refine ⟨_,_,⟨⟨_,h.1,h.2.1,rfl⟩,h.2.2⟩,⟨⟨_,l.1,l.2.1,rfl⟩,l.2.2⟩,len,?_⟩
  rw [List.length_append,List.length_append,MiddleSingle.length (by subst k; decide : 6 ≤ k) r]
  omega

theorem length (eq : k = leaves-1) :
    ∃ a b c n, Trio.Maximum (Strict k) (Trio.initial+2) a ∧
      Trio.Maximum (Large k) (Trio.initial+2+a) b ∧
      c = peak (Trio.initial+2+a+b-2*(k+3)) (mid k) ∧
      Trio.Maximum (Later k) (Trio.initial+2+(a+b+c)) n ∧ 2^(1000*Trio.initial) ≤ a ∧
      TrioMore.triple Trio.initial = 2+(a+b+c)+n := by
  obtain ⟨m,n,p,l,_,e⟩ := MarkedCut.length eq
  obtain ⟨a,b,h,t,d,rfl⟩ := factor eq p
  exact ⟨_,_,_,_,h,t,rfl,l,d,e⟩

#print axioms enough
#print axioms parts
#print axioms endpoint
#print axioms factor
#print axioms length
end TreeThree.MiddleCut
end
