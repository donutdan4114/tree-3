import TreeThree.FifthFull
import TreeThree.LadderDelay

/-! Through a tower-sized initial interval every tree contains the other
fourth pattern. Every inexpensive alternative must still occur afterwards. -/
namespace TreeThree.Fifth
open TreeResearch GlobalExchange
open Small (Bi E hit)
open DGoal (Eligible Safe F L)
open Phase (Best Divided)
open MultiOrder (Only paint)
open OpeningHC (D)
open FriedmanOrderBridge (TREE)
open Ladder (horizon)

variable {p q X : Bi} {pre tail xs : List Bi}

theorem span : SafeBound.prior + 6 < horizon :=
  (Nat.add_lt_add_right Ladder.enough 6).trans (Spine.taller _)

theorem length {p : Bi} (which : p = F ∨ p = L) (opt : Best 5 (Eligible p) xs) :
    horizon ≤ xs.length := by
  let n := peak 10 Safe
  have lo : 12 ≤ n := by have := SafeBoost.priorSize; have := Ladder.enough; unfold n; omega
  have h := Ladder.available lo (rfl : horizon = Spine.twos (n+6))
  have f : Ladder.credit n ≤ peak 10 T5Wide.Open := SafeCredit.extend (t:=9) (Nat.le_refl _)
  have cap := T5Wide.wide f
  have l : xs.length = DFour.residual p := opt.2.2
  have a : horizon < 2^horizon := Nat.lt_two_pow_self
  have b : 2^horizon < 2^(2^horizon) := Nat.lt_two_pow_self
  have c : 2^(2^horizon) < 2^(2^(2^horizon)) := Nat.lt_two_pow_self
  rcases which with rfl|rfl <;> omega

theorem occurs (side : link p q)
    (opt : Best 5 (Eligible p) (pre ++ X :: tail)) (time : 5+pre.length ≤ horizon) :
    E q X := by
  by_contra no
  have out := Ladder.delayed (side.imp And.left And.left) opt time
  have ax := opt.2.1 X (List.mem_append_right pre (.head _))
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact out ⟨ax,no⟩
  exact out ⟨⟨ax.1,no⟩,ax.2⟩

theorem bigger (side : link p q)
    (opt : Best 5 (Eligible p) (pre ++ X :: tail)) (time : 5+pre.length < horizon) :
    4 < X.n := by
  have e := occurs side opt time.le
  have sz : q.n = 4 := by rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  have le := ProfileTrees.mono e
  by_contra short
  have back := DUnique.reverse e (by omega)
  have len := length (side.imp And.left And.left) opt
  cases tail with
  | nil =>
    rw [List.length_append,List.length_cons,List.length_nil] at len
    omega
  | cons Y ys =>
    have l2 : Best 5 (Eligible p) ((pre ++ [X]) ++ Y :: ys) := by simpa using opt
    have t2 : 5+(pre++[X]).length ≤ horizon := by simp; omega
    exact (splitLegal opt.1).2.1.2.1 Y (.head _)
      (ProfileTrees.law.trans back (occurs side l2 t2))

theorem late (side : link p q) (opt : Best 5 (Eligible p) xs)
    (ok : Eligible p X) (small : X.n ≤ 4) :
    Profile.Present E (xs.drop (horizon-5)) X := by
  obtain ⟨Y,m,e,f⟩ := MustPlay.initial opt ok (small.trans (by decide))
  refine ⟨Y,?_,e,f⟩
  have eq := List.take_append_drop (horizon-5) xs
  rw [←eq] at m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨u,v,uv⟩ := List.mem_iff_append.mp a
    have lim := List.length_take_le (horizon-5) xs
    rw [uv,List.length_append,List.length_cons] at lim
    rw [uv,List.append_assoc,List.cons_append] at eq
    have big := bigger side (pre:=u) (X:=Y) (tail:=v ++ xs.drop (horizon-5))
      (by rw [eq]; exact opt) (by omega)
    exact (Nat.not_le.mpr big ((ProfileTrees.mono f).trans small)).elim
  exact a

theorem other (side : link p q) (opt : Best 5 (Eligible p) xs) :
    Profile.Present E (xs.drop (horizon-5)) q := by
  apply late side opt
  · have a : ¬ E F L := by
      have h : Alphabet.fits F L = false := by decide +kernel
      exact fun z => Bool.false_ne_true (h.symm.trans (Alphabet.fits_iff.mpr z))
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(DFour.valid DGoal.memberL).2,a⟩
    exact ⟨(DFour.valid DGoal.memberF).2,fun z => a (DUnique.reverse z rfl)⟩
  rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact Nat.le_refl _

def LongStart (us : List Bi) :=
  ∃ x y z p q xs, us = x::y::z::xs ∧ link p q ∧ E z p ∧ E p z ∧
    horizon ≤ xs.length ∧
    (∀ pre X tail, xs = pre ++ X::tail → 5+pre.length ≤ horizon → E q X) ∧
    (∀ pre X tail, xs = pre ++ X::tail → 5+pre.length < horizon → 4 < X.n) ∧
    Profile.Present E (xs.drop (horizon-5)) q ∧
    ∀ T, Eligible p T → T.n ≤ 4 → Profile.Present E (xs.drop (horizon-5)) T

theorem longStart (h : Forced.Starts xs) (best : Best 2 hit xs) : LongStart xs := by
  obtain ⟨x,y,z,ys,p,rfl,hx,hy,hp,_,hz⟩ := h
  have game := fromFour best hx hy hz
  have side : ∃ q, link p q := hp.elim (fun a => ⟨_,.inl ⟨a,rfl⟩⟩) (fun b => ⟨_,.inr ⟨b,rfl⟩⟩)
  obtain ⟨q,k⟩ := side
  refine ⟨x,y,z,p,q,ys,rfl,k,hz.1,hz.2,length hp game,?_,?_,other k game,fun _ => late k game⟩
  · rintro pre X tail rfl time
    exact occurs k game time
  rintro pre X tail rfl time
  exact bigger k game time

theorem delayThree {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2) (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Starts p ∧ LongStart p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,h,start,div⟩ := Phase.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,h,forced start div.1,longStart start div.1,div⟩

#print axioms occurs
#print axioms bigger
#print axioms late
#print axioms delayThree
end TreeThree.Fifth
