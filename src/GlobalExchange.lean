import StandardMaximum
import Exchange
namespace GlobalExchange
open TreeResearch StandardTree

noncomputable def peak {q : Nat} (t : Nat) (A : Tree q → Prop) := (attained q t A).choose

theorem peakSpec {q : Nat} (t : Nat) (A : Tree q → Prop) :
    (∃ xs, TreeLegal t xs ∧ Permit A xs ∧ xs.length=peak t A) ∧
    ∀ xs, TreeLegal t xs → Permit A xs → xs.length≤peak t A :=
  (attained q t A).choose_spec

theorem splitLegal {α : Type} {R : α → α → Prop} {w : α → Nat} {xs ys : List α} {t : Nat}
    (good : Legal R w t (xs++ys)) :
    Legal R w t xs ∧ Legal R w (t+xs.length) ys ∧ ∀ x∈xs, ∀ y∈ys, ¬R x y := by
  induction xs generalizing t with
  | nil => exact ⟨trivial,good,by simp⟩
  | cons x xs ih =>
    obtain ⟨le,ok,cross⟩ := ih good.2.2
    refine ⟨⟨good.1,fun y hy => good.2.1 _ (List.mem_append_left _ hy),le⟩,
      by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok,?_⟩
    intro z hz y hy
    rcases List.mem_cons.mp hz with rfl|mem
    · exact good.2.1 y (List.mem_append_right _ hy)
    · exact cross z mem y hy

theorem splitAt {α : Type} (P : α → Prop) (xs : List α) :
    ∃ pre tail, xs=pre++tail ∧ (∀ z∈pre, ¬P z) ∧
       (tail=[] ∨ ∃ y rest, tail=y::rest ∧ P y) := by
  classical
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons x xs ih =>
    by_cases hx : P x
    · exact ⟨[],x::xs,rfl,by simp,Or.inr ⟨x,xs,rfl,hx⟩⟩
    · obtain ⟨pre,tail,eq,all,kind⟩ := ih
      exact ⟨x::pre,tail,by rw [eq]; rfl,by
        intro y hy; rcases List.mem_cons.mp hy with rfl | mem
        · exact hx
        · exact all y mem,kind⟩

def Outside (A I : Tree q → Prop) (x : Tree q) := A x ∧ ¬I x
def Inside (A I : Tree q → Prop) (x : Tree q) := A x ∧ I x

/-- This condition concerns the suffix of an arbitrary optimum at its actual first
hit. The original outside-only prefix may contain moves too large at the initial turn. -/
def Affordable {q : Nat} (t : Nat) (A I : Tree q → Prop) :=
  ∀ (pre : List (Tree q)) (y : Tree q) (rest : List (Tree q)),
    TreeLegal t (pre++y::rest) → Permit A (pre++y::rest) →
    (pre++y::rest).length=peak t A → (∀ x∈pre, ¬I x) → I y →
    ∀ x∈rest, ¬I x → x.n≤t+pre.length

/-- A single affordable history is bounded by the separated maxima, even
when another history of the very same game has an oversized outsider. -/
theorem affordableHistory {q t : Nat} (A I : Tree q → Prop)
    (ideal : ∀ x y : Tree q, Nonempty (Embedding x y) → I y → I x)
    (pre tail : List (Tree q)) (play : TreeLegal t (pre++tail)) (perm : Permit A (pre++tail))
    (out : ∀ x∈pre, ¬I x) (cheap : ∀ x∈tail, ¬I x → x.n≤t+pre.length) :
    (pre++tail).length≤peak t (Outside A I)+peak (t+peak t (Outside A I)) (Inside A I) := by
  classical
  let o := peak t (Outside A I)
  let v := peak (t+o) (Inside A I)
  change _≤o+v
  obtain ⟨prefixOk,after,cross⟩ := splitLegal play
  let test (x : Tree q) := decide (I x)
  let evacuated := tail.filter (fun x => !(test x))
  let kept := tail.filter test
  have fits : ∀ x∈tail, test x=false → x.n≤t+pre.length :=
    fun x hx neg => cheap x hx (by simpa [test] using neg)
  have sorted := DecimalExchange.moveOutsidersFirst
    (R:=fun x y : Tree q => Nonempty (Embedding x y)) (cost:=Tree.n) test
    (fun x y e h => by simpa [test] using ideal x y e (of_decide_eq_true h)) after fits
  obtain ⟨evOk,keepOk,_⟩ := splitLegal (xs:=evacuated) (ys:=kept) sorted.1
  have outLegal : TreeLegal t (pre++evacuated) :=
    DecimalExchange.join prefixOk evOk (fun x hx y hy => cross x hx y (List.mem_filter.mp hy).1)
  have bound : (pre++evacuated).length≤o := (peakSpec t (Outside A I)).2 _ outLegal (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact ⟨perm x (List.mem_append_left _ a),out x a⟩
    · have both := List.mem_filter.mp b
      exact ⟨perm x (List.mem_append_right _ both.1),by simpa [test] using both.2⟩)
  have legalIn : TreeLegal (t+o) kept := relax keepOk (by simp at bound; omega)
  have boundIn : kept.length≤v := (peakSpec _ (Inside A I)).2 _ legalIn (by
    intro x hx
    have both := List.mem_filter.mp hx
    exact ⟨perm x (List.mem_append_right _ both.1),of_decide_eq_true both.2⟩)
  have len : evacuated.length+kept.length=tail.length := by simpa using sorted.2
  simp only [List.length_append] at bound ⊢
  omega

theorem factor {q t : Nat} (A I : Tree q → Prop)
    (ideal : ∀ x y : Tree q, Nonempty (Embedding x y) → I y → I x)
    (afford : Affordable t A I) :
    peak t A=peak t (Outside A I)+peak (t+peak t (Outside A I)) (Inside A I) := by
  classical
  let o := peak t (Outside A I)
  let v := peak (t+o) (Inside A I)
  change peak t A=o+v
  apply Nat.le_antisymm
  · obtain ⟨xs,play,perm,maximal⟩ := (peakSpec t A).1
    obtain ⟨pre,tail,eq,out,kind⟩ := splitAt I xs
    subst xs
    rw [←maximal]
    apply affordableHistory A I ideal pre tail play perm out
    intro x hx ni
    rcases kind with rfl|⟨y,rest,rfl,iy⟩
    · contradiction
    · rcases List.mem_cons.mp hx with rfl|mem
      · exact (ni iy).elim
      · exact afford pre y rest play perm maximal out iy x mem ni
  · obtain ⟨pre,lp,ap,hp⟩ := (peakSpec t (Outside A I)).1
    obtain ⟨tail,lt,at_,ht⟩ := (peakSpec (t+o) (Inside A I)).1
    have play : TreeLegal t (pre++tail) := DecimalExchange.join lp
      (by change TreeLegal (t+pre.length) tail; rw [hp]; exact lt)
      (fun x hx y hy e => (ap x hx).2 (ideal x y e (at_ y hy).2))
    have := (peakSpec t A).2 _ play (fun x hx => (List.mem_append.mp hx).elim
      (fun h => (ap x h).1) (fun h => (at_ x h).1))
    simpa [List.length_append,hp,ht] using this
#print axioms affordableHistory
#print axioms factor
end GlobalExchange
