import TreeThree.TagExactCount

/-! One count and a test at the current allowance suffice.
The local test is independent of the unknown maximum. -/
noncomputable section
namespace TreeThree.TagExact
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}
open TrioMore (Pair Three pair triple)

def Full (s : Nat) (P : Trio → Prop) := ∃ x, P x ∧ cost x = s

def Solved (s b : Nat) (P : Trio → Prop) (xs : List Trio) :=
  ∃ c, Cheap s P c ∧
    (¬ Full s P → xs.length = c) ∧
    (Full s P → xs.length + s = 2*c+b+1 ∧ Ordered s b P xs ∧ xs.length % 2 = s % 2)

theorem empty (r : Rule P b) (opt : Opt s (Live P pre) xs)
    (lo : b ≤ s) (none : ¬ Full s (Live P pre)) :
    Cheap s (Live P pre) xs.length := by
  have hit := hits (pre:=pre) r.prune lo
  have small {x} (p : Live P pre x) : cost x < s := by
    by_contra! h
    obtain ⟨y,q,f,_⟩ := hit p h
    exact none ⟨y,q,f⟩
  have l : Locked s (Live P pre) := by
    intro x y z p _ _ high
    exact (not_le_of_lt (small p) high).elim
  obtain ⟨D,F,_,c,f⟩ := counted l hit opt
  refine ⟨F,?_,f⟩
  intro u
  rw [c u]
  exact ⟨fun ⟨x,⟨p,_⟩,e⟩ => ⟨x,⟨p,small p⟩,e⟩,
    fun ⟨x,⟨p,h⟩,e⟩ => ⟨x,⟨p,by omega⟩,e⟩⟩

theorem solve (r : Rule P b) (ok : Play t pre) (allow : ∀ z ∈ pre, P z)
    (opt : Opt (t+pre.length) (Live P pre) tail) (base : b ≤ t+pre.length)
    (test : Full (t+pre.length) (Live P pre) →
      ∃ k, b+2 ≤ k ∧ k+2 ≤ t+pre.length ∧ Thin k (Live P pre)) :
    Solved (t+pre.length) b (Live P pre) tail := by
  by_cases h : Full (t+pre.length) (Live P pre)
  · obtain ⟨k,lo,hi,thin⟩ := test h
    obtain ⟨x,p,c⟩ := h
    obtain ⟨i,u,ray⟩ := straight r ok allow lo hi thin p c
    obtain ⟨d,f,e⟩ := arithmetic ray base (localCount r opt lo hi thin)
    have ord := descending r thin lo hi opt (fun j h => ray.cover j (base.trans h))
    exact ⟨d,f,fun a => (a ⟨x,p,c⟩).elim,fun _ => ⟨e,ord,by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega⟩⟩
  exact ⟨_,empty r opt base h,fun _ => rfl,fun a => (h a).elim⟩

theorem localTest (r : Rule P b) (ok : Play t pre) (allow : ∀ z ∈ pre, P z)
    (opt : Opt (t+pre.length) (Live P pre) tail)
    (lo : b+2 ≤ k) (hi : k+2 ≤ t+pre.length) (thin : Thin k (Live P pre)) :
    Solved (t+pre.length) b (Live P pre) tail :=
  solve r ok allow opt (by omega) (fun _ => ⟨k,lo,hi,thin⟩)

theorem early (r : Rule P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + 2*b+2 < 2*t+3*pre.length) :
    Solved (t+pre.length) b (Live P pre) tail := by
  rw [List.length_append] at clock
  refine solve r (splitLegal opt.1).1 (fun z m => opt.2.1 z (List.mem_append_left _ m))
    opt.suffix (by omega) ?_
  rintro ⟨x,p,e⟩
  exact layer r.prune opt.suffix (by omega) p e.ge

theorem parity (r : Rule P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + 2*b+2 < 2*t+3*pre.length)
    (h : Full (t+pre.length) (Live P pre)) :
    (pre++tail).length % 2 = t % 2 := by
  obtain ⟨_,_,_,f⟩ := early r opt clock
  have := (f h).2.2
  rw [List.length_append]
  omega

theorem pairSolved (play : Play t (pre++tail)) (a : ∀ x ∈ pre++tail, Pair x)
    (len : (pre++tail).length = pair t)
    (clock : pair t + 16 < 2*t+3*pre.length) :
    Solved (t+pre.length) 7 (Live Pair pre) tail :=
  early (.inl ⟨rfl,rfl⟩) (ofMaximum (TrioMore.pairSpec t) play a len)
    (by rw [len]; exact clock)

theorem tripleSolved (play : Play t (pre++tail)) (a : ∀ x ∈ pre++tail, Three x)
    (len : (pre++tail).length = triple t)
    (clock : triple t + 20 < 2*t+3*pre.length) :
    Solved (t+pre.length) 9 (Live Three pre) tail :=
  early (.inr ⟨rfl,rfl⟩) (ofMaximum (TrioMore.tripleSpec t) play a len)
    (by rw [len]; exact clock)

theorem actual (play : Play Trio.initial (pre++tail)) (a : ∀ x ∈ pre++tail, Three x)
    (len : (pre++tail).length = triple Trio.initial)
    (clock : triple Trio.initial < 3*pre.length + 1688849860263914) :
    Solved (Trio.initial+pre.length) 9 (Live Three pre) tail :=
  tripleSolved play a len (by unfold Trio.initial at *; omega)

#print axioms empty
#print axioms solve
#print axioms localTest
#print axioms early
#print axioms parity
#print axioms pairSolved
#print axioms tripleSolved
#print axioms actual
end TreeThree.TagExact
end
