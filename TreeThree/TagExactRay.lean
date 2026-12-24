import TreeThree.TagTailOrder

/-! A surviving shape at full cost whose single large arm is a path
or star has arbitrarily long surviving extensions. The prefix cannot
impose an upper cutoff further out on this chain. -/
noncomputable section
namespace TreeThree.TagExact
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}

theorem past (ok : Play t pre) (z : Trio) (mem : z ∈ pre) :
    cost z < t+pre.length := by
  induction pre generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · have := ok.1; omega
    have := ih ok.2.2 m
    omega

def line (x : Trio) (i : Fin 3) (u : Bool) (n : Nat) :=
  put x i (RayShape.ray u (n+3))

theorem dimensions (r : Rule P b) (p : P x) (big : 4 ≤ (x i).n)
    (no : ¬ Wide 4 x) (u : Bool) (n : Nat) :
    P (line x i u n) ∧ cost (line x i u n) = b+n := by
  have l := RayShape.size u (show 1 ≤ n+3 by omega)
  have a := r.size p no big
  have c := put_cost (x:=x) (A:=RayShape.ray u (n+3)) (i:=i)
  refine ⟨?_,by unfold line; omega⟩
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨j,m,h⟩ := p
    have ne : j ≠ i := by rintro rfl; omega
    refine ⟨j,by simp [line,put,ne,m],?_⟩
    intro a na
    by_cases e : a=i
    · simp [line,put,e,l]
    simpa [line,put,e] using h a na
  intro a
  by_cases e : a=i
  · simp [line,put,e,l]
  simpa [line,put,e] using p a

theorem shift (r : Rule P b) (a : P z) (e : Match z (line x i u n)) (h : cost z ≤ b+m) :
    Match z (line x i u m) := by
  obtain ⟨g,inj,sub⟩ := e
  refine ⟨g,inj,?_⟩
  intro j
  have v := sub j
  by_cases e : g j=i
  · simp only [line,put,e,if_true] at v ⊢
    have sz := r.arm a j
    exact ProfileTrees.law.trans (RayShape.below v)
      (RayShape.mono u (z j).nonempty (by omega))
  simpa only [line,put,if_neg e] using v

theorem onto (a : E (x i) (RayShape.ray u (x i).n)) (sz : (x i).n = n+3) :
    Match x (line x i u n) := by
  refine ⟨id,Function.injective_id,?_⟩
  intro j
  by_cases e : j=i
  · subst j
    simp only [line,put,id_eq,if_true,←sz]
    exact a
  simpa [line,put,e] using ProfileTrees.law.refl (x j)

def Line (b s : Nat) (Q : Trio → Prop) (a : Nat → Trio) :=
  (∀ n, Q (a n) ∧ cost (a n) = b+n ∧ ¬ Spare s Q (a n)) ∧
  ∀ z, Q z → ¬ Spare s Q z → b ≤ cost z ∧ shape z = shape (a (cost z-b))

theorem straight (r : Rule P b) (ok : Play t pre) (allow : ∀ z ∈ pre, P z)
    (lo : b+2 ≤ k) (hi : k+2 ≤ t+pre.length) (thin : Thin k (Live P pre))
    (a : Live P pre x) (full : cost x = t+pre.length) :
    ∃ i u, Line b (t+pre.length) (Live P pre) (line x i u) := by
  let s := t+pre.length
  have no := thin.narrow r lo a (by omega)
  obtain ⟨i,u,big,e,_⟩ := classify r thin lo no a (by omega)
  have v := dimensions r a.1 big no u
  have h := r.size a.1 no big
  have sEq : b + (s-b) = t+pre.length := by dsimp [s]; omega
  have back := reverseMatch (onto e (n:=s-b) (by omega)) (full.trans (sEq.symm.trans (v _).2.symm))
  have all (n) : Live P pre (line x i u n) := by
    refine ⟨(v n).1,?_⟩
    intro z m g
    exact a.2 z m (law.trans (shift r (allow z m) g ((past ok z m).le.trans sEq.ge)) back)
  have l := lock r thin lo hi
  refine ⟨i,u,fun n => ⟨all n,(v n).2,?_⟩,?_⟩
  · intro p
    exact p.2 _ (all (s-b)) ((v _).2.trans sEq) (shift r (v n).1 (law.refl _) (p.1.le.trans sEq.ge))
  intro z p notSpare
  have min : b ≤ cost z := by have := roomTotal r p.1; omega
  have same : cost z = cost (line x i u (cost z-b)) := by rw [(v _).2]; omega
  have f : Match z (line x i u (cost z-b)) := by
    by_cases high : t+pre.length ≤ cost z
    · exact l p (all _) p high (high.trans same.le) (law.refl _) same.le
    have miss : ¬ ∀ y, Live P pre y → cost y = t+pre.length → ¬ Match z y :=
      fun h => notSpare ⟨by omega,h⟩
    push_neg at miss
    obtain ⟨y,g,c,sub⟩ := miss
    have meet := l g (all (s-b)) p c.ge ((v _).2.trans sEq).ge sub
      ((lt_of_not_ge high).le.trans ((v _).2.trans sEq).ge)
    exact shift r p.1 meet (by omega)
  exact ⟨min,shapeEq.mpr ⟨f,reverseMatch f same⟩⟩

#print axioms straight
end TreeThree.TagExact
end
