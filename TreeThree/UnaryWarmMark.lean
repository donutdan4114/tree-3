import TreeThree.UnaryWarmBase

/-! Mark each arm after the opening by its unique test. The sum
of the three marks must be preserved by a comparison. -/
noncomputable section
namespace TreeThree.UnaryWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip tipIn child up upIn bush bushSize upSize tipSize project align)
open StarWarm (A B J X opening graft price smallNo noSmall high mapped more leaves)
open QuadPhase (Trio cost Play Match)
open UnaryCube (Good)
variable {k i j n s : Nat} {T U V W : Tree 1} {x y : Trio}

def Quiet (k : Nat) (T : Tree 1) := ¬ E (B k) T ∧ ¬ E (J k) T

theorem Quiet.low (h : ¬ E (A k) T) : Quiet k T :=
  ⟨fun e => h (ProfileTrees.law.trans (StarWarm.fitsA k) e),
   fun e => h (ProfileTrees.law.trans (high _ _) e)⟩

theorem quietA (k) : Quiet k (A k) :=
  ⟨noSmall (by rw [aSize,bSize]; omega),noSmall (by rw [aSize,jSize]; omega)⟩

theorem quietNode {f : Fin n → Tree 1} (lt : n < k+1)
    (ok : ∀ i, Quiet k (f i)) : Quiet k (node f) := by
  constructor
  · intro e
    rcases project e with ⟨p,inj,_⟩|⟨i,h⟩
    · have a := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    exact (ok i).1 h
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨i,h⟩
  · have a := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact (ok i).2 h

theorem Quiet.graft (ok : Quiet k T) (lt : n+1 < k+1) : Quiet k (StarWarm.graft n T) := by
  apply quietNode lt
  intro i
  cases i using Fin.cases with
  | zero => exact ok
  | succ _ => exact Quiet.low (smallNo (by change tip.n < k+1+1; rw [tipSize]; omega))

theorem Quiet.up (ok : Quiet k T) (hk : 6 ≤ k) : Quiet k (RayShape.up T) :=
  quietNode (by omega) fun _ => ok

theorem quietZ (hk : 6 ≤ k) (miss : ¬ E (A k) V) : Quiet k (Z k V) := by
  apply quietNode (by omega)
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact quietA _
  · exact Quiet.low miss
  exact Quiet.low (smallNo (by change tip.n < k+1+1; rw [tipSize]; omega))

inductive Mark (k : Nat) (T : Tree 1) : Nat → Prop
  | upper (a : E (B k) T) (b : ¬ E (J k) T) (d : ¬ E (D k) T) : Mark k T 4
  | long (a : ¬ E (B k) T) (b : E (J k) T) (d : ¬ E (D k) T) : Mark k T 1
  | fork (q : Quiet k T) (d : E (D k) T) : Mark k T 0

theorem markB (hk : 6 ≤ k) : Mark k (B k) 4 := by
  have no : ¬ E (B k) (J k) :=
    StarWarm.noLarger (smallNo (by rw [RayShape.chainSize]; omega))
  exact .upper (ProfileTrees.law.refl _)
    (fun e => no (TrioNext.reverse e ((jSize k).trans (bSize k).symm)))
    (noSmall (by rw [bSize,dSize]; omega))

theorem markJ (hk : 6 ≤ k) : Mark k (J k) 1 :=
  .long (StarWarm.noLarger (smallNo (by rw [RayShape.chainSize]; omega)))
    (ProfileTrees.law.refl _) (noSmall (by rw [jSize,dSize]; omega))

theorem markD (hk : 6 ≤ k) : Mark k (D k) 0 :=
  .fork ((quietA k).graft (by omega)) (ProfileTrees.law.refl _)

theorem markR (hk : 6 ≤ k) : Mark k (R k) 0 :=
  .fork (((quietA k).graft (by omega)).up hk) (dr k)

theorem markP (hk : 6 ≤ k) : Mark k (P k) 0 :=
  .fork (((quietA k).up hk).graft (by omega)) (dp k)

theorem markQ (hk : 6 ≤ k) : Mark k (Q k) 0 :=
  .fork ((quietA k).graft (by omega)) (dq k)

theorem markZ (hk : 6 ≤ k) (miss : ¬ E (A k) V) : Mark k (Z k V) 0 :=
  .fork (quietZ hk miss) (dz _ _)

theorem Mark.same (a : Mark k T i) (b : Mark k U j) (e : E T U) : i = j := by
  cases a with
  | upper h _ _ =>
    cases b with
    | upper => rfl
    | long g _ _ => exact (g (ProfileTrees.law.trans h e)).elim
    | fork q _ => exact (q.1 (ProfileTrees.law.trans h e)).elim
  | long _ h _ =>
    cases b with
    | upper _ g _ => exact (g (ProfileTrees.law.trans h e)).elim
    | long => rfl
    | fork q _ => exact (q.2 (ProfileTrees.law.trans h e)).elim
  | fork _ h =>
    cases b with
    | upper _ _ g | long _ _ g => exact (g (ProfileTrees.law.trans h e)).elim
    | fork => rfl

theorem Mark.high (a : Mark k T i) : E (A k) T := by
  cases a with
  | upper h _ _ => exact ProfileTrees.law.trans (StarWarm.fitsA k) h
  | long _ h _ => exact ProfileTrees.law.trans (StarWarm.high _ _) h
  | fork _ h => exact ProfileTrees.law.trans (ad k) h

theorem Mark.hit (a : Mark k T i) :
    E (B k) T ∨ E (J k) T ∨ E (D k) T := by
  cases a with
  | upper h _ _ => exact .inl h
  | long _ h _ => exact .inr (.inl h)
  | fork _ h => exact .inr (.inr h)

def Tally (k : Nat) (x : Trio) (n : Nat) :=
    ∃ f : Fin 3 → Nat, (∀ i, Mark k (x i) (f i)) ∧ (∑ i, f i) = n

theorem tally (a : Mark k T i) (b : Mark k U j) (c : Mark k V n) :
    Tally k ![T,U,V] (i+j+n) := by
  refine ⟨![i,j,n],?_,?_⟩
  · intro l
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  simp [Fin.sum_univ_succ,Nat.add_assoc]

theorem Tally.good (h : Tally k x n) : Good k x := by
  obtain ⟨f,a,_⟩ := h
  exact ⟨fun i => (a i).high,.inr (fun i => (a i).hit)⟩

theorem Tally.same (h : Tally k x i) (g : Tally k y j) (e : Match x y) : i = j := by
  obtain ⟨f,a,rfl⟩ := h
  obtain ⟨u,b,rfl⟩ := g
  obtain ⟨p,inj,v⟩ := e
  let q := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  have eq : f = fun i => u (q i) := funext fun i => (a i).same (b _) (v i)
  rw [eq,Equiv.sum_comp]

theorem Tally.start (h : Tally k x n) (small : n < 8) : ¬ Match (opening k) x := by
  obtain ⟨f,a,rfl⟩ := h
  have tag (i) (e : E (B k) (x i)) : f i = 4 := by
    have aux {T : Tree 1} {j : Nat} (h : Mark k T j) (g : E (B k) T) : j = 4 := by
      cases h with
      | upper => rfl
      | long m _ _ => exact (m g).elim
      | fork q _ => exact (q.1 g).elim
    exact aux (a i) e
  rintro ⟨p,inj,v⟩
  let q := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  have first : f (q 1) = 4 := tag _ (v 1)
  have next : f (q 2) = 4 := tag _ (v 2)
  rw [←Equiv.sum_comp q f] at small
  simp [Fin.sum_univ_succ,first,next] at small

#print axioms Tally.good
#print axioms Tally.same
#print axioms Tally.start
end TreeThree.UnaryWarm
end
