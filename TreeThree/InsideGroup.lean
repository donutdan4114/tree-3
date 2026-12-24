import TreeThree.InsideBase

/-! If the stem above the least middle is missing, the least middle
can only enter at the root. Partition its children into two groups
and mark each group by adding a copy of the least middle. -/
noncomputable section
namespace TreeThree.InsideGroup
open TreeResearch Inside
open ProfileTrees (E)
open RayShape (node project child align)
open GuardPair (fork forkSize)
open StarWarm (B J)
open PairStart (Big dd)
variable {n a b : Nat} {T V : Tree 1}

private def Valid (n : Nat) (T : Tree 1) (f : Fin (n+2) → Tree 1) :=
  E T (node f) ∧ E (node f) T ∧ ∀ i, ¬ E (J (n+1)) (f i) ∧ ¬ E (B (n+1)) (f i)

private theorem decompose (h : Big (n+1) T) (ban : ¬ E (dd (n+1)) T) :
    ∃ f, Valid n T f := by
  obtain ⟨d,f,l,r,_⟩ := RayShape.split T
  have miss (i) (e : E (J (n+1)) (f i)) : False := by
    apply ban
    apply ProfileTrees.law.trans _ r
    exact align (fun _ => i) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)
  rcases project (ProfileTrees.law.trans h.1.1 l) with ⟨p,inj,_⟩|⟨i,m⟩
  · have lo : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have eq : d = n+2 := by
      by_contra bad
      exact h.1.2 (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)
    subst d
    exact ⟨f,l,r,fun i => ⟨miss i, fun e => h.1.2
      (ProfileTrees.law.trans e (ProfileTrees.law.trans (child f i) r))⟩⟩
  exact (miss i m).elim

private def packet (n : Nat) (f : Fin a → Tree 1) := node (Fin.cons (J (n+1)) f)

private theorem packetClear {f : Fin a → Tree 1} (hn : 5 ≤ n) (ha : a+1 < n+2)
    (h : ∀ i, ¬ E (J (n+1)) (f i) ∧ ¬ E (B (n+1)) (f i)) :
    Clear n (packet n f) := by
  apply Clear.node ha
  intro i
  cases i using Fin.cases with
  | zero => exact Clear.least hn
  | succ i => simpa using Clear.small (h i).1 (h i).2

private theorem packetSize (n : Nat) (f : Fin a → Tree 1) :
    (packet n f).n = 1 + ((n+4) + ∑ i, (f i).n) := by
  rw [packet, RayShape.total, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, UnaryWarm.jSize]

private theorem reject {f : Fin a → Tree 1} {g : Fin b → Tree 1}
    (miss : ∀ i, ¬ E (J (n+1)) (g i)) (j : Fin (b+1)) :
    ¬ E (packet n f) ((Fin.cons (J (n+1)) g : Fin (b+1) → Tree 1) j) := by
  intro e
  cases j using Fin.cases with
  | zero => exact StarWarm.noSmall (RayShape.smaller (Fin.cons (J (n+1)) f) 0) e
  | succ j =>
    rw [Fin.cons_succ] at e
    exact miss j (ProfileTrees.law.trans (child (Fin.cons (J (n+1)) f) 0) e)

/-- Only the added marker can receive a marker. Its slot is occupied,
so the comparison restricts to an injection between the old children. -/
private theorem recover {f : Fin a → Tree 1} {g : Fin b → Tree 1}
    (miss : ∀ i, ¬ E (J (n+1)) (g i)) (e : E (packet n f) (packet n g)) :
    ∃ p : Fin a → Fin b, Function.Injective p ∧ ∀ i, E (f i) (g (p i)) := by
  rcases project e with ⟨p,inj,h⟩|⟨j,m⟩
  · have fix : p 0 = 0 := by
      have z := h 0
      cases eq : p 0 using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [eq,Fin.cons_succ] at z
        exact (miss j z).elim
    have ne (i : Fin a) : p i.succ ≠ 0 :=
      fun u => Fin.succ_ne_zero _ (inj (u.trans fix.symm))
    let q (i : Fin a) := (p i.succ).pred (ne i)
    have eq (i) : (q i).succ = p i.succ := Fin.succ_pred ..
    refine ⟨q,?_,?_⟩
    · intro i j u
      apply Fin.succ_injective
      exact inj ((eq i).symm.trans ((congrArg Fin.succ u).trans (eq j)))
    intro i
    have v := h i.succ
    rw [←eq i,Fin.cons_succ,Fin.cons_succ] at v
    exact v
  exact (reject miss j m).elim

private def front (f : Fin (n+2) → Tree 1) (i : Fin n) := f (i.castAdd 2)
private def rear (f : Fin (n+2) → Tree 1) (i : Fin 2) := f (i.natAdd n)

private def code (f : Fin (n+2) → Tree 1) :=
  fork (packet n (front f)) (packet n (rear f))

private theorem noDive {f : Fin (n+2) → Tree 1} {g : Fin b → Tree 1}
    (miss : ∀ i, ¬ E (J (n+1)) (g i)) : ¬ E (code f) (packet n g) := by
  intro e
  rcases project e with ⟨p,_,h⟩|⟨j,m⟩
  · exact reject (f:=front f) miss (p 0) (h 0)
  exact reject (f:=front f) miss j (ProfileTrees.law.trans (GuardPair.left _ _) m)

private theorem codeSize (f : Fin (n+2) → Tree 1) :
    (code f).n = (node f).n + 2*(n+4) + 2 := by
  rw [code,forkSize,packetSize,packetSize,RayShape.total,Fin.sum_univ_add]
  unfold front rear
  omega

private theorem codeClear {f : Fin (n+2) → Tree 1}
    (hn : 5 ≤ n) (h : Valid n T f) : Clear n (code f) := by
  apply Clear.node (by omega)
  intro i
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact packetClear (f:=front f) hn (by omega) (fun j => h.2.2 (j.castAdd 2))
  exact packetClear (f:=rear f) hn (by omega) (fun j => h.2.2 (j.natAdd n))

/-- Match the two packets separately, since the larger group cannot fit
into the smaller group. Combine their injections on disjoint index sets. -/
private theorem reflect {f g : Fin (n+2) → Tree 1}
    (hn : 5 ≤ n) (h : Valid n V g) (e : E (code f) (code g)) :
    E (node f) (node g) := by
  have a (i : Fin n) : ¬ E (J (n+1)) (front g i) := (h.2.2 _).1
  have b (i : Fin 2) : ¬ E (J (n+1)) (rear g i) := (h.2.2 _).1
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases project e with ⟨r,inj,m⟩|⟨i,dive⟩
  · have l := m 0
    have v := m 1
    have fix : r 0 = 0 := by
      rcases two (r 0) with z|z
      · exact z
      rw [z] at l
      obtain ⟨p,ip,_⟩ := recover (f:=front f) b l
      have le : n ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @ip _ _)
      omega
    have other : r 1 = 1 := (two _).resolve_left (fun z =>
      (by decide : (1:Fin 2) ≠ 0) (inj (z.trans fix.symm)))
    rw [fix] at l
    rw [other] at v
    obtain ⟨p,ip,hp⟩ := recover (f:=front f) a l
    obtain ⟨q,iq,hq⟩ := recover (f:=rear f) b v
    apply align (Fin.addCases (fun i => (p i).castAdd 2) (fun j => (q j).natAdd n))
    · intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [Fin.addCases_left,Fin.addCases_right] <;> intro eq
      · exact congrArg _ (ip ((Fin.castAdd_injective n 2) eq))
      · have u := congrArg Fin.val eq
        change (p _).val = n + _ at u
        omega
      · have u := congrArg Fin.val eq
        change n + _ = (p _).val at u
        omega
      exact congrArg _ (iq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))))
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.addCases_left]; exact hp i
    | right i => rw [Fin.addCases_right]; exact hq i
  rcases two i with rfl|rfl
  · exact (noDive a dive).elim
  exact (noDive b dive).elim

/-- A uniform order-reflecting code on the strict middles that omit
the unary extension of the least middle. -/
theorem compile {n : Nat} (hn : 5 ≤ n) : Inside.Coding n (PairStart.dd (n+1)) := by
  have pick (T : Tree 1) : ∃ f, Big (n+1) T → ¬ E (dd (n+1)) T → Valid n T f := by
    by_cases h : Big (n+1) T ∧ ¬ E (dd (n+1)) T
    · obtain ⟨f,r⟩ := decompose h.1 h.2
      exact ⟨f,fun _ _ => r⟩
    exact ⟨fun _ => T,fun u v => (h ⟨u,v⟩).elim⟩
  choose f hf using pick
  refine ⟨fun T => code (f T),?_,?_⟩
  · intro T t ban
    have v := hf T t ban
    refine ⟨codeClear hn v,?_⟩
    have := ProfileTrees.mono v.2.1
    have := t.2
    rw [codeSize]
    omega
  intro T V t u v w e
  have r := hf V v w
  exact ProfileTrees.law.trans (hf T t u).1
    (ProfileTrees.law.trans (reflect hn r e) r.2.1)

#print axioms compile
end TreeThree.InsideGroup
end
