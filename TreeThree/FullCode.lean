import TreeThree.BinaryDelay

/-! Order reflection of full marker avoiders into trees of bounded arity.
The index of a complete d-ary tree counts edges on a longest path,
so the single vertex has index zero. -/
noncomputable section
namespace TreeThree.FullCode
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child smaller total tip tipIn bush)
open GuardPair (fork)
variable {d i j k m n r a b : Nat} {A B T U V X Y : Tree 1}

def full (d : Nat) : Nat → Tree 1
  | 0 => tip
  | i+1 => node (fun _ : Fin d => full d i)

theorem fullSize (d i : Nat) : (full d (i+1)).n = 1 + d*(full d i).n := by
  rw [full,total]
  simp

theorem fullIn (hd : 0 < d) (h : i ≤ j) : E (full d i) (full d j) := by
  induction j, h using Nat.le_induction with
  | base => exact ProfileTrees.law.refl _
  | succ j _ ih =>
    rw [full]
    exact ProfileTrees.law.trans ih (child (fun _ : Fin d => full d j) ⟨0,hd⟩)

theorem fullStrict (hd : 0 < d) (i : Nat) : (full d i).n < (full d (i+1)).n := by
  rw [full]
  exact smaller (fun _ : Fin d => full d i) ⟨0,hd⟩

private theorem noBush {f : Fin m → Tree 1} (bound : m ≤ d)
    (good : ∀ j, ¬ E (bush (d+1)) (f j)) : ¬ E (bush (d+1)) (node f) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,e⟩
  · have card : d+1 ≤ m := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact good j e

theorem fullDegree (d i) : ¬ E (bush (d+1)) (full d i) := by
  induction i with
  | zero =>
    intro e
    have := ProfileTrees.mono e
    simp [full] at this
  | succ i ih =>
    rw [full]
    exact noBush le_rfl (fun _ => ih)

private structure Tier (d i : Nat) (T : Tree 1) : Prop where
  has : E (full d i) T
  miss : ¬ E (full d (i+1)) T
  degree : ¬ E (bush (d+1)) T

private theorem fullTier (hd : 0 < d) (i) : Tier d i (full d i) :=
  ⟨ProfileTrees.law.refl _,fun e => not_le_of_gt (fullStrict hd i) (ProfileTrees.mono e),
    fullDegree d i⟩

private theorem Tier.raiseMiss (s : Tier d i A) (hd : 0 < d) :
    ¬ E (full d (i+1+1)) A :=
  fun e => s.miss (ProfileTrees.law.trans (fullIn hd (Nat.le_succ _)) e)

private theorem forkTier (hd : 3 ≤ d) (low : ¬ E (full d i) A)
    (small : ¬ E (bush (d+1)) A) (high : Tier d i B) :
    Tier d i (fork A B) := by
  refine ⟨ProfileTrees.law.trans high.has (GuardPair.right _ _),?_,?_⟩
  · intro e
    rw [full] at e
    rcases project e with ⟨p,inj,_⟩|⟨j,e⟩
    · have card : d ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact low (ProfileTrees.law.trans (fullIn (by omega) (Nat.le_succ _)) e)
    exact high.miss e
  · apply noBush (by omega)
    intro j
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact small
    exact high.degree

def spine (B : Tree 1) : {n : Nat} → (Fin n → Tree 1) → Tree 1
  | 0, _ => B
  | n+1, f => fork (f 0) (spine B (fun j : Fin n => f j.succ))

theorem spineSize (B : Tree 1) (f : Fin n → Tree 1) :
    (spine B f).n = B.n + ∑ j, ((f j).n+1) := by
  induction n with
  | zero => simp [spine]
  | succ n ih =>
    rw [spine,GuardPair.forkSize,ih,Fin.sum_univ_succ]
    omega

private theorem spineTier (hd : 3 ≤ d) {f : Fin n → Tree 1}
    (low : ∀ j, ¬ E (full d i) (f j)) (small : ∀ j, ¬ E (bush (d+1)) (f j)) :
    Tier d i (spine (full d i) f) := by
  induction n with
  | zero => exact fullTier (by omega) _
  | succ n ih =>
    rw [spine]
    exact forkTier hd (low 0) (small 0)
      (ih (fun j => low j.succ) (fun j => small j.succ))

private def Sub (f : Fin m → Tree 1) (g : Fin n → Tree 1) : Prop :=
  ∃ p : Fin m → Fin n, Function.Injective p ∧ ∀ j, E (f j) (g (p j))

private theorem Sub.drop {f : Fin m → Tree 1} {g : Fin (n+1) → Tree 1}
    (h : Sub f (fun j : Fin n => g j.succ)) : Sub f g := by
  obtain ⟨p,h,s⟩ := h
  exact ⟨fun j => (p j).succ,(Fin.succ_injective n).comp h,s⟩

private theorem Sub.cons {f : Fin (m+1) → Tree 1} {g : Fin (n+1) → Tree 1}
    (h : E (f 0) (g 0))
    (r : Sub (fun j : Fin m => f j.succ) (fun j : Fin n => g j.succ)) : Sub f g := by
  obtain ⟨p,inj,s⟩ := r
  refine ⟨Fin.cases 0 (fun j => (p j).succ),?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [inj.eq_iff]
    exact fun bad => (Fin.succ_ne_zero _ bad.symm).elim
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => simpa using s j

theorem spineIn (B : Tree 1) (f : Fin n → Tree 1) : E B (spine B f) := by
  induction n with
  | zero => exact ProfileTrees.law.refl _
  | succ n ih =>
    rw [spine]
    exact ProfileTrees.law.trans (ih _) (GuardPair.right _ _)

/-- A source spine can skip target positions, but the marker at its end
prevents the continuation from entering any side branch. -/
private theorem spineReflect {f : Fin m → Tree 1} {g : Fin n → Tree 1}
    (avoid : ∀ j, ¬ E B (g j)) (e : E (spine B f) (spine B g)) : Sub f g := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩
    | succ m =>
      have l := ProfileTrees.mono e
      rw [spineSize,Fin.sum_univ_succ,spine] at l
      omega
  | succ n ih =>
    cases m with
    | zero => exact ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩
    | succ m =>
      have rest (j : Fin n) := avoid j.succ
      have cont := spineIn B (fun j : Fin m => f j.succ)
      have all := spineIn B f
      rw [spine] at all
      rw [spine,spine] at e
      have two : ∀ j : Fin 2, j=0 ∨ j=1 := by decide
      rcases project e with ⟨p,inj,h⟩|⟨j,h⟩
      · have k := h 1
        have l := h 0
        rcases two (p 1) with u|u
        · rw [u] at k
          exact (avoid 0 (ProfileTrees.law.trans cont k)).elim
        have z : p 0 = 0 := (two _).resolve_right (fun q =>
          (by decide : (0:Fin 2) ≠ 1) (inj (q.trans u.symm)))
        rw [z] at l
        rw [u] at k
        exact Sub.cons l (ih rest k)
      rcases two j with rfl|rfl
      · exact (avoid 0 (ProfileTrees.law.trans all h)).elim
      apply Sub.drop
      apply ih rest
      rw [spine]
      exact h

/-- A spine match reflects an embedding of the two nodes on the sides. -/
theorem spineOrder {f : Fin m → Tree 1} {g : Fin n → Tree 1}
    (avoid : ∀ j, ¬ E B (g j)) (e : E (spine B f) (spine B g)) :
    E (node f) (node g) := by
  obtain ⟨p,inj,h⟩ := spineReflect avoid e
  exact align p inj h

private theorem Sub.append {f : Fin m → Tree 1} {g : Fin n → Tree 1}
    {u : Fin a → Tree 1} {v : Fin b → Tree 1} (s : Sub f u) (t : Sub g v) :
    E (node (Fin.append f g)) (node (Fin.append u v)) := by
  obtain ⟨p,pinj,ph⟩ := s
  obtain ⟨q,qinj,qh⟩ := t
  apply align (Fin.addCases (fun i => Fin.castAdd b (p i)) (fun j => Fin.natAdd a (q j)))
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> intro h
    · exact congrArg _ (pinj ((Fin.castAdd_injective a b) h))
    · have l := congrArg Fin.val h
      change (p _).val = a + _ at l
      omega
    · have l := congrArg Fin.val h
      change a + _ = (p _).val at l
      omega
    · have l := congrArg Fin.val h
      exact congrArg _ (qinj (Fin.ext (Nat.add_left_cancel l)))
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using ph j
    | right j => simpa using qh j

private def bank (k : Nat) (M : Tree 1) (f : Fin m → Tree 1) :=
  Fin.append f (fun _ : Fin k => M)

private def shell (S : Tree 1) (g : Fin r → Tree 1) : Tree 1 :=
  node (Fin.cons S g)

private theorem bankTier {f : Fin m → Tree 1} (hd : 0 < d)
    (good : ∀ j, Tier d i (f j)) (j : Fin (m+k)) :
    Tier d i (bank k (full d i) f j) := by
  cases j using Fin.addCases with
  | left l => simpa [bank] using good l
  | right l => simpa [bank] using fullTier hd i

private theorem shellTier {g : Fin r → Tree 1} (hd : 3 ≤ d) (slots : r+1=d)
    (low : Tier d i T) (high : ∀ j, Tier d (i+1) (g j)) :
    Tier d (i+1) (shell T g) ∧ (full d (i+1)).n < (shell T g).n := by
  let j : Fin r := ⟨0,by omega⟩
  have e := child (Fin.cons T g) j.succ
  have z := smaller (Fin.cons T g) j.succ
  rw [Fin.cons_succ] at e z
  refine ⟨⟨ProfileTrees.law.trans (high j).has e,?_,?_⟩,
    lt_of_le_of_lt (ProfileTrees.mono (high j).has) z⟩
  · intro x
    rw [full] at x
    rcases project x with ⟨p,inj,u⟩|⟨l,u⟩
    · subst d
      obtain ⟨w,eq⟩ := Finite.surjective_of_injective inj 0
      have t := u w
      rw [eq,Fin.cons_zero] at t
      exact low.miss t
    cases l using Fin.cases with
    | zero => exact low.raiseMiss (by omega) u
    | succ v =>
      rw [Fin.cons_succ] at u
      exact (high v).miss u
  · apply noBush slots.le
    intro l
    cases l using Fin.cases with
    | zero => exact low.degree
    | succ v =>
      rw [Fin.cons_succ]
      exact (high v).degree

private def form (d i k : Nat) (f : Fin m → Tree 1) (g : Fin n → Tree 1) :=
  shell (spine (full d (2*i)) g) (bank k (full d (2*i+1)) f)

/-- At budget i+1 the inputs of the first list have the same budget.
The second list uses budget i. Real positions precede filler markers. -/
private inductive Code (d : Nat) : Nat → Tree 1 → Tree 1 → Prop where
  | build {i m n k : Nat} {T : Tree 1} {f u : Fin m → Tree 1} {g v : Fin n → Tree 1}
      (slots : m+k+1=d) (src : E T (node (Fin.append f g)))
      (tgt : E (node (Fin.append f g)) T)
      (hi : ∀ j, Code d (i+1) (f j) (u j))
      (lo : ∀ j, Code d i (g j) (v j)) :
      Code d (i+1) T (form d i k u v)

private theorem Code.spec (hd : 3 ≤ d) (c : Code d i T U) :
    E (full d (2*i-1)) U ∧ ¬ E (full d (2*i)) U ∧ ¬ E (bush (d+1)) U ∧
      (full d (2*i-1)).n < U.n := by
  induction c with
  | @build i m n k T f u g v slots src tgt hi lo ih il =>
    have h (j : Fin m) : Tier d (2*i+1) (u j) := by
      obtain ⟨s,t,b,_⟩ := ih j
      rw [show 2*(i+1)-1 = 2*i+1 by omega] at s
      rw [show 2*(i+1) = 2*i+1+1 by omega] at t
      exact ⟨s,t,b⟩
    have l := spineTier (i:=2*i) (f:=v) hd (fun j => (il j).2.1) (fun j => (il j).2.2.1)
    obtain ⟨a,b⟩ := shellTier hd slots l (bankTier (by omega) h)
    rw [show 2*(i+1)-1 = 2*i+1 by omega,show 2*(i+1) = 2*i+1+1 by omega]
    exact ⟨a.has,a.miss,a.degree,b⟩

private theorem real {f : Fin m → Tree 1} {l : Fin (m+k)}
    (big : A.n < T.n) (e : E T (bank k A f l)) :
    ∃ j, l = Fin.castAdd k j ∧ E T (f j) := by
  cases l using Fin.addCases with
  | left j => exact ⟨j,rfl,by simpa [bank] using e⟩
  | right j =>
    rw [bank,Fin.append_right] at e
    exact (not_le_of_gt big (ProfileTrees.mono e)).elim

private theorem slot {g : Fin n → Tree 1} {l : Fin (n+b+1)}
    (avoid : ¬ E A B) (has : E A T) (big : A.n < T.n)
    (e : E T (Fin.cons (α:=fun _ => Tree 1) B (bank b A g) l)) :
    ∃ j, l = (Fin.castAdd b j).succ ∧ E T (g j) := by
  cases l using Fin.cases with
  | zero => exact (avoid (ProfileTrees.law.trans has e)).elim
  | succ l =>
    rw [Fin.cons_succ] at e
    obtain ⟨j,rfl,s⟩ := real big e
    exact ⟨j,rfl,s⟩

/-- In an aligned match, all high slots enter high slots by rank,
so the spines match too. A root dive must reach a real high branch. -/
private theorem shellReflect {f : Fin m → Tree 1} {g : Fin n → Tree 1}
    (eq : m+a+1=n+b+1)
    (high : ∀ j, E A (bank a A f j))
    (big : ∀ j, A.n < (f j).n)
    (has : E A (shell X (bank a A f))) (more : A.n < (shell X (bank a A f)).n)
    (miss : ¬ E A Y)
    (e : E (shell X (bank a A f)) (shell Y (bank b A g))) :
    (Sub f g ∧ E X Y) ∨ ∃ j, E (shell X (bank a A f)) (g j) := by
  rcases project e with ⟨p,inj,u⟩|⟨l,u⟩
  · left
    have surj : Function.Surjective p := by
      have dim : m+a=n+b := by omega
      clear eq u
      generalize m+a = m' at dim p inj
      subst m'
      exact Finite.surjective_of_injective inj
    obtain ⟨l,hl⟩ := surj 0
    have z : p 0 = 0 := by
      cases l using Fin.cases with
      | zero => exact hl
      | succ j =>
        have t := u j.succ
        rw [hl,Fin.cons_zero,Fin.cons_succ] at t
        exact (miss (ProfileTrees.law.trans (high j) t)).elim
    have alignZero := u 0
    rw [z,Fin.cons_zero,Fin.cons_zero] at alignZero
    refine ⟨?_,alignZero⟩
    have one (j : Fin m) :
        ∃ l, p (Fin.castAdd a j).succ = (Fin.castAdd b l).succ ∧ E (f j) (g l) := by
      have h := high (Fin.castAdd a j)
      have t := u (Fin.castAdd a j).succ
      rw [Fin.cons_succ] at t
      rw [bank,Fin.append_left] at h
      rw [bank,Fin.append_left] at t
      exact slot miss h (big j) t
    choose q h s using one
    refine ⟨q,?_,s⟩
    intro i j ij
    have k : p (Fin.castAdd a i).succ = p (Fin.castAdd a j).succ := by rw [h i,h j,ij]
    exact Fin.castAdd_injective _ _ (Fin.succ_injective _ (inj k))
  obtain ⟨j,_,s⟩ := slot miss has more u
  exact .inr ⟨j,s⟩

private theorem Code.reflect (hd : 3 ≤ d) (cy : Code d i Y V)
    (cx : Code d i X U) (e : E U V) : E X Y := by
  induction cy generalizing X U with
  | @build i m n k Y f u g v slots _ tgt hi lo ih il =>
    have fromU := cx.spec hd
    cases cx with
    | @build _ m' n' k' _ f' u' g' v' slots' src tgt' hi' lo' =>
      have highs (j : Fin m') : Tier d (2*i+1) (u' j) ∧
          (full d (2*i+1)).n < (u' j).n := by
        have z := (hi' j).spec hd
        rw [show 2*(i+1)-1=2*i+1 by omega, show 2*(i+1)=2*i+1+1 by omega] at z
        exact ⟨⟨z.1,z.2.1,z.2.2.1⟩,z.2.2.2⟩
      have low (j : Fin n) := (lo j).spec hd
      have miss := (spineTier (i:=2*i) (f:=v) hd (fun j => (low j).2.1)
        (fun j => (low j).2.2.1)).miss
      rw [show 2*(i+1)-1=2*i+1 by omega] at fromU
      have high (j : Fin (m'+k')) :=
        (bankTier (d:=d) (f:=u') (by omega) (fun l => (highs l).1) j).has
      apply ProfileTrees.law.trans _ tgt
      rcases shellReflect (slots'.trans slots.symm) high (fun j => (highs j).2)
        fromU.1 fromU.2.2.2 miss e with ⟨⟨p,pinj,ph⟩,s⟩|⟨j,s⟩
      · obtain ⟨q,qinj,qh⟩ := spineReflect (fun j => (low j).2.1) s
        apply ProfileTrees.law.trans src
        exact Sub.append ⟨p,pinj,fun j => ih (p j) (hi' j) (ph j)⟩
          ⟨q,qinj,fun j => il (q j) (lo' j) (qh j)⟩
      · have below := child (Fin.append f g) (Fin.castAdd n j)
        rw [Fin.append_left] at below
        exact ProfileTrees.law.trans (ih j (.build slots' src tgt' hi' lo') s) below

private theorem formSize (d i k : Nat) (u : Fin m → Tree 1) (v : Fin n → Tree 1) :
    (form d i k u v).n =
      1 + ((full d (2*i)).n + ∑ j, ((v j).n+1)) +
        ((∑ j, (u j).n) + k*(full d (2*i+1)).n) := by
  rw [form,shell,total,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,spineSize]
  rw [Fin.sum_univ_add]
  simp [bank, Nat.add_assoc]

private theorem pairSize (f : Fin m → Tree 1) (g : Fin n → Tree 1) :
    (node (Fin.append f g)).n = 1 + ((∑ j, (f j).n) + ∑ j, (g j).n) := by
  rw [total,Fin.sum_univ_add]
  simp

private theorem Code.price (hd : 3 ≤ d) (c : Code d i T U) {h : Nat} (lim : i ≤ h) :
    U.n + 1 ≤ (d*(full d (2*h)).n+2)*T.n := by
  induction c with
  | @build i m n k T f u g v slots src tgt hi lo ih il =>
    let c := d*(full d (2*h)).n+2
    have x : ∑ j, (u j).n ≤ c * ∑ j, (f j).n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => (Nat.le_succ _).trans (ih j lim))
    have y : ∑ j, ((v j).n+1) ≤ c * ∑ j, (g j).n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => il j (by omega))
    have a := ProfileTrees.mono (fullIn (d:=d) (by omega)
      (by omega : 2*i ≤ 2*i+1))
    have b := ProfileTrees.mono (fullIn (d:=d) (by omega)
      (by omega : 2*i+1 ≤ 2*h))
    have z : (full d (2*i)).n+k*(full d (2*i+1)).n+2 ≤ c := by
      have bound := Nat.mul_le_mul (show k+1 ≤ d by omega) b
      rw [Nat.succ_mul] at bound
      unfold c
      omega
    have dim := ProfileTrees.mono tgt
    rw [pairSize] at dim
    apply le_trans _ (Nat.mul_le_mul_left c dim)
    rw [formSize,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    omega

private theorem reorder (f : Fin m → Tree 1) (p : Fin m → Prop) :
    ∃ a b, ∃ u : Fin a → Tree 1, ∃ v : Fin b → Tree 1,
      E (node f) (node (Fin.append u v)) ∧ E (node (Fin.append u v)) (node f) ∧
      (∀ j, ∃ l, p l ∧ u j = f l) ∧ (∀ j, ∃ l, ¬ p l ∧ v j = f l) := by
  classical
  let e := (Fintype.equivFin {i // p i}).symm
  let g := (Fintype.equivFin {i // ¬ p i}).symm
  let w := finSumFinEquiv.symm.trans ((Equiv.sumCongr e g).trans (Equiv.sumCompl p))
  let u := fun j => f (e j).val
  let v := fun j => f (g j).val
  have equal (j) : Fin.append u v j = f (w j) := by
    cases j using Fin.addCases with
    | left k => simp [w,u]
    | right k => simp [w,v]
  refine ⟨_,_,u,v,?_,?_,fun j => ⟨_,(e j).property,rfl⟩,
    fun j => ⟨_,(g j).property,rfl⟩⟩
  · apply align w.symm w.symm.injective
    intro j
    rw [equal,w.apply_symm_apply]
    exact ProfileTrees.law.refl _
  · apply align w w.injective
    intro j
    rw [equal]
    exact ProfileTrees.law.refl _

/-- At most d−1 children contain the preceding complete marker.
For all other children lower the budget by one. -/
private theorem existsCode (avoid : ¬ E (full d i) T) : ∃ U, Code d i T U := by
  generalize size : T.n = z
  induction z using Nat.strong_induction_on generalizing i T with
  | h z ih =>
    cases i with
    | zero => exact (avoid (tipIn _)).elim
    | succ i =>
      obtain ⟨m,f,l,r,_⟩ := RayShape.split T
      obtain ⟨a,b,g,h,u,v,high,low⟩ := reorder f (fun j => E (full d i) (f j))
      have src := ProfileTrees.law.trans l u
      have tgt := ProfileTrees.law.trans v r
      have dim := ProfileTrees.mono tgt
      have bound : a < d := by
        by_contra! large
        apply avoid
        apply ProfileTrees.law.trans _ tgt
        rw [full]
        apply align (fun j => Fin.castAdd b (Fin.castLE large j))
          ((Fin.castAdd_injective a b).comp (Fin.castLE_injective large))
        intro j
        obtain ⟨w,has,eq⟩ := high (Fin.castLE large j)
        rw [Fin.append_left,eq]
        exact has
      have first (j : Fin a) : ∃ U, Code d (i+1) (g j) U := by
        have c := child (Fin.append g h) (Fin.castAdd b j)
        have s := smaller (Fin.append g h) (Fin.castAdd b j)
        rw [Fin.append_left] at c s
        have sub := ProfileTrees.law.trans c tgt
        exact ih (g j).n (by omega) (fun e => avoid (ProfileTrees.law.trans e sub)) rfl
      have second (j : Fin b) : ∃ U, Code d i (h j) U := by
        have s := smaller (Fin.append g h) (Fin.natAdd a j)
        rw [Fin.append_right] at s
        obtain ⟨w,miss,eq⟩ := low j
        apply ih (h j).n (by omega) _ rfl
        rw [eq]
        exact miss
      choose x hx using first
      choose y hy using second
      exact ⟨_,Code.build (k:=d-a-1) (by omega) src tgt hx hy⟩

/-- A common order-reflecting code on all avoiders of a fixed complete
tree. The branching core strictly exceeds the size of its lower marker.
Each input vertex pays for at most d marker trees and two more nodes. -/
theorem compileStrict (hd : 3 ≤ d) :
    ∃ c : Tree 1 → Tree 1,
      (∀ U, ¬ E (full d i) U →
        E (full d (2*i-1)) (c U) ∧ ¬ E (full d (2*i)) (c U) ∧
        ¬ E (bush (d+1)) (c U) ∧ (full d (2*i-1)).n < (c U).n ∧
        (c U).n + 1 ≤ (d*(full d (2*i)).n+2)*U.n) ∧
      ∀ U V, ¬ E (full d i) U → ¬ E (full d i) V → E (c U) (c V) → E U V := by
  classical
  have choose (U : Tree 1) : ∃ Z, ¬ E (full d i) U → Code d i U Z := by
    by_cases miss : ¬ E (full d i) U
    · obtain ⟨Z,h⟩ := existsCode miss
      exact ⟨Z,fun _ => h⟩
    exact ⟨tip,fun h => (miss h).elim⟩
  choose c h using choose
  refine ⟨c,?_,fun U V u v => Code.reflect hd (h V v) (h U u)⟩
  intro U u
  have z := h U u
  obtain ⟨s,t,b,l⟩ := z.spec hd
  exact ⟨s,t,b,l,z.price hd le_rfl⟩

theorem compile (hd : 3 ≤ d) (_hi : 1 ≤ i) :
    ∃ c : Tree 1 → Tree 1,
      (∀ U, ¬ E (full d i) U →
        E (full d (2*i-1)) (c U) ∧ ¬ E (full d (2*i)) (c U) ∧
        ¬ E (bush (d+1)) (c U) ∧ (c U).n ≤ (d*(full d (2*i)).n+2)*U.n) ∧
      ∀ U V, ¬ E (full d i) U → ¬ E (full d i) V → E (c U) (c V) → E U V := by
  obtain ⟨c,spec,back⟩ := compileStrict (i:=i) hd
  refine ⟨c,?_,back⟩
  intro U h
  obtain ⟨s,t,b,_,p⟩ := spec U h
  exact ⟨s,t,b,(Nat.le_succ _).trans p⟩

#print axioms fullSize
#print axioms fullIn
#print axioms fullStrict
#print axioms fullDegree
#print axioms compileStrict
#print axioms compile
end TreeThree.FullCode
end
