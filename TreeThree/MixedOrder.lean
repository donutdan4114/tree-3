import TreeThree.Mixed

/-! Reflection between marked moves. Forest matchings cancel a common
arm by redirecting the unique arm that might be using its target. -/
namespace TreeThree.MixedOrder
open NativeBranches FundingShapes
open T5 (arms frame pair)
open Mixed
open EJ (Has into rootChild)

variable {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi} {z : Bi}

def Fits (xs : Fin n → Bi) (ys : Fin m → Bi) :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, Enters (xs i) (ys (f i))

theorem Fits.le (h : Fits xs ys) : n ≤ m := by
  obtain ⟨f,inj,_⟩ := h
  exact NativeChildren.finiteInjection f (fun _ _ h => inj h)

theorem add (h : Fits xs ys) (z : Bi) : Fits (arms z xs) (arms z ys) := by
  obtain ⟨f,inj,sub⟩ := h
  let g : Fin (n+1) → Fin (m+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j e
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((f j).succ_ne_zero e.symm).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((f i).succ_ne_zero e).elim
      | succ j => exact congrArg Fin.succ (inj (Fin.succ_inj.mp e))
  intro i
  cases i using Fin.cases with
  | zero => exact EChain.self _
  | succ j => exact sub j

theorem frameEnter (h : Fits xs ys) (z : Bi) : Enters (frame z xs) (frame z ys) := by
  obtain ⟨f,inj,sub⟩ := add h z
  exact (constructorLaw ..).mpr (.inl ⟨rfl,f,fun _ _ h => inj h,sub⟩)

theorem cancel (h : Fits (arms z xs) (arms z ys)) : Fits xs ys := by
  obtain ⟨f,inj,sub⟩ := h
  let g := Equiv.swap 0 (f 0)
  have fixed : g (f 0) = 0 := Equiv.swap_apply_right _ _
  have hit (i : Fin n) : ∃ j : Fin m, g (f i.succ) = j.succ := by
    cases e : g (f i.succ) using Fin.cases with
    | zero => exact (i.succ_ne_zero (inj (g.injective (e.trans fixed.symm)))).elim
    | succ j => exact ⟨j,rfl⟩
  refine ⟨fun i => (hit i).choose,?_,?_⟩
  · intro i j eq
    exact Fin.succ_inj.mp (inj (g.injective ((hit i).choose_spec.trans
      ((congrArg Fin.succ eq).trans (hit j).choose_spec.symm))))
  intro i
  have k : Enters (xs i) (arms z ys (g (f i.succ))) := by
    have a := sub i.succ
    rw [T5.slot] at a
    by_cases e : f i.succ = 0
    · rw [e,T5.main] at a
      rw [e]
      change Enters (xs i) (arms z ys (Equiv.swap 0 (f 0) 0))
      rw [Equiv.swap_apply_left]
      exact into a (sub 0)
    have ne : f i.succ ≠ f 0 := fun he => i.succ_ne_zero (inj he)
    simpa only [g,Equiv.swap_apply_of_ne_of_ne e ne] using a
  rw [(hit i).choose_spec,T5.slot] at k
  exact k

theorem main {z : Bi} (xs : Fin n → Bi) : Enters z (frame z xs) :=
  rootChild (a:=arms z xs) 0

theorem larger (sz : z.nodes.length = 4) (xs : Fin n → Bi) : ¬ Enters (frame z xs) z := by
  intro h
  have le := EChain.mono h
  rw [T5.frameSize sz,sz] at le
  omega

theorem frameMatch (sz : z.nodes.length = 4) (free : ∀ i, ¬ Enters z (ys i))
    (e : Enters (frame z xs) (frame z ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · exact cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (larger sz xs dive).elim
  | succ i => exact (free i (into (main _) dive)).elim

theorem singleEnter (z : Bi) (xs : Fin n → Bi) : Enters (single z) (frame z xs) :=
  frameEnter ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩ z

theorem noSingle (sz : z.nodes.length = 4) (xs : Fin (n+1) → Bi) :
    ¬ Enters (frame z xs) (single z) := by
  intro e
  have a := (frameMatch (ys:=fun i : Fin 0 => Fin.elim0 i) sz (fun i => i.elim0) e).le
  omega

theorem stripeSize (i : Fin (n+1)) : (stripe n i).nodes.length = 1 := by
  cases i using Fin.cases <;> rfl

theorem stripeFree (sz : z.nodes.length = 4) (i : Fin (n+1)) : ¬ Enters z (stripe n i) := by
  intro e
  have le := EChain.mono e
  rw [stripeSize,sz] at le
  omega

theorem purePad (clear : ∀ i, ¬ Has (xs i)) (i : Fin (n+1)) : ¬ Has (pad xs i) := by
  cases i using Fin.cases with
  | zero => exact EChain.blue_not_stem _ 1
  | succ j => exact clear j

theorem padFree (blue : Has z) (clear : ∀ i, ¬ Has (xs i)) (i : Fin (n+1)) :
    ¬ Enters z (pad xs i) := fun e => purePad clear i (into blue e)

theorem bothNotStripe {X} (b : Has X) (g : Enters (leaf C) X) (i : Fin (n+1)) :
    ¬ Enters X (stripe n i) := by
  intro e
  cases i using Fin.cases with
  | zero =>
    have bad : Enters (leaf C) (leaf B) := into g e
    rcases (constructorLaw ..).mp bad with ⟨d,_⟩|⟨i,_⟩
    · contradiction
    exact i.elim0
  | succ _ => exact EJ.noGreen (into b e)

theorem unblue (h : Fits (stripe n) (stripe m)) : Fits (blues n) (blues m) :=
  ⟨Fin.castLE h.le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m+1)) e),fun _ => EChain.self _⟩

theorem reflect {p q : Small.Bi} {a w y : Bi} (s : T5.Setup p q a (unary B w) y)
    (x u : Marked (unary B w)) (cmp : Enters (code x) (code u)) :
    Enters (old x) (old u) := by
  cases x with
  | root =>
    cases u with
    | root => exact cmp
    | stem | blue | green | both => exact main _
  | stem =>
    cases u with
    | root | stem | both => exact cmp
    | blue | green => exact singleEnter _ _
  | blue n =>
    cases u with
    | root => exact (larger s.size (stripe n) cmp).elim
    | stem => exact (noSingle s.size (stripe n) cmp).elim
    | blue m =>
      exact frameEnter (unblue (frameMatch s.size (stripeFree s.size) cmp)) _
    | green ys clear =>
      obtain ⟨f,_,sub⟩ := frameMatch s.size (padFree s.blue clear) cmp
      exact (purePad clear _ (sub 0)).elim
    | both X free b g =>
      obtain ⟨f,inj,_⟩ := frameMatch s.size (ys:=fun _ : Fin 1 => X) (fun _ => free) cmp
      exact frameEnter (xs:=blues n) (ys:=fun _ : Fin 1 => X) ⟨f,inj,fun _ => b⟩ _
  | green xs clear =>
    cases u with
    | root => exact (larger s.size (pad xs) cmp).elim
    | stem => exact (noSingle s.size (pad xs) cmp).elim
    | blue m =>
      obtain ⟨f,_,sub⟩ := frameMatch s.size (stripeFree s.size) cmp
      have le : 2 ≤ (stripe m (f 0)).nodes.length := EChain.mono (sub 0)
      rw [stripeSize] at le
      omega
    | green ys free =>
      exact frameEnter (cancel (frameMatch s.size (padFree s.blue free) cmp)) _
    | both X free b g =>
      have le := (frameMatch s.size (ys:=fun _ : Fin 1 => X) (fun _ => free) cmp).le
      omega
  | both X free b g =>
    cases u with
    | root | stem | both => exact cmp
    | blue m =>
      obtain ⟨f,_,sub⟩ := frameMatch s.size (stripeFree s.size) cmp
      exact (bothNotStripe b g (f 0) (sub 0)).elim
    | green ys clear =>
      obtain ⟨f,_,sub⟩ := frameMatch s.size (padFree s.blue clear) cmp
      exact (purePad clear _ (into b (sub 0))).elim

#print axioms cancel
#print axioms reflect
end TreeThree.MixedOrder
