import TreeThree.EJShape

/-! A grouped node must meet the target list at the same parent.
The only potentially mixed old arm in such a target is forced to
receive an old source arm. Then expand the lists back to zero stars. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes EJPrelude
open OpeningAD (Matches)

variable {m n : Nat} {ks ls : List Nat} {xs : Fin m → Old} {ys : Fin n → Old}

private theorem notTiny (k : Nat) (c : Fin 2) : ¬ Enters (M k) (leaf c) := by
  intro e
  obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) e
  exact i.elim0

theorem inAux {k : Nat} {i : Fin (extra n ls)}
    (h : Enters (M k) (aux n ls i)) : aux n ls i = pack ls := by
  unfold aux at *
  split_ifs at * <;> first | rfl | exact (notTiny _ _ h).elim

structure Aligned (ks ls : List Nat) (xs : Fin m → Old) (ys : Fin n → Old) where
  f : Fin (m+extra m ks) → Fin (n+extra n ls)
  inj : ∀ i j, f i = f j → i=j
  maps : ∀ i, Enters (arms ks xs i) (arms ls ys (f i))

namespace Aligned
variable (a : Aligned ks ls xs ys)

theorem branch (i : Fin m) :
    ∃ j : Fin n, a.f (i.castAdd _) = j.castAdd _ ∧ Enters (build (xs i)) (build (ys j)) := by
  have h := a.maps (i.castAdd _)
  rw [arms_left] at h
  exact oldMatch h

theorem toGroup (a : Aligned ks ls xs ys) (g : Good (source (.node ls ys))) (pos : 0 < ks.length) :
    0 < ls.length := by
  by_contra emp
  have s := a.maps (slot m pos)
  have t := a.maps (dummy m pos)
  rw [slot_arm] at s
  rw [dummy_arm] at t
  have high := (grouped m pos).trans (NativeChildren.finiteInjection a.f a.inj)
  exact different pos (a.inj _ _ (singleArm g high emp (into (hasPack pos) s) t))

private theorem occupied (g : Good (source (.node ls ys))) (pos : 0 < ks.length)
    {i : Fin n} (eq : a.f (slot m pos) = i.castAdd _) (cmp : Enters (pack ks) (build (ys i))) :
    False := by
  have lp := a.toGroup g pos
  have b := (hasBuild _).mp (into (hasPack pos) cmp)
  have low : n < 2 := Nat.lt_of_not_ge (fun h => unmarked g lp h i b)
  have one : n = 1 := by have := i.isLt; omega
  have nonempty : 0 < m := by
    have le := NativeChildren.finiteInjection a.f a.inj
    rw [extra,extra,if_pos pos,if_pos lp] at le
    split_ifs at le <;> omega
  obtain ⟨j,e,_⟩ := a.branch ⟨0,nonempty⟩
  have same : i=j := by omega
  rw [←same] at e
  have bad := congrArg Fin.val (a.inj _ _ (eq.trans e.symm))
  simp [slot] at bad
  omega

theorem bundle (a : Aligned ks ls xs ys) (g : Good (source (.node ls ys))) (pos : 0 < ks.length) :
    Enters (pack ks) (pack ls) := by
  have h := a.maps (slot m pos)
  rw [slot_arm] at h
  generalize eq : a.f (slot m pos) = u at h
  cases u using Fin.addCases with
  | left i =>
    rw [arms_left] at h
    exact (a.occupied g pos eq h).elim
  | right i =>
    rw [arms_right] at h
    rwa [inAux (into (tagged pos) h)] at h

theorem listed (a : Aligned ks ls xs ys) (g : Good (source (.node ls ys))) :
    Matches (· ≤ ·) ks ls := by
  by_cases h : 0 < ks.length
  · exact packMatch (a.bundle g h)
  exact ⟨fun i => False.elim (h (Nat.zero_lt_of_lt i.isLt)),
    fun i => False.elim (h (Nat.zero_lt_of_lt i.isLt)),
    fun i => False.elim (h (Nat.zero_lt_of_lt i.isLt))⟩

theorem expand (a : Aligned ks ls xs ys) (g : Good (source (.node ls ys)))
    (recover : ∀ i j, Enters (build (xs i)) (build (ys j)) →
      Enters (source (xs i)) (source (ys j))) :
    Enters (source (.node ks xs)) (source (.node ls ys)) := by
  obtain ⟨t,tinj,cmp⟩ := a.listed g
  let f (i : Fin m) := (a.branch i).choose
  have fval (i : Fin m) : a.f (i.castAdd _) = (f i).castAdd _ := (a.branch i).choose_spec.1
  have finj (i j : Fin m) (e : f i = f j) : i = j := by
    have eq := fval i
    rw [e,←fval] at eq
    exact Fin.castAdd_injective _ _ (a.inj _ _ eq)
  let out : Fin (m+ks.length) → Fin (n+ls.length) := Fin.addCases
    (fun i => (f i).castAdd _) (fun j => Fin.natAdd n (t j))
  rw [source,source]
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,out,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [out,Fin.addCases_left,Fin.addCases_right]
    · exact fun e => congrArg _ (finj _ _ (Fin.castAdd_injective _ _ e))
    · intro e
      have val := congrArg Fin.val e
      simp only [Fin.coe_castAdd,Fin.coe_natAdd] at val
      omega
    · intro e
      have val := congrArg Fin.val e
      simp only [Fin.coe_castAdd,Fin.coe_natAdd] at val
      omega
    · intro e
      have val := congrArg Fin.val e
      simp only [Fin.coe_natAdd,Nat.add_right_inj] at val
      exact congrArg _ (tinj _ _ (Fin.ext val))
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [out,Fin.addCases_left,join_left]
    exact recover i (f i) (a.branch i).choose_spec.2
  | right i =>
    simp only [out,Fin.addCases_right,join_right]
    exact EChain.starMono (cmp i)
end Aligned

theorem reflectOld {x y : Old} (g : Good (source y)) (e : Enters (build x) (build y)) :
    Enters (source x) (source y) := by
  induction y generalizing x with
  | @node n ls ys ih =>
    cases x with
    | @node m ks xs =>
      rw [node,node] at e
      rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
      · exact Aligned.expand ⟨f,inj,hit⟩ g (fun _ j h => ih j (childGood g j) h)
      rw [←node] at dive
      obtain ⟨j,_,cmp⟩ := oldMatch dive
      have recovered := ih j (childGood g j) cmp
      have up := rootChild (a:=join (fun i => source (ys i)) (stars ls)) (j.castAdd _)
      rw [join_left] at up
      exact into recovered up

theorem reflectMarker {k : Nat} {y : Old} (e : Enters (M k) (build y)) :
    Enters (EChain.star k) (source y) := by
  induction y with
  | @node n ls ys ih =>
    rw [node] at e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rw [source]
    apply (constructorLaw ..).mpr
    cases i using Fin.addCases with
    | left i =>
      rw [arms_left] at dive
      exact .inr ⟨i.castAdd _,by rw [join_left]; exact ih i dive⟩
    | right i =>
      rw [arms_right] at dive
      rw [inAux dive] at dive
      obtain ⟨j,h⟩ := markerMatch dive
      exact .inr ⟨Fin.natAdd n j,by rw [join_right]; exact EChain.starMono h⟩

end TreeThree.EJ
