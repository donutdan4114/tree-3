import TreeThree.OpeningADPayload

/-! Convert a zero star to a chain of the same order. Protect original
one-leaves by giving them two children. Adding dummy one-leaves at a
mixed root and lengthening a pure root give separate copies. -/
namespace TreeThree.EChain
open NativeBranches FundingShapes

/-- A zero star has k children, hence k+1 vertices. -/
inductive Obj where
  | zero (k : Nat)
  | one {n : Nat} (kids : Fin n → Obj)

def star (k : Nat) : Bi := graft B (fun _ : Fin k => leaf B)

def raw : Obj → Bi
  | .zero k => star k
  | .one xs => graft C (fun i => raw (xs i))

def tag : Nat → Bi
  | 0 => leaf B
  | k+1 => unary B (stem C k (leaf C))

def lengthen (b : Bool) (d k : Nat) : Nat := if b then 3*k+d else k

def pad (d n : Nat) : Nat := if n = 0 then d+2 else d

def arms {n : Nat} (xs : Fin n → Bi) (d : Nat) (i : Fin (n+pad d n)) : Bi :=
  if h : i.val < n then xs ⟨i.val,h⟩ else leaf C

def encode (b : Bool) (d : Nat) : Obj → Bi
  | .zero k => tag (lengthen b d k)
  | .one xs => graft C (arms (fun i => encode false 0 (xs i)) d)

theorem arm_left {n : Nat} (xs : Fin n → Bi) (d : Nat) (i : Fin n) :
    arms xs d (i.castAdd (pad d n)) = xs i := by simp [arms]

theorem arm_right {n : Nat} (xs : Fin n → Bi) (d : Nat) (i : Fin (pad d n)) :
    arms xs d (Fin.natAdd n i) = leaf C := by simp [arms]

theorem self (x : Bi) : Enters x x := by
  apply (NativeBranches.exact ..).mpr
  exact ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem mono {x y : Bi} (e : Enters x y) : x.nodes.length ≤ y.nodes.length := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  exact NativeChildren.finiteInjection f.f (fun _ _ => f.inj)

theorem stemSize (k : Nat) : (stem C k (leaf C)).nodes.length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FundingShapes.stem,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,ih]
    omega

theorem tagSize (k : Nat) : (tag k).nodes.length = k+1 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [tag,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,stemSize]
    omega

theorem blue_not_stem {n : Nat} (xs : Fin n → Bi) (k : Nat) :
    ¬ Enters (graft B xs) (stem C k (leaf C)) := by
  induction k with
  | zero =>
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨j,_⟩
    · contradiction
    exact j.elim0
  | succ k ih =>
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact ih dive

theorem not_stem (x : Obj) (b : Bool) (d k : Nat) :
    ¬ Enters (encode b d x) (stem C k (leaf C)) := by
  induction x generalizing b d k with
  | zero t =>
    rw [encode]
    cases lengthen b d t <;> exact blue_not_stem _ _
  | @one n xs ih =>
    rw [encode]
    induction k with
    | zero =>
      intro e
      have pos : 0 < n + pad d n := by unfold pad; split <;> omega
      obtain ⟨j,_⟩ := forcedDive _ _ _ _ pos e
      exact j.elim0
    | succ k prev =>
      intro e
      rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨_,dive⟩
      · have le := NativeChildren.finiteInjection f inj
        have pos : 0 < n := by unfold pad at le; split at le <;> omega
        let i : Fin n := ⟨0,pos⟩
        have cmp := hit (i.castAdd (pad d n))
        rw [arm_left] at cmp
        exact ih i false 0 k cmp
      exact prev dive

theorem mixed_not_tag {n : Nat} (xs : Fin n → Obj) (b : Bool) (d k : Nat) :
    ¬ Enters (encode b d (.one xs)) (tag k) := by
  intro cmp
  rw [encode] at cmp
  cases k with
  | zero =>
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨j,_⟩
    · contradiction
    exact j.elim0
  | succ k =>
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact not_stem (.one xs) b d k (by rw [encode]; exact dive)

theorem starMono {m n : Nat} (le : m ≤ n) : Enters (star m) (star n) := by
  exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE le,
    fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h),fun _ => self _⟩)

theorem raw_dive {n : Nat} {xs : Fin n → Obj} (i : Fin n) {x : Obj}
    (h : Enters (raw x) (raw (xs i))) : Enters (raw x) (raw (.one xs)) := by
  cases x <;> exact (constructorLaw ..).mpr (.inr ⟨i,h⟩)

theorem arm_index {n : Nat} {xs : Fin n → Obj} {d : Nat}
    {i : Fin (n+pad d n)} {b : Bool} {e : Nat} {x : Obj}
    (cmp : Enters (encode b e x) (arms (fun i => encode false 0 (xs i)) d i)) :
    i.val < n := by
  by_contra no
  rw [arms,dif_neg no] at cmp
  exact not_stem x b e 0 cmp

/-- Inflate pure targets only against inflated sources. The guard
disappears as soon as the target is mixed or the match dives. -/
theorem reflect {x y : Obj} {b c : Bool} {d e : Nat}
    (allow : c = true → (raw y).colour [] = B → b = true) (he : e ≤ 2)
    (cmp : Enters (encode b d x) (encode c e y)) : Enters (raw x) (raw y) := by
  induction y generalizing x b c d e with
  | zero t =>
    cases x with
    | zero s =>
      have le := mono cmp
      rw [encode,encode,tagSize,tagSize] at le
      have guard : c = true → b = true := fun h => allow h rfl
      rw [raw,raw]
      apply starMono
      cases b <;> cases c <;> simp [lengthen] at le guard <;> omega
    | one xs =>
      change Enters _ (tag (lengthen c e t)) at cmp
      exact (mixed_not_tag xs b d _ cmp).elim
  | @one n ys ih =>
    rw [encode] at cmp
    have dive (i : Fin (n+pad e n))
        (h : Enters (encode b d x) (arms (fun i => encode false 0 (ys i)) e i)) :
        Enters (raw x) (raw (.one ys)) := by
      have low := arm_index h
      rw [arms,dif_pos low] at h
      exact raw_dive ⟨i.val,low⟩ (ih ⟨i.val,low⟩ (by simp) (by decide) h)
    cases x with
    | zero s =>
      rw [encode] at cmp
      rw [encode] at dive
      cases a : lengthen b d s <;> rw [a] at cmp dive <;>
        rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,h⟩ <;> first | contradiction | exact dive i h
    | @one m xs =>
      rw [encode] at cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,h⟩
      · have into (i : Fin m) := hit (i.castAdd (pad d m))
        simp only [arm_left] at into
        let g (i : Fin m) : Fin n := ⟨_,arm_index (into i)⟩
        rw [raw,raw]
        apply (constructorLaw ..).mpr
        refine .inl ⟨rfl,g,?_,?_⟩
        · intro i j eq
          have val := congrArg Fin.val eq
          have same := inj (i.castAdd (pad d m)) (j.castAdd (pad d m)) (Fin.ext val)
          exact Fin.ext (congrArg (Fin.val (n:=m+pad d m)) same)
        intro i
        have h := into i
        rw [arms,dif_pos (arm_index h)] at h
        exact ih (g i) (by simp) (by decide) h
      exact dive i (by rw [encode]; exact h)

end TreeThree.EChain
