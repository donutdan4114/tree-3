import TreeThree.Guard

/-! Each guard ends in w+1 blue leaves, with n green vertices above
their green parent. A holder at level w may already contain any
assortment of narrower guards. -/
namespace TreeThree.FanGuard
open NativeBranches FundingShapes GoucherShape GoucherReflect Band
open Guard (Tag refl trans)
open NativeComb (Mono)

def fan (w : Nat) := graft C (fun _ : Fin (w+1) => leaf B)
def arm (w n : Nat) := stem C n (fan w)

variable {w v j k n m a b : Nat} {S T : Bi} {X Y : Mono}

theorem narrow (n : Nat) : Guard.arm n = arm 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (unary C) ih

theorem size (w n : Nat) : (arm w n).nodes.length = n+w+2 := by
  induction n with
  | zero =>
    change (fan w).nodes.length = _
    have blue : (leaf B).nodes.length = 1 := rfl
    rw [fan,GoucherSize.sizeGraft]
    simp only [blue,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one]
    omega
  | succ n ih =>
    change (unary C (arm w n)).nodes.length = _
    rw [unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,ih]
    omega

theorem starts (w n : Nat) : ∃ r, ∃ ks : Fin r → Bi, 0 < r ∧ arm w n=graft C ks := by
  cases n with
  | zero => exact ⟨w+1,_,Nat.succ_pos _,rfl⟩
  | succ n => exact ⟨1,_,Nat.succ_pos _,rfl⟩

theorem below (w n : Nat) : Enters (fan w) (arm w n) := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact (constructorLaw ..).mpr (.inr ⟨0,ih⟩)

theorem width (h : Enters (arm w n) (arm v m)) : w ≤ v := by
  have into := trans (below w n) h
  clear h
  induction m with
  | zero =>
    rcases (constructorLaw ..).mp into with ⟨_,f,inj,_⟩|⟨_,dive⟩
    · exact Nat.le_of_succ_le_succ (NativeChildren.finiteInjection f inj)
    · exact (noLeaf (Nat.succ_pos _) dive).elim
  | succ m ih =>
    rcases (constructorLaw ..).mp into with ⟨_,f,inj,_⟩|⟨_,dive⟩
    · have h := NativeChildren.finiteInjection f inj
      omega
    exact ih dive

theorem height (h : Enters (arm w n) (arm w m)) : n ≤ m := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
  have le : (arm w n).nodes.length ≤ (arm w m).nodes.length :=
    NativeChildren.finiteInjection f.f (fun _ _ => f.inj)
  rw [size,size] at le
  omega

theorem noBody (pos : 0 < a+b) (w n : Nat) : ¬Enters (body a b X) (arm w n) := by
  induction n with
  | zero =>
    intro h
    rcases (constructorLaw ..).mp h with ⟨_,_,_,hit⟩|⟨_,dive⟩
    · have into : Enters (kids a b X (Fin.last (a+b))) (leaf B) := hit _
      rw [show kids a b X (Fin.last (a+b)) = pureC X by
        simp [kids,Nat.not_lt_of_ge (Nat.le_add_right a b)]] at into
      obtain ⟨f⟩ := (NativeBranches.exact ..).mp into
      let i := number (pureC X) [] (pureC X).root
      have z : f.f i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      have e := f.label i
      rw [z] at e
      have eq : B = C := e
      contradiction
    exact noLeaf (Nat.succ_pos _) dive
  | succ n ih =>
    intro h
    obtain ⟨_,hit⟩ := forcedDive C C (kids a b X) (fun _ : Fin 1 => arm w n) (by omega) h
    exact ih hit

inductive Tip (w : Nat) : Bi → Prop where
  | blue : Tip w (leaf B)
  | pure (X : Mono) : Tip w (pureC X)
  | guarded (v n : Nat) (lt : v<w) : Tip w (arm v n)

theorem Tip.raise (p : Tip w T) : Tip (w+1) T := by
  cases p with
  | blue => exact .blue
  | pure => exact .pure _
  | guarded v n lt => exact .guarded v n (by omega)

theorem Tip.noWide (p : Tip w T) (n : Nat) : ¬ Enters (arm w n) T := by
  cases p with
  | blue =>
    obtain ⟨r,ks,pos,eq⟩ := starts w n
    rw [eq]
    exact noLeaf pos
  | pure =>
    intro h
    have zero : Enters (leaf B) (fan w) := (constructorLaw ..).mpr (.inr ⟨0,refl _⟩)
    obtain ⟨f⟩ := trans zero (trans (below w n) h)
    have eq : C = B := f.label (u:=[]) (leaf B).root
    contradiction
  | guarded _ _ lt => exact fun h => Nat.not_le_of_lt lt (width h)

theorem Tip.noBody (p : Tip w T) (pos : 0<a+b) : ¬ Enters (body a b X) T := by
  cases p with
  | blue => exact noLeaf (Nat.succ_pos _)
  | pure Y => exact noBodyDive pos (a:=a) (b:=b) (c:=0) (d:=0) (Y:=Y) 0
  | guarded => exact FanGuard.noBody pos _ _

theorem Tip.noBlue {ks : Fin n → Bi} (p : Tip w T) (pos : 0<n) :
    ¬ Enters (graft B ks) T := by
  cases p with
  | blue => exact noLeaf pos
  | pure =>
    rintro ⟨f⟩
    have eq : C = B := f.label (u:=[]) (graft B ks).root
    contradiction
  | guarded v k =>
    induction k with
    | zero =>
      intro h
      rcases (constructorLaw ..).mp h with ⟨eq,_⟩|⟨_,dive⟩
      · contradiction
      exact noLeaf pos dive
    | succ k ih =>
      intro h
      rcases (constructorLaw ..).mp h with ⟨eq,_⟩|⟨_,dive⟩
      · contradiction
      exact ih dive

/-- The witness reserves the original marked body even after several
changes of width. Other arms are restricted only by the current cap. -/
def Holder (w : Nat) (ks : Fin n → Bi) :=
  (∃ j X, 0 < 0+j ∧ Enters (body 0 j X) (graft C ks)) ∧ ∀ i, Tip w (ks i)

inductive Limit (w : Nat) : Bi → Prop where
  | bottom {n : Nat} {ks : Fin n → Bi} (ok : Holder w ks) : Limit w (graft C ks)
  | step {S : Bi} (a m : Nat) (h : Limit w S) : Limit w (band a m S)

theorem Limit.line (h : Limit w T) : ∃ S, Line S ∧ Enters S T := by
  induction h with
  | bottom ok =>
    obtain ⟨j,X,pos,e⟩ := ok.1
    exact ⟨_,.bottom pos,e⟩
  | @step W a m h ih =>
    obtain ⟨S,p,e⟩ := ih
    have sub : Enters W (band a m W) := by
      cases h <;> apply (constructorLaw ..).mpr <;>
        exact .inr ⟨Fin.last (a+m),by rw [lastArm]; exact refl _⟩
    exact ⟨_,p,trans e sub⟩

theorem Limit.noTip (h : Limit w S) (p : Tip v T) : ¬Enters S T := by
  intro cmp
  induction h with
  | bottom ok =>
    obtain ⟨_,_,pos,e⟩ := ok.1
    exact p.noBody pos (trans e cmp)
  | step _ _ _ ih => exact ih (drop cmp)

theorem Limit.noLong (h : Limit w S) : ¬Enters S long := by
  obtain ⟨_,p,e⟩ := h.line
  exact fun cmp => p.noLong (trans e cmp)

theorem Limit.noBlue (h : Limit w S) : ¬Enters S (leaf B) :=
  h.noTip (Tip.blue (w:=0))

theorem Limit.mark (h : Limit w S) : FundingTail.hasB (real S) := by
  obtain ⟨_,p,e⟩ := h.line
  obtain ⟨i,hi⟩ := p.mark
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  exact ⟨f.f i,(f.label i).trans hi⟩

#print axioms width
#print axioms Limit.noTip
end TreeThree.FanGuard
