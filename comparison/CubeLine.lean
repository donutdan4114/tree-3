import Square

/-! Quaternary nodes separate groups of ternary tags. At equal group
counts an embedding aligns all quaternary nodes. We can change any
later group's number of ternary tags as soon as an earlier one decreases. -/
noncomputable section
namespace TreeBounds.Cube
open Rose OrdinalTrees DigitClock CombClock NestedClock
open scoped Ordinal

abbrev Groups := List Tags

def mark (u v : T) : T := .node 0 4 fun i => if i.val=1 then v else u

def line : Groups → Tags → List ℕ → T
  | [], ts, w => mark (code []) (pile ts w)
  | a::gs, ts, w => mark (pile a []) (line gs ts w)

theorem four (gs ts w) : (line gs ts w).arity = 4 := by cases gs <;> rfl

theorem marked {u v : T} (a : Clock u) (b : Clock v) : Clock (mark u v) := by
  refine ⟨?_,⟨by decide,?_⟩,?_⟩
  · intro h
    cases h with
    | root l _ _ => exact (by decide : (1:Fin 3) ≠ 0) l
    | dive i e =>
      change Home Eq _ (if i.val=1 then v else u) at e
      split at e
      · exact b.1 e
      · exact a.1 e
  · intro j
    dsimp only
    split
    · exact b.2.1
    · exact a.2.1
  · intro h
    cases h with
    | root l _ _ => exact (by decide : (2:Fin 3) ≠ 0) l
    | dive i e =>
      change Home Eq _ (if i.val=1 then v else u) at e
      split at e
      · exact b.2.2 e
      · exact a.2.2 e

theorem safe (gs ts w) : Clock (line gs ts w) := by
  induction gs with
  | nil => exact marked (clock _) (clockPile _ _)
  | cons _ _ ih => exact marked (clockPile _ _) ih

theorem capLine (gs ts w) : Capped 4 (line gs ts w) := by
  have mk {u v} (a : Capped 4 u) (b : Capped 4 v) : Capped 4 (mark u v) := by
    refine ⟨le_rfl,?_⟩
    intro j
    dsimp only
    split <;> assumption
  induction gs with
  | nil => exact mk (cap (by decide) _) (capPile _ _ (by decide))
  | cons _ _ ih => exact mk (capPile _ _ (by decide)) ih

theorem casesMark {s u v : T} (d : ∀ t : T, Capped 3 t → ¬Home Eq s t)
    (a : Capped 3 u) (e : Home Eq s (mark u v)) :
    Home Eq s v ∨ ∃ f : Fin s.arity ↪ Fin 4,
      ∀ i, Home Eq (s.child i) (if (f i).val=1 then v else u) := by
  cases e with
  | root _ f z => exact .inr ⟨f,z⟩
  | dive i z =>
    change Home Eq s (if i.val=1 then v else u) at z
    split at z
    · exact .inl z
    · exact (d _ a z).elim

theorem barrier (gs ts w) (t : T) (c : Capped 3 t) : ¬Home Eq (line gs ts w) t := by
  intro e
  have := e.root_degree c
  rw [four] at this
  omega

def Relation (a b : Tags) := Home Eq (pile a []) (pile b [])

theorem read {gs hs ts ss w v} (e : Home Eq (line gs ts w) (line hs ss v)) :
    gs.length ≤ hs.length ∧ (gs.length = hs.length →
      List.Forall₂ Relation gs hs ∧ Home Eq (pile ts w) (pile ss v)) := by
  induction hs generalizing gs with
  | nil =>
    rcases casesMark (barrier gs ts w) (cap (by decide) []) e with d|⟨f,m⟩
    · exact (barrier _ _ _ _ (capPile _ _ le_rfl) d).elim
    cases gs with
    | nil =>
      change (Fin 4 ↪ Fin 4) at f
      have mid := m (1:Fin 4)
      change Home Eq (pile ts w) (if (f 1).val=1 then pile ss v else code []) at mid
      split at mid
      · exact ⟨le_rfl,fun _ => ⟨.nil,mid⟩⟩
      have h := mid.root_degree (cap le_rfl _)
      rw [ternary] at h
      omega
    | cons a gs =>
      change (Fin 4 ↪ Fin 4) at f
      have mid := m (1:Fin 4)
      change Home Eq (line gs ts w) (if (f 1).val=1 then pile ss v else code []) at mid
      split at mid
      · exact (barrier _ _ _ _ (capPile _ _ le_rfl) mid).elim
      · exact (barrier _ _ _ _ (cap (by decide) _) mid).elim
  | cons b hs ih =>
    rcases casesMark (barrier gs ts w) (capPile b [] le_rfl) e with d|⟨f,m⟩
    · have := (ih d).1
      simp only [List.length_cons]
      exact ⟨by omega,fun eq => by omega⟩
    cases gs with
    | nil => simp
    | cons a gs =>
      change (Fin 4 ↪ Fin 4) at f
      have mid := m (1:Fin 4)
      have tag := m (0:Fin 4)
      change Home Eq (line gs ts w) (if (f 1).val=1 then line hs ss v else pile b []) at mid
      change Home Eq (pile a []) (if (f 0).val=1 then line hs ss v else pile b []) at tag
      split at mid
      · have ne : f 0 ≠ f 1 := f.injective.ne (by decide)
        rw [if_neg (by omega : (f 0).val ≠ 1)] at tag
        obtain ⟨le,z⟩ := ih mid
        simp only [List.length_cons]
        refine ⟨by omega,fun eq => ?_⟩
        obtain ⟨first,last⟩ := z (by omega)
        exact ⟨.cons tag first,last⟩
      exact (barrier _ _ _ _ (capPile _ _ le_rfl) mid).elim

def fee : Groups → ℕ
  | [] => 10
  | g::gs => 1 + 3*(overhead g+3) + fee gs

theorem cost (gs ts w) :
    (line gs ts w).mass = fee gs + (overhead ts + (code w).mass) := by
  have h (u v : T) : (mark u v).mass = 1 + 3*u.mass + v.mass := by
    simp [mark,mass,Fin.sum_univ_succ]
    omega
  induction gs with
  | nil => simp [line,h,code,joint_mass,pileMass,fee]
  | cons _ _ ih =>
    rw [line,h,pileMass,ih,fee]
    simp only [code,joint_mass]
    simp
    omega

variable (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3))

def store (gs : Groups) : Output where
  tree ts w := (carrier hi lo (line gs ts w)).physical
  price := FixedRegisters.coreCost hi lo + 2*fee gs
  sizeBound ts w := by
    apply (physical_size_le _).trans
    rw [FixedRegisters.carrier_mass,cost]
    omega
  compare eq e := (pileReflect ((read ((physical_carrier (safe _ _ _) e).2 rfl)).2 rfl).2).2 eq

theorem decode {gs hs ts ss w v} (len : gs.length = hs.length)
    (e : Embeds ((store hi lo gs).tree ts w) ((store hi lo hs).tree ss v)) :
    List.Forall₂ Relation gs hs :=
  ((read ((physical_carrier (safe _ _ _) e).2 rfl)).2 len).1

#print axioms read
#print axioms decode
end TreeBounds.Cube
end
