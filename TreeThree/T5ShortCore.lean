import TreeThree.T5
import TreeThree.DShort

/-! After G(z), separate green roots with no occurrence of z from
blue roots with an arbitrary green payload. The former get a blue
leaf as a side arm. The latter get the full z as a side arm. -/
namespace TreeThree.T5Short
open NativeBranches FundingShapes EJ DModel
open T5 (Good Setup)
open Small (E)
open OpeningAD (first second)
open DGoal (Eligible)
open DShort (data rank)
open EJPrelude (twoCases)

def allowed (p : Small.Bi) (z : Bi) (T : Small.Bi) :=
  Eligible p T ∧ ¬ E (real (unary C z)) T

def Inputs (a z : Bi) (x : Obj) :=
  Has (raw x) ∧ Good a (raw x) ∧ ¬ Enters (unary C z) (raw x)

variable {p q : Small.Bi} {a z w y X Y : Bi} {x u : Obj} {T : Small.Bi}

theorem input (rev : E p (real (unary B a))) (h : allowed p z T) : Inputs a z (view T) := by
  have main := (original h.1.1).2
  have afterView : Opening.after Small.hit OpeningHC.D (real (raw (view T))) := by
    obtain ⟨f⟩ := (original h.1.1).1
    obtain ⟨g⟩ := main
    refine ⟨fun bad => h.1.1.1 (fun i => (f.label i).symm.trans (bad _)),?_,?_⟩
    · rintro ⟨k⟩; exact h.1.1.2.1 ⟨g.comp k⟩
    rintro ⟨k⟩; exact h.1.1.2.2 ⟨g.comp k⟩
  obtain ⟨_,h₁,h₂⟩ := (EJPrelude.after_iff _).mp afterView
  obtain ⟨g⟩ := main
  refine ⟨mark h.1.1,⟨h₁,h₂,?_⟩,?_⟩
  · intro e
    obtain ⟨f⟩ := rev
    obtain ⟨k⟩ := (NativeBranches.exact ..).mp e
    exact h.1.2 ⟨g.comp (k.comp f)⟩
  intro e
  obtain ⟨k⟩ := (NativeBranches.exact ..).mp e
  exact h.2 ⟨g.comp k⟩

theorem shortAvoid (s : Setup p q a z y) : ¬ Enters z (leaf B) := by
  intro e
  have le : z.nodes.length ≤ 1 := EChain.mono e
  rw [s.size] at le
  omega

theorem noLong (s : Setup p q a (unary B w) y) (h : Inputs a (unary B w) x) :
    ¬ Enters (unary B w) (data x) := by
  cases x with
  | bare => exact shortAvoid s
  | blue X clear => exact fun e => clear (into s.blue e)
  | one xs =>
    intro e
    rw [data,raw] at e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact h.2.2 ((constructorLaw ..).mpr (.inl
      ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => dive⟩))

def token (z : Bi) : Obj → Bi
  | .one _ => leaf B
  | .bare => z
  | .blue _ _ => z

def body (z : Bi) (x : Obj) := fork C (data x) (token z x)

theorem tokenHas (s : Setup p q a z y) (x : Obj) : Has (token z x) := by
  cases x with
  | bare | blue => exact s.blue
  | one => exact hasRoot _

theorem bodyHas (s : Setup p q a z y) (x : Obj) : Has (body z x) :=
  hasNode.mpr ⟨1,tokenHas s x⟩

theorem leafGood (s : Setup p q a z y) : Good a (leaf B) :=
  T5.Good.tiny s .blue

theorem bodyGood (s : Setup p q a z y) (h : Inputs a z x) : Good a (body z x) := by
  apply T5.Good.node
  intro i
  rcases twoCases i with rfl|rfl
  · change Good a (data x)
    cases x with
    | bare => exact leafGood s
    | blue X clear =>
      exact ⟨fun e => clear (into (hasRoot _) e),fun e => clear (into (hasRoot _) e),
        fun e => clear (into (hasRoot _) e)⟩
    | one => exact h.2.1
  change Good a (token z x)
  cases x with
  | bare | blue => exact s.tag
  | one => exact leafGood s

theorem eligible (s : Setup p q a z y) (h : Has X) (g : Good a X) :
    Eligible p (real X) := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
  refine ⟨(EJPrelude.after_iff _).mpr ⟨⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩,g.1,g.2.1⟩,?_⟩
  obtain ⟨b⟩ := s.avoid
  rintro ⟨v⟩
  exact g.2.2 ((NativeBranches.exact ..).mpr ⟨v.comp b⟩)

theorem noBlue {n : Nat} {xs : Fin n → Bi} (m : Has (graft C xs))
    (s : Setup p q a (unary B w) y) : ¬ Enters (graft C xs) (unary B w) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact s.tag.1 ((constructorLaw ..).mpr (.inl
    ⟨rfl,id,fun _ _ eq => eq,fun _ => into m dive⟩))

private theorem noToken {n : Nat} {xs : Fin n → Bi} (m : Has (graft C xs))
    (s : Setup p q a (unary B w) y) (u : Obj) :
    ¬ Enters (graft C xs) (token (unary B w) u) := by
  cases u with
  | bare | blue => exact noBlue m s
  | one => exact ELOne.notLeaf

theorem keep (s : Setup p q a (unary B w) y) (h : Inputs a (unary B w) x)
    (e : Enters (unary B w) (body (unary B w) x)) : rank x = 2 := by
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,u⟩
  · contradiction
  rcases twoCases i with rfl|rfl
  · exact (noLong s h u).elim
  change Enters (unary B w) (token (unary B w) x) at u
  cases x with
  | bare | blue => rfl
  | one => exact (shortAvoid s u).elim

theorem extract (s : Setup p q a (unary B w) y)
    (h : Inputs a (unary B w) x) (k : Inputs a (unary B w) u)
    (cmp : Enters (body (unary B w) x) (body (unary B w) u)) :
    Enters (data x) (data u) ∧ (rank x = 2 → rank u = 2) := by
  let z := unary B w
  have left : Enters (data x) (body z x) :=
    rootChild (a:=fun i : Fin 2 => if i.val=0 then data x else token z x) 0
  have right : Enters (token z x) (body z x) :=
    rootChild (a:=fun i : Fin 2 => if i.val=0 then data x else token z x) 1
  refine ⟨?_,fun hi => keep s k (into ?_ cmp)⟩
  · rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
    · rcases twoCases (f 0) with h₀|h₀
      · have e := hit 0
        rw [h₀] at e
        exact e
      have l : Enters (data x) (token z u) := by
        have e := hit 0
        rw [h₀] at e
        exact e
      have r : Enters (token z x) (data u) := by
        rcases twoCases (f 1) with h₁|h₁
        · have e := hit 1
          rw [h₁] at e
          exact e
        exact absurd (inj 0 1 (h₀.trans h₁.symm)) (by decide)
      cases x with
      | bare | blue => exact (noLong s k r).elim
      | one xs => exact (noToken h.1 s u l).elim
    rcases twoCases i with rfl|rfl
    · exact into left dive
    exact (noToken (bodyHas s _) s u dive).elim
  cases x with
  | bare | blue => exact right
  | one => simp [rank] at hi

theorem recover (s : Setup p q a (unary B w) y)
    (h : Inputs a (unary B w) x) (k : Inputs a (unary B w) u)
    (cmp : Enters (body (unary B w) x) (body (unary B w) u)) :
    Enters (raw x) (raw u) := by
  obtain ⟨dat,r⟩ := extract s h k cmp
  cases x with
  | bare => exact k.1
  | blue X no =>
    cases u with
    | bare => exact (ELOne.notLeaf (into (green no) dat)).elim
    | blue Y free =>
      exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => dat⟩)
    | one ys => exact absurd (r rfl) (by simp [rank])
  | one xs =>
    cases u with
    | bare => exact (ELOne.notLeaf dat).elim
    | blue Y no => exact (no (into h.1 dat)).elim
    | one ys => exact dat

theorem fee (s : Setup p q a z y) (x : Obj) (t : Nat) (lo : 2 ≤ t)
    (cap : (raw x).nodes.length ≤ t) : (body z x).nodes.length ≤ t+4 := by
  have eq : (body z x).nodes.length =
      1 + ((data x).nodes.length + (token z x).nodes.length) := by
    rw [body,fork,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ]
  rw [eq]
  have small : (leaf B).nodes.length = 1 := rfl
  cases x with
  | bare => rw [data,token,s.size,small]; omega
  | blue X no =>
    rw [data,token,s.size]
    rw [raw,unary,GoucherSize.sizeGraft] at cap
    simp [List.finRange,List.ofFn_succ] at cap
    omega
  | one xs =>
    rw [data,token,small]
    omega

#print axioms recover
end TreeThree.T5Short
