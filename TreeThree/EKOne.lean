import TreeThree.EKOneBudget
import TreeThree.EFunded

/-! The first K continuation is strictly dominated. A prefix of
361 moves containing 101 pays for 61 copies of each later term. -/
namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open Small (E hit path)
open Opening (after score)
open OpeningHC (E₀ D)
open OpeningFour (residual)
open BinaryNative (top)
open EFunded (Eligible)
open scoped Classical

def Recorded (T : Small.Bi) := ∃ r, expand r = before (plan T)

theorem unrecorded {T : Small.Bi} (ht : Eligible P T) (h : ¬ Recorded T) :
    ¬ Large (EChain.raw (EChain.view (top T))) := by
  intro e
  have ok := clean ht.1 ht.2
  have big : Large (before (plan T)) := into e (planSpec T).2
  apply h
  unfold Recorded
  generalize plan T = s at *
  cases s with
  | pure k => exact ⟨.pure k,rfl⟩
  | mixed x =>
    obtain ⟨t,eq⟩ := shape (x:=x) ok big
    exact ⟨.mixed t,eq⟩

noncomputable def form (d : Nat) (T : Small.Bi) :=
  if h : Recorded T then package d h.choose else guarded d (EChain.view (top T))

noncomputable def code (d : Nat) (T : Small.Bi) := real (form d T)

theorem strict (T : Small.Bi) {d e : Nat} (lt : d < e) : (code d T).n < (code e T).n := by
  change EChain.amt (form d T) < EChain.amt (form e T)
  unfold form
  split <;> simp only [packageSize,guardedSize] <;> omega

theorem fee {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    (code d T).n ≤ 7*T.n+d := by
  change EChain.amt (form d T) ≤ _
  rw [form]
  split
  · rename_i h
    have n : EChain.amt (expand h.choose) = T.n := by
      rw [h.choose_spec]
      exact planSize ht
    rw [packageSize]
    have := budget h.choose
    omega
  exact guardBudget ht _

private theorem comp {S T U : Small.Bi} (a : E S T) (b : E T U) : E S U := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨g.comp f⟩

theorem reflection {S T : Small.Bi} {d e : Nat} (hs : after hit E₀ S) (ht : after hit E₀ T)
    (_ns : ¬ E P S) (nt : ¬ E P T) (cmp : E (code d S) (code e T)) : E S T := by
  have h : Enters (form d S) (form e T) := (NativeBranches.exact ..).mpr cmp
  unfold form at h
  split at h <;> split at h
  · rename_i a b
    have orig := packaged h
    rw [a.choose_spec,b.choose_spec] at orig
    exact comp (original hs).1 (comp ((NativeBranches.exact ..).mp orig) (original ht).2)
  · rename_i a b
    exact (noDown (unrecorded ⟨ht,nt⟩ b) e (into (hasDown a.choose d) h)).elim
  · rename_i a b
    exact (noUp b.choose e (into (hasUp (EChain.mark hs) d) h)).elim
  exact comp (EChain.original hs).1
    (comp ((NativeBranches.exact ..).mp (guardedReflect h)) (EChain.original ht).2)

theorem accepts {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) : after hit D (code d T) := by
  rw [code,form]
  split
  · exact packageAfter _ _
  exact guardedAfter ht _

theorem avoid {T : Small.Bi} (ht : Eligible P T) (d : Nat) : ¬ E (path 1 0 1) (code d T) := by
  have first : E (real up) (path 1 0 1) := by
    rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  have last : E (real down) (path 1 0 1) := by
    rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  rw [code,form]
  intro e
  split at e
  · exact noUp _ _ ((NativeBranches.exact ..).mpr (comp first e))
  rename_i no
  exact noDown (unrecorded ht no) d ((NativeBranches.exact ..).mpr (comp last e))

theorem bound : 361 + 61 * residual P ≤ score hit D := by
  apply EFunded.transfer (P:=P) (c:=61) (extra:=60) code (by decide) (by decide)
  · intro T h d hd
    have := fee h.1 d
    omega
  · exact fun T _ _ _ lt _ => strict T lt
  · exact fun _ a _ b _ _ _ _ => reflection a.1 b.1 a.2 b.2
  exact fun _ h d _ => ⟨accepts h.1 d, avoid h d⟩

theorem discard : 1 + residual P ≤ score hit D := by
  have := bound
  omega

#print axioms fee
#print axioms reflection
#print axioms accepts
#print axioms avoid
#print axioms bound
#print axioms discard
end TreeThree.EKOne
