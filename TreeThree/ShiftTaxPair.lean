import TreeThree.ShiftTaxGuard

/-! The innermost replay starts with a single blue leaf. Attaching a
green game on the other arm never creates two independent blue arms. -/
namespace TreeThree.ShiftTax
open TreeResearch GlobalExchange GoucherRuns SafePair
open NativeBranches (real Enters)
open NativeAddresses (present)
open SafeGrowth (gain replay rise strict)
open EChain (tag)
open MarkerGrowth (iterate)
open Hyper (Layer op gainFast seedRich)
open TaxLeap (start chargeFee)
open DiagonalNext (widen times avoid inside)

def Single := Layer Plain pairMark

theorem plainLow {T : Small.Bi} (h : Plain T) : SafeGrowth.Low T := by
  refine ⟨h.1, avoid h.2 ?_⟩
  apply (NativeBranches.exact ..).mpr
  rw [← Patterns.realize_eq,← Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem singleWrap {T : Small.Bi} (a : Single T) (U : Tree 1) : Single (wrap T U) := by
  have b := TaxLeap.Guard.bareWrap (T:=T) ⟨plainLow a.1,a.1.2⟩ U
  refine ⟨⟨b.1.1,b.2⟩,?_⟩
  have clear : ¬ Enters (tag 0) (FundingShapes.pureC (present U)) := by
    intro h
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
    have bad : FundingShapes.C = FundingShapes.B := f.label (0 : Fin 1)
    contradiction
  intro e
  have cmp : Enters pairMark (pair (data T) (present U)) :=
    (NativeBranches.exact ..).mpr e
  rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,k⟩
  · obtain ⟨j,eq⟩ := Finite.surjective_of_injective (f:=f)
      (fun {_ _} => inj _ _) 1
    have v := sub j
    rw [eq] at v
    exact clear v
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact (inside a.1.1 a.2) k
  exact clear (EJ.into (DiagonalNext.contains (by decide : 0 < 2) _) k)

theorem liftSingle {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Single) :
    gain n ≤ peak (t+3) Single := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Single).1
  obtain ⟨ys,play,more,tr⟩ := replay (k:=t+3) (x:=1) ok
    (fun T m => (all T m).1.1) (by decide) (by omega)
  have hi := (peakSpec (t+3) Single).2 ys play (by
    intro Y m
    obtain ⟨T,v,U,rfl⟩ := tr Y m
    exact singleWrap (all T v) U)
  have enough : gain xs.length ≤ ys.length := more (by intro e; rw [e] at len; simp at len; omega)
  rcases Nat.eq_or_lt_of_le (show n ≤ xs.length by omega) with e|lt
  · rw [e]; exact enough.trans hi
  exact (strict lt).le.trans (enough.trans hi)

theorem singleton : 1 ≤ peak 8 Single := by
  let z := real (EChain.tag 0)
  have hp : DGoal.Safe z := DModel.safe (EChain.self _) (DModel.limitedTag (by decide))
  have free (k : Nat) (hk : 0 < k) : DiagonalNext.Avoid (EChain.tag k) z := by
    intro e
    have := EChain.mono ((NativeBranches.exact ..).mpr e)
    rw [EChain.tagSize,EChain.tagSize] at this
    omega
  have p : Single z := by
    refine ⟨⟨hp,free 1 (by decide)⟩,?_⟩
    intro e
    have := EChain.mono ((NativeBranches.exact ..).mpr e)
    change pairMark.nodes.length ≤ (tag 0).nodes.length at this
    rw [markerSize,EChain.tagSize] at this
    omega
  exact (peakSpec 8 Single).2 [z] ⟨by decide,by simp,trivial⟩ (by intro T h; simp at h; exact h.symm ▸ p)

theorem supply (n : Nat) : n ≤ peak (start n) Single := by
  suffices n+1 ≤ peak (start n) Single by omega
  induction n with
  | zero => exact singleton
  | succ n ih =>
    rw [show start (n+1)=start n + 3 by unfold start; omega]
    exact (rise _).trans_le (liftSingle (by omega) ih)

variable {n d : Nat}

theorem inner (lo : 21 ≤ n) (cut : d < n) (r : Nat) :
    iterate (op n d gain) r n ≤ peak (start n+chargeFee n d pairMark 3*r) Plain := by
  have h : Plan n d Plain gain pairMark 3 :=
    ⟨guarded _,limited,by rw [markerSize]; decide,
      Nat.le_refl _,gainFast,seedRich (by omega),supply n,fun pos has => liftSingle pos has⟩
  have z := promote lo cut h (realize lo cut h)
  exact widen (fun y => y.1) (times z.grows z.play (by omega) z.seed r)


#print axioms singleWrap
#print axioms inner
end TreeThree.ShiftTax
