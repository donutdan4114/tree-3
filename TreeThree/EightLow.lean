import TreeThree.EightFrame

/-! Three blue leaves protect the unmarked data. Every comparison
of such a tree with a marked image must dive past both new roots.
It can only reach a retained arm of the old tree. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open Mixed (low)
variable {A K w X Y : Bi}

theorem divePair (h : Enters (low A) (pair X Y)) :
    Enters (low A) X ∨ Enters (low A) Y := by
  rcases (constructorLaw ..).mp h with ⟨_,f,inj,_⟩|⟨i,dive⟩
  · have := NativeChildren.finiteInjection f inj
    omega
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact .inl dive
  exact .inr dive

theorem tooBig (blue : Has A) (lim : X.nodes.length ≤ 4) : ¬ Enters (low A) X := by
  intro cmp
  have l := (EChain.mono cmp).trans lim
  rw [MixedLow.size] at l
  have one : 1 ≤ A.nodes.length := EChain.mono blue
  omega

theorem reach (sz : K.nodes.length = 3) (blue : Has A) (f : Frame (unary B w) K)
    (cmp : Enters (low A) f.pack) : Enters A f.orig := by
  obtain ⟨i,h⟩ := MixedLow.dive f.pure cmp
  cases i using Fin.cases with
  | zero => exact (tooBig blue (X:=K) (by omega) h).elim
  | succ j =>
    cases j using Fin.cases with
    | succ j => exact (f.pure j (into blue (into (MixedLow.insert A) h))).elim
    | zero =>
      change Enters (low A) f.side.code at h
      rw [Frame.orig]
      cases e : f.side with
      | empty =>
        rw [e,Slot.code] at h
        exact (tooBig blue (X:=leaf B) (by decide) h).elim
      | normal m _ _ _ =>
        rw [e,Slot.code] at h
        rcases divePair h with bad|yes
        · exact (tooBig blue (X:=leaf B) (by decide) bad).elim
        exact into (MixedLow.insert A) (into yes
          (rootChild (a:=arms (unary B w) (arms m f.xs)) (Fin.succ 0)))
      | extra =>
        rw [e,Slot.code] at h
        split at h
        · exact (tooBig blue (X:=unary C K) (by rw [T5.unarySize]; omega) h).elim
        rcases divePair h with bad|bad
        · exact (tooBig blue (X:=K) (by omega) bad).elim
        exact (tooBig blue (X:=leaf B) (by decide) bad).elim

#print axioms reach
end TreeThree.Eight
