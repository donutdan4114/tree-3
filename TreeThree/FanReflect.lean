import TreeThree.FanWritten

/-! Read comparisons of written frames. An entire code entering a
child forces a genuine recursive slot. At alignment, the high slots
and the header recover the two parts of the child injection. -/
namespace TreeThree.FanCut
open NativeComb (Mono ident compose)
open NativeBranches (Enters constructorLaw)
open CompilerMarkers (enterChild embSize)
variable {m d j h : Nat} {p : Fin m → Mono} {s : State d j h p} {X Y U V : Mono}

theorem Written.reflect (a : Written s X U) (b : Written s Y V) (e : Enters U V) :
    Enters X Y := by
  induction b generalizing X U with
  | @make Y n k r g R L G W _ into mode cover label _ pad _ _ ih =>
    have realSlot {T Z : Mono} (w : Written s T Z) (i : Fin r) (hit : Enters Z (G i)) :
        ∃ u, R i = some u ∧ Enters T (g u) := by
      cases eq : R i with
      | none =>
        rw [pad _ eq] at hit
        exact (Nat.not_le_of_lt w.info.big (embSize hit)).elim
      | some u => exact ⟨u,rfl,ih _ _ eq w hit⟩
    by_cases dive : ∃ i, Enters U (row k G (header d s.A s.B W) i)
    · obtain ⟨i,u⟩ := dive
      have lt := highSlot label.rank.2.1 (compose a.info.hit u)
      rw [rowIn lt] at u
      obtain ⟨z,_,sub⟩ := realSlot a _ u
      exact compose (enterChild _ g z sub) into

    cases a with
    | @make _ n' l t f R' L' F W' out _ mode' cover' label' list' pad' step' _ =>
      obtain ⟨_,q,inj,all⟩ := ((constructorLaw ..).mp e).resolve_right dive
      have first (i : Fin t) : Enters s.C (F i) := by
        cases eq : R' i with
        | none => rw [pad' _ eq]; exact ident _
        | some v => exact (step' _ _ eq).info.hit
      have large := bigD s.hd (compose s.da (compose s.ab label'.rank.1))
      obtain ⟨_,same,⟨v,vi,sub⟩,head⟩ :=
        frameMatch s.ha s.an mode' mode first label.rank.2.1 large
          (q:=q) (fun _ _ => inj _ _) all
      subst t
      apply compose out
      refine compose (cover'.align cover vi ?_ ?_) into
      · intro z i u
        exact realSlot (step' z i u) _ (sub z)
      intro z p i u
      exact label'.read label (head (list' z _ u)) z p i u

#print axioms Written.reflect
end TreeThree.FanCut
