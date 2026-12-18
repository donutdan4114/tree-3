import TreeThree.SpinePlay

/-! Vary the number of long blue arms at the bottom. Changing the
number of rows cannot compensate for a drop in this count. -/
namespace TreeThree.Spine
open FundingShapes NativeBranches GoucherShape GoucherReflect
open NativeComb (Mono)
open MarkerGrowth (iterate)

variable {a b c d e : Nat} {X : Mono} {S T : Bi}

private theorem noGreenLeaf : ¬ Enters (pureC X) (leaf B) := by
  rintro ⟨g⟩
  have root : At (pureC X) [] [] := X.root
  have h : g.f [] ∈ ([[]] : List Address) := g.valid root
  have img := List.mem_singleton.mp h
  have lab := g.label root
  rw [img] at lab
  have : B = C := lab
  contradiction

/-- A long blue arm and the all-green payload both need the unique
continuation of a row. Hence a body with a long arm must reach the
target body, no matter how many rows intervene. -/
private theorem bodyLong (ht : Shape c e T) (cmp : Enters (body a b X) T) :
    a ≤ c := by
  by_cases small : a = 0
  · omega
  induction ht with
  | bottom => exact (bodyOrder (by omega) cmp).1
  | @step e U n ht ih =>
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
    · have forced (i : Fin (a+b+1)) (h : ¬ Enters (kids a b X i) (leaf B)) :
          (f i).val = n := by
        have sub := hit i
        rw [arms] at sub
        split at sub
        · exact (h sub).elim
        omega
      let i : Fin (a+b+1) := ⟨0,by omega⟩
      let j := Fin.last (a+b)
      have left : (f i).val = n := by
        apply forced
        rw [kids,if_pos (show i.val < a by dsimp [i]; omega)]
        exact noLeaf (Nat.succ_pos _)
      have right : (f j).val = n := by
        apply forced
        rw [kids,if_neg (show ¬j.val < a by simp [j]),
          if_neg (show ¬j.val < a+b by simp [j])]
        exact noGreenLeaf
      have eq : i.val = j.val := congrArg Fin.val (inj i j (Fin.ext (left.trans right.symm)))
      simp only [i,j,Fin.val_last] at eq
      omega
    · rw [arms] at dive
      split at dive
      · exact (noLeaf (Nat.succ_pos _) dive).elim
      exact ih dive

theorem longCount (hs : Shape a d S) (ht : Shape c e T) (cmp : Enters S T) :
    a ≤ c := by
  induction hs with
  | bottom => exact bodyLong ht cmp
  | step _ _ ih => exact ih (lowerArm cmp)

noncomputable def H (x : Nat) := D x x

/-- Two successive depths with the same long count pay for both the
next input and the next depth. -/
theorem pair (k x t : Nat) (pos : 1 ≤ x) (fit : 2*k+4*x+6 ≤ t) :
    ∃ xs, Run t xs ∧ 4*H x ≤ xs.length ∧ ∀ T∈xs, ∃ d, Shape k d T := by
  obtain ⟨us,first,len,form⟩ := realize k (x+1) x (t-2*k) (by omega)
  obtain ⟨vs,second,more,after⟩ := realize k x x (t+us.length-2*k) (by omega)
  have full := DecimalExchange.join (TreeResearch.relax first (show 2*k+(t-2*k) ≤ t by omega))
    (TreeResearch.relax second (by omega)) (by
      intro S hs T ht cmp
      have := depth (form S hs) (after T ht) cmp
      omega)
  refine ⟨_,full,?_,?_⟩
  · have : D x x ≤ D (x+1) x := level (Nat.le_succ x) pos
    rw [List.length_append]
    unfold H
    omega
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact ⟨_,form T h⟩
    · exact ⟨_,after T h⟩

/-- Each time a long arm is removed, restart with an entirely new
number of rows. The last pair uses only short blue arms. -/
theorem resets (k x t : Nat) (pos : 1 ≤ x) (fit : 2*k+4*x+6 ≤ t) :
    ∃ xs, Run t xs ∧ 4*iterate H (k+1) x ≤ xs.length ∧
      ∀ T∈xs, ∃ j d, j ≤ k ∧ Shape j d T := by
  induction k generalizing x t with
  | zero =>
    obtain ⟨us,ok,len,form⟩ := pair 0 x t pos fit
    refine ⟨us,ok,len,?_⟩
    intro T h
    obtain ⟨d,hd⟩ := form T h
    exact ⟨0,d,Nat.le_refl _,hd⟩
  | succ k ih =>
    obtain ⟨us,ok,len,form⟩ := pair (k+1) x t pos fit
    have rise : x ≤ H x := grows x x
    obtain ⟨vs,good,longer,after⟩ := ih (H x) (t+us.length) (by omega) (by omega)
    have full := DecimalExchange.join ok good (by
      intro S hs T ht cmp
      obtain ⟨d,h⟩ := form S hs
      obtain ⟨j,e,le,q⟩ := after T ht
      have := longCount h q cmp
      omega)
    refine ⟨_,full,by rw [List.length_append,iterate]; omega,?_⟩
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨d,hd⟩ := form T h
      exact ⟨k+1,d,Nat.le_refl _,hd⟩
    · obtain ⟨j,e,le,q⟩ := after T h
      exact ⟨j,e,by omega,q⟩

#print axioms longCount
#print axioms resets
end TreeThree.Spine
