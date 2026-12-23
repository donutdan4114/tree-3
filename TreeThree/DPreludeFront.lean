import TreeThree.DPreludeFan

/-! The five terms on turns 5 through 9 enforce a shorter tail,
then less depth above the long marker, then shorter side branches. -/
namespace TreeThree.DPrelude
open NativeBranches FundingShapes EJPrelude TreeResearch

def pair (X : Bi) := frame (fun _ : Fin 1 => X)

variable {X Y T : Bi} {t n : Nat} {P : Bi → Prop}

private theorem pairOrder (ok : Tiny Y) (cmp : Enters (pair X) (pair Y)) : Enters X Y := by
  obtain ⟨_,_,sub⟩ := frameMatch (fun _ => ok) cmp
  exact sub 0

private theorem above (cmp : Enters (M 3) (unary C T)) : Enters (M 3) T := by
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨_,dive⟩
  · contradiction
  exact dive

private theorem notHigh (cmp : Enters (M 3) high) : False := by
  have bad : 3 ≤ 2 := markerOrder (above (above cmp))
  omega

private theorem add (X : Bi) (fit : X.nodes.length ≤ t) (rest : Run (t+1) n P)
    (sep : ∀ T, P T → ¬Enters X T) :
    Run t (n+1) (fun T => T=X ∨ P T) := by
  obtain ⟨xs,ok,len,form⟩ := rest
  refine ⟨X::xs,⟨fit,fun T h => sep T (form T h),ok⟩,by rw [List.length_cons,len],?_⟩
  exact fun T h => Or.imp_right (form T) (List.mem_cons.mp h)

private theorem tooBig (le : 4 < X.nodes.length) : ¬Enters X (M 2) :=
  fun cmp => (Nat.not_le_of_lt le) ((EChain.mono cmp).trans (markerSize 2).le)

private theorem pairRows (lo : 1 < X.nodes.length) (h : Rows 6 T) : ¬Enters (pair X) T := by
  rcases h with rfl|⟨b,_,c,rfl⟩
  · exact tooBig (by rw [pair,frameSize]; omega)
  exact pairStop lo

private def Body (T : Bi) := T=pair (M 0) ∨ T=pair (green 2) ∨ T=pair (green 1) ∨ Rows 6 T

private theorem middle : Run 7 124 Body := by
  have last := add (t:=9) (pair (green 1)) (by decide : 7≤9) rows
    (fun _ h => pairRows (by decide : 1<2) h)
  have before := add (t:=8) (pair (green 2)) (Nat.le_refl 8) last (by
    intro T h
    rcases h with rfl|h
    · exact fun cmp => (by decide : ¬3≤2) (EChain.mono (pairOrder (.stem 1 (by decide)) cmp))
    exact pairRows (by decide : 1<3) h)
  exact add (t:=7) (pair (M 0)) (Nat.le_refl 7) before (by
    intro T h
    rcases h with rfl|rfl|h
    · exact fun cmp => EChain.blue_not_stem _ 2 (pairOrder (.stem 2 (by decide)) cmp)
    · exact fun cmp => EChain.blue_not_stem _ 1 (pairOrder (.stem 1 (by decide)) cmp)
    exact pairRows (by decide : 1<2) h)

private theorem bodyCases (h : Body T) :
    T = M 2 ∨ ∃ n, ∃ xs : Fin n → Bi, T = frame xs ∧ ∀ i, Tiny (xs i) := by
  rcases h with rfl|rfl|rfl|h
  · exact .inr ⟨1,_,rfl,fun _ => .marked⟩
  · exact .inr ⟨1,_,rfl,fun _ => .stem 2 (by decide)⟩
  · exact .inr ⟨1,_,rfl,fun _ => .stem 1 (by decide)⟩
  rcases h with h|⟨b,_,c,rfl⟩
  · exact .inl h
  · exact .inr ⟨_,_,rfl,tipsTiny _ _⟩

private theorem highRaw : Raw high := by
  refine ⟨afterStem _ (markerAfter 2) 2,?_,?_⟩
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨_,sub⟩
    · contradiction
    rcases (constructorLaw ..).mp sub with ⟨eq,_⟩|⟨_,dive⟩
    · contradiction
    exact noBlocker 2 dive
  apply (constructorLaw ..).mpr
  refine .inr ⟨0,?_⟩
  exact (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)

private theorem firstRaw : Raw (M 3) := by
  refine ⟨markerAfter _,noBlocker _,?_⟩
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ h => h,fun _ => ?_⟩
  exact (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)

theorem raw : Run 5 126 Raw := by
  have rest := add (t:=6) high (Nat.le_refl 6) middle (by
    intro T h
    rcases bodyCases h with rfl|⟨_,_,rfl,ok⟩
    · exact tooBig (by decide : 4<6)
    exact noHigh ok)
  have all := add (t:=5) (M 3) (Nat.le_refl 5) rest (by
    intro T h
    rcases h with rfl|h
    · exact notHigh
    rcases bodyCases h with rfl|⟨_,_,rfl,ok⟩
    · exact tooBig (Nat.lt_succ_self 4)
    exact noExtra ok)
  obtain ⟨xs,ok,len,form⟩ := all
  refine ⟨xs,ok,len,?_⟩
  intro T h
  rcases form T h with rfl|rfl|h
  · exact firstRaw
  · exact highRaw
  rcases bodyCases h with rfl|⟨_,_,rfl,good⟩
  · exact ⟨markerAfter _,noBlocker _,EChain.self _⟩
  exact frameRaw good

#print axioms raw
end TreeThree.DPrelude
