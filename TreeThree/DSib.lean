import TreeThree.DSibView
import TreeThree.DSibSize

/-! One code serves all nine fourth-move rows that force sibling
marks within each branch. The d spare vertices are terminal zeros at
the root. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes DModel
open Small (E)
open DGoal (Eligible Works Safe siblings)

noncomputable def code (d : Nat) (T : Small.Bi) := real ((plan T).code d)

theorem fee {p : Small.Bi} (m : p ∈ siblings) (T : Small.Bi) (h : Eligible p T)
    (d : Nat) (hd : d < 22) : (code d T).n ≤ 22*T.n + 21 := by
  have bound := (plan T).cost d
  unfold EChain.amt at bound
  rw [selected m h,DModel.size h.1] at bound
  change ((plan T).code d).nodes.length ≤ _
  omega

theorem reflection {p : Small.Bi} (m : p ∈ siblings) (S : Small.Bi) (hs : Eligible p S)
    (T : Small.Bi) (ht : Eligible p T) (d : Nat) (_hd : d < 22) (e : Nat) (_he : e < 22)
    (cmp : E (code d S) (code e T)) : E S T := by
  have h := Plan.reflect (s:=plan S) (t:=plan T) (d:=d) (e:=e)
    ((NativeBranches.exact ..).mpr cmp)
  rw [selected m hs,selected m ht] at h
  obtain ⟨a⟩ := (DModel.original hs.1).1
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp h
  obtain ⟨c⟩ := (DModel.original ht.1).2
  exact ⟨c.comp (b.comp a)⟩

theorem good (T : Small.Bi) (d : Nat) : Safe (code d T) :=
  DModel.safe ((plan T).mark d) ((plan T).limited d)

theorem works {p : Small.Bi} (m : p ∈ siblings) : Works p code :=
  ⟨fee m,fun T _ _ _ lt _ => (plan T).grow lt,reflection m,fun T _ d _ => good T d⟩

#print axioms reflection
#print axioms works
end TreeThree.DSib
