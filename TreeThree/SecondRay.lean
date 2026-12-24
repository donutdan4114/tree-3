import TreeThree.TagPeakFirst

/-! Two trees can be extended one vertex each while avoiding the same
forbidden tree. If each tree embeds into the other's extension, the
original trees already match. -/
noncomputable section
namespace TreeThree.SecondRay
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child split up upIn upSize extend degOne total tip tipIn)
variable {T S A : Tree 1} {d e : Nat}

def Step (T V : Tree 1) := E T V ∧ V.n = T.n+1

theorem upStep (T) : Step T (up T) := ⟨upIn _,by rw [upSize]; omega⟩

theorem cancel (h : E (up S) (up T)) : E S T := by
  rcases project h with ⟨_,_,sub⟩ | ⟨_,dive⟩
  · exact sub 0
  exact ProfileTrees.law.trans (upIn S) dive

private theorem unary (h : E S (up T)) (no : ¬ E S T) :
    ∃ B, E S (up B) ∧ E (up B) S ∧ S.n = 1+B.n := by
  obtain ⟨k,f,l,r,n⟩ := split S
  rcases project (ProfileTrees.law.trans r h) with ⟨p,inj,_⟩|⟨_,a⟩
  · have few : k ≤ 1 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have pos : 0 < k := by
      by_contra! bad
      obtain rfl : k = 0 := by omega
      have a : node f = tip := congrArg node (funext fun i => i.elim0)
      rw [a] at l
      exact no (ProfileTrees.law.trans l (tipIn T))
    obtain rfl : k = 1 := by omega
    rw [degOne] at l r n
    rw [upSize] at n
    exact ⟨_,l,r,n⟩
  exact (no (ProfileTrees.law.trans l a)).elim

/-- Strip common unary parents until one comparison dives, in which
case that comparison already holds before extension. -/
theorem reciprocalUp {S T : Tree 1} (eq : S.n = T.n) (l : E S (up T)) (r : E T (up S)) : E S T := by
  by_cases a : E S T
  · exact a
  by_cases b : E T S
  · exact TrioNext.reverse b eq.symm
  obtain ⟨B,s,s',bs⟩ := unary l a
  obtain ⟨C,t,t',ct⟩ := unary r b
  have u := ProfileTrees.law.trans (cancel (ProfileTrees.law.trans s' l)) t
  have v := ProfileTrees.law.trans (cancel (ProfileTrees.law.trans t' r)) s
  have h := reciprocalUp (S:=B) (T:=C) (by omega) u v
  exact ProfileTrees.law.trans s (ProfileTrees.law.trans (extend h) t')
termination_by S.n
decreasing_by omega

/-- Place one more leaf at the root. -/
def leaf (f : Fin d → Tree 1) : Fin (d+1) → Tree 1 := Fin.cons tip f

theorem leafStep (f : Fin d → Tree 1) : Step (node f) (node (leaf f)) := by
  constructor
  · apply align Fin.succ (fun {_ _} h => Fin.succ_injective _ h)
    intro i
    simpa [leaf] using ProfileTrees.law.refl (f i)
  rw [total,total,Fin.sum_univ_succ]
  simp [leaf]
  omega

private theorem spare {p : Fin d → Fin (e+1)} (small : d ≤ e) :
    ∃ j, ∀ i, p i ≠ j := by
  by_contra! bad
  have surj : Function.Surjective p := bad
  have h := Fintype.card_le_of_surjective p surj
  rw [Fintype.card_fin,Fintype.card_fin] at h
  omega

private def shift (k : Fin e) : Fin (e+1) → Fin e := Fin.cases k id

private theorem preserve (j : Fin (e+1)) (k : Fin e) (hk : j = 0 ∨ j = k.succ)
    {u v : Fin (e+1)} (hu : u ≠ j) (hv : v ≠ j)
    (same : shift k u = shift k v) : u = v := by
  cases u using Fin.cases <;> cases v using Fin.cases <;>
    simp [shift] at same ⊢ <;> rcases hk with rfl|rfl <;> simp_all

private theorem move (g : Fin e → Tree 1) (k : Fin e) (j : Fin (e+1)) :
    E (leaf g j) (g (shift k j)) := by
  cases j using Fin.cases with
  | zero => simpa [leaf,shift] using tipIn (g k)
  | succ i => simpa [leaf,shift] using ProfileTrees.law.refl (g i)


/-- An embedding using the extra leaf can be rerouted to a spare original
child whenever the source has no more children than the old target. -/
theorem removeLeaf {f : Fin d → Tree 1} {g : Fin e → Tree 1}
    (pos : 0 < e) (small : d ≤ e) (m : E (node f) (node (leaf g))) : E (node f) (node g) := by
  rcases project m with ⟨p,inj,sub⟩|⟨j,a⟩
  · obtain ⟨j,h⟩ := spare (p:=p) small
    obtain ⟨k,hk⟩ : ∃ k : Fin e, j = 0 ∨ j = k.succ := by
      cases j using Fin.cases with
      | zero => exact ⟨⟨0,pos⟩,Or.inl rfl⟩
      | succ k => exact ⟨k,Or.inr rfl⟩
    apply align (fun i => shift k (p i))
    · exact fun {u v} eq => inj (preserve j k hk (h u) (h v) eq)
    exact fun i => ProfileTrees.law.trans (sub i) (move g k _)
  · let k : Fin e := ⟨0,pos⟩
    exact ProfileTrees.law.trans a (ProfileTrees.law.trans (move g k j) (child g _))

theorem positive {f : Fin d → Tree 1} (big : 3 ≤ (node f).n) : 0 < d := by
  by_contra! bad
  obtain rfl : d = 0 := by omega
  simp [total] at big

theorem reciprocalLeaf {f : Fin d → Tree 1} {g : Fin e → Tree 1}
    (p : 0 < d) (q : 0 < e) (eq : (node f).n = (node g).n)
    (l : E (node f) (node (leaf g))) (r : E (node g) (node (leaf f))) :
    E (node f) (node g) := by
  rcases Nat.le_total d e with a|a
  · exact removeLeaf q a l
  exact TrioNext.reverse (removeLeaf p a r) eq.symm

private theorem avoidUp {f : Fin d → Tree 1} (branch : 1 < d)
    (back : E A (node f)) (forth : E (node f) A) (no : ¬ E A T) : ¬ E A (up T) := by
  intro h
  rcases project (ProfileTrees.law.trans forth h) with ⟨p,inj,_⟩|⟨_,a⟩
  · have few : d ≤ 1 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact no (ProfileTrees.law.trans back a)

theorem distinguish {T S A : Tree 1} (hT : 3 ≤ T.n) (eq : S.n = T.n)
    (big : 3 ≤ A.n) (noT : ¬ E A T) (noS : ¬ E A S) :
    ∃ U V, Step T U ∧ Step S V ∧ ¬ E A U ∧ ¬ E A V ∧ (E S U → E T V → E S T) := by
  obtain ⟨a,g,ga,ag,size⟩ := split A
  by_cases branch : 1 < a
  · exact ⟨up T,up S,upStep _,upStep _,avoidUp branch ga ag noT,
      avoidUp branch ga ag noS,reciprocalUp eq⟩
  have pa : 0 < a := positive (f:=g) (by omega)
  obtain rfl : a = 1 := by omega
  obtain ⟨k,f,tf,ft,sz⟩ := split T
  obtain ⟨m,u,su,us,ss⟩ := split S
  have pk : 0 < k := positive (f:=f) (by omega)
  have pm : 0 < m := positive (f:=u) (by omega)
  refine ⟨node (leaf f),node (leaf u),
    ⟨ProfileTrees.law.trans tf (leafStep _).1,(leafStep _).2.trans (by omega)⟩,
    ⟨ProfileTrees.law.trans su (leafStep _).1,(leafStep _).2.trans (by omega)⟩,?_,?_,?_⟩
  · intro h
    have enter := removeLeaf (g:=f) pk pk (ProfileTrees.law.trans ag h)
    exact noT (ProfileTrees.law.trans ga (ProfileTrees.law.trans enter ft))
  · intro h
    have enter := removeLeaf (g:=u) pm pm (ProfileTrees.law.trans ag h)
    exact noS (ProfileTrees.law.trans ga (ProfileTrees.law.trans enter us))
  intro l r
  have both := reciprocalLeaf (f:=u) (g:=f) pm pk (by omega)
    (ProfileTrees.law.trans us l) (ProfileTrees.law.trans ft r)
  exact ProfileTrees.law.trans su (ProfileTrees.law.trans both ft)

theorem plain {T S : Tree 1} (hT : 3 ≤ T.n) (eq : S.n = T.n) :
    ∃ U V, Step T U ∧ Step S V ∧ (E S U → E T V → E S T) := by
  have big := (upStep T).2
  have no {X : Tree 1} (size : X.n = T.n) : ¬ E (up T) X :=
    fun e => by have := ProfileTrees.mono e; omega
  obtain ⟨U,V,a,b,_,_,both⟩ := distinguish (A:=up T) hT eq (by omega) (no rfl) (no eq)
  exact ⟨U,V,a,b,both⟩

#print axioms reciprocalUp
#print axioms removeLeaf
#print axioms reciprocalLeaf
#print axioms distinguish
#print axioms plain
end TreeThree.SecondRay
end
