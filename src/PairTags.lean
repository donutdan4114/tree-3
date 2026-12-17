import MarkerRank
namespace PairTags
open NativeBranches NativeComb CompilerMarkers MarkerRank

def arm (d h n : Nat) := MarkerRank.stem n (marker d h)

theorem armSize (d h n : Nat) : (arm d h n).nodes.length=n+(marker d h).nodes.length :=
  stemSize ..

theorem armReflect {d h i j : Nat} (e : Enters (arm d h i) (arm d h j)) : i≤j := by
  have bound := embSize e; rw [armSize,armSize] at bound; omega

theorem armContains (d h n : Nat) : Enters (marker d h) (arm d h n) := intoStem ..

theorem armAvoid {d : Nat} (large : 2≤d) (h n : Nat) : ¬Enters (marker d (h+1)) (arm d h n) := by
  intro e; have bad := (markerOrder d (h+1) h).mp ((throughStem large h n _).mp e); omega

def triKids (a b c : Mono) (i : Fin 3) := if i.val=0 then a else if i.val=1 then b else c
def tri (a b c : Mono) := graft 0 (triKids a b c)

theorem triSize (a b c : Mono) : (tri a b c).nodes.length=1+a.nodes.length+b.nodes.length+c.nodes.length := by
  simp [tri,triKids,sizeGraft,List.finRange,List.ofFn_succ]; omega

theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have lt := i.isLt
  by_cases z : i.val=0
  · exact Or.inl (Fin.ext z)
  by_cases o : i.val=1
  · exact Or.inr (Or.inl (Fin.ext o))
  · exact Or.inr (Or.inr (Fin.ext (by change i.val=2; omega)))

theorem triChild₀ {s a b c : Mono} (e : Enters s a) : Enters s (tri a b c) :=
  enterChild _ (triKids a b c) 0 e
theorem triChild₁ {s a b c : Mono} (e : Enters s b) : Enters s (tri a b c) :=
  enterChild _ (triKids a b c) 1 e
theorem triChild₂ {s a b c : Mono} (e : Enters s c) : Enters s (tri a b c) :=
  enterChild _ (triKids a b c) 2 e

def item (d h K i : Nat) (P : Mono) := tri P (arm d h i) (arm d h (2*K-i))

theorem itemSize {K i : Nat} (hi : i<K) (d h : Nat) (p : Mono) :
    (item d h K i p).nodes.length=1+p.nodes.length+2*(marker d h).nodes.length+2*K := by
  rw [item,triSize,armSize,armSize]; omega

theorem itemContains (d h K i : Nat) (p : Mono) : Enters (marker d h) (item d h K i p) :=
  triChild₁ (armContains ..)

theorem itemAvoid {d : Nat} (large : 3<d) (K h i : Nat) {p : Mono} (safe : ¬Enters (marker d h) p) :
    ¬Enters (marker d (h+1)) (item d h K i p) := by
  intro e
  obtain ⟨j,cmp⟩ := forcedDive _ _ _ _ large e
  rcases cases3 j with rfl|rfl|rfl
  · exact avoidUp (by omega : 0<d) (by omega : h≤h+1) safe cmp
  · exact armAvoid (by omega) h i cmp
  · exact armAvoid (by omega) h _ cmp

/-- If the source's last two slots both avoid target slot zero, a native
injective assignment of three children has only two possible forms. -/
theorem slots {f : Fin 3 → Fin 3} (inj : ∀ i j, f i=f j → i=j) (a : f 1≠0) (b : f 2≠0) :
    f 0=0 ∧ ((f 1=1 ∧ f 2=2) ∨ (f 1=2 ∧ f 2=1)) := by
  have ne {i j : Fin 3} (diff : i≠j) : f i≠f j := fun h => diff (inj i j h)
  have n01 := ne (by decide : (0:Fin 3)≠1)
  have n02 := ne (by decide : (0:Fin 3)≠2)
  have n12 := ne (by decide : (1:Fin 3)≠2)
  rcases cases3 (f 0) with z|z|z <;> rcases (cases3 (f 1)).resolve_left a with o|o <;>
    rcases (cases3 (f 2)).resolve_left b with t|t <;> simp_all

theorem typeReflect {K i j : Nat} (hi : i<K) (hj : j<K)
    (cmp : (i≤j ∧ 2*K-i≤2*K-j) ∨ (i≤2*K-j ∧ 2*K-i≤j)) : i=j := by omega

/-- Reflection at ternary items, for all widths and all address-tree payloads.
No order or alignment condition on the native embedding is assumed. -/
theorem itemReflect {d h K i j : Nat} {p q : Mono} (hi : i<K) (hj : j<K)
    (safe : ¬Enters (marker d h) q)
    (e : Enters (item d h K i p) (item d h K j q)) :
    i=j ∧ Enters p q := by
  let a := arm d h i; let b := arm d h (2*K-i)
  let c := arm d h j; let z := arm d h (2*K-j)
  rcases (constructorLaw 0 0 (triKids p a b) (triKids q c z)).mp e with ⟨_,f,inj,children⟩|⟨v,dive⟩
  · have no₁ : f 1≠0 := by
      intro bad; have cmp := children 1; rw [bad] at cmp
      exact safe (compose (armContains ..) cmp)
    have no₂ : f 2≠0 := by
      intro bad; have cmp := children 2; rw [bad] at cmp
      exact safe (compose (armContains ..) cmp)
    obtain ⟨zero,perm⟩ := slots inj no₁ no₂
    have payload := children 0; rw [zero] at payload
    refine ⟨typeReflect hi hj ?_,payload⟩
    have one := children 1; have two := children 2
    rcases perm with ⟨o,t⟩|⟨o,t⟩ <;> rw [o] at one <;> rw [t] at two
    · exact Or.inl ⟨armReflect one,armReflect two⟩
    · exact Or.inr ⟨armReflect one,armReflect two⟩
  · rcases cases3 v with rfl|rfl|rfl
    · exact False.elim (safe (compose (itemContains d h K i p) dive))
    · have cap := embSize dive
      change (item d h K i p).nodes.length≤(arm d h j).nodes.length at cap
      rw [itemSize hi,armSize] at cap; omega
    · have cap := embSize dive
      change (item d h K i p).nodes.length≤(arm d h (2*K-j)).nodes.length at cap
      rw [itemSize hi,armSize] at cap; omega

#print axioms itemReflect
#print axioms itemAvoid
end PairTags
