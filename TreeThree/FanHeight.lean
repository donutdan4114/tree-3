import TreeThree.FanNative

/-! Three possible locations for a long comb relative to a maximum-degree witness. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

private theorem raised (hd : 1 ≤ d) {p : Fin d → Fin m}
    (inj : Function.Injective p) (hit : ∀ i, Enters (arms d j edge i) (f (p i)))
    (i : Fin m) (tall : Enters T (f i)) :
    Enters (crown d j T) (graft 0 f) := by
  let z : Fin d := ⟨0,hd⟩
  let s := Equiv.swap (p z) i
  have base : Enters edge (f (p z)) := by simpa [arms,z] using hit z
  refine (constructorLaw ..).mpr (.inl ⟨rfl,s ∘ p,fun a b e => inj (s.injective e),?_⟩)
  intro a
  by_cases e : a = z
  · subst a
    simp only [Function.comp_apply,s,Equiv.swap_apply_left]
    exact tall
  have ne : a.val ≠ 0 := fun q => e (Fin.ext q)
  have m : arms d j T a = arms d j edge a := by simp only [arms,if_neg ne]
  by_cases u : p a = i
  · rw [Function.comp_apply,u,show s i = p z from Equiv.swap_apply_right ..]
    unfold arms
    rw [if_neg ne]
    split
    · exact base
    exact leafAt _
  rw [m,Function.comp_apply,show s (p a) = p a from
    Equiv.swap_apply_of_ne_of_ne (fun h => e (inj h)) u]
  exact hit a

def TrioTest (d j m k : Nat) (T : Mono) : Prop :=
  Enters (packed k (D d j)) T ∨ Enters (crown d j (packed m leaf)) T ∨
    Enters (pair (D d j) (packed m leaf)) T

theorem TrioTest.map (v : TrioTest d j m k T) (e : Enters T U) : TrioTest d j m k U :=
  v.imp (fun a => compose a e) (Or.imp (fun a => compose a e) (fun a => compose a e))

private theorem fork {g : Fin n → Mono} (p : Fin n) (strong : Enters (packed (m+k) leaf) (g p))
    (hit : Enters (D d j) (graft 0 g))
    (hd : 1 ≤ d)
    (ih : Enters (D d j) (g p) → TrioTest d j m (k+1) (graft 0 g)) :
    TrioTest d j m (k+1) (graft 0 g) := by
  have tall := compose (belowPacked leaf (Nat.le_add_right m k)) strong
  rcases (constructorLaw ..).mp hit with ⟨_,q,a,b⟩|⟨i,z⟩
  · exact .inr (.inl (raised hd (p:=q) (fun {_ _} => a _ _) b p tall))
  by_cases l : i = p
  · subst i; exact ih z
  exact .inr (.inr (underPair i p l z tall))

theorem hit (hd : 1 ≤ d) (T : Mono) (m k : Nat) (h : Enters (packed (m+k) leaf) T)
    (a : Enters (D d j) T) : TrioTest d j m k T := by
  cases k with
  | zero => exact .inl a
  | succ k =>
    obtain ⟨n,g,l,r⟩ := splitMono T
    have sz (i) := (shrink g i).trans_le (embSize r)
    have big := compose h l
    have b := compose a l
    rw [Nat.add_succ,packed] at big
    apply TrioTest.map _ r
    rcases (constructorLaw ..).mp big with ⟨_,q,inj,u⟩|⟨i,z⟩
    · have tall : Enters (packed (m+k) leaf) (g (q (NativeComb.zero true))) :=
        u (NativeComb.zero true)
      apply fork (k:=k) _ tall b hd
      intro sub
      have small := hit hd _ m k tall sub
      rcases small with v|v|v
      · exact .inl (underPair _ (q ⟨1,Nat.lt_succ_self 1⟩)
          (fun e => (by decide : NativeComb.zero true ≠ ⟨1,Nat.lt_succ_self 1⟩) (inj _ _ e))
          v (leafAt _))
      · exact .inr (.inl (enterChild _ g _ v))
      exact .inr (.inr (enterChild _ g _ v))
    · have old : Enters (packed (m+(k+1)) leaf) (g i) := z
      have tall : Enters (packed (m+k) leaf) (g i) :=
        compose (belowPacked _ (by omega)) old
      apply fork i tall b hd
      intro sub
      exact (hit hd _ m (k+1) old sub).map (enterChild _ g i (ident _))
termination_by T.nodes.length
decreasing_by all_goals apply sz

theorem packedEq (k) : NativeChartBounds.dense k = packed k leaf := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold NativeChartBounds.dense at *
    rw [List.replicate_succ,NativeComb.tree,ih,packed]

theorem height (hd : 1 ≤ d) (h : Enters (NativeChartBounds.dense (6*k+5)) T)
    (a : Enters (D d j) T) : TrioTest d j (3*k+2) (3*k+2) T := by
  rw [packedEq] at h
  exact hit hd T _ _ (compose (belowPacked _ (by omega)) h) a

#print axioms TrioTest.map
#print axioms hit
#print axioms packedEq
#print axioms height
end TreeThree.FanCut
end
