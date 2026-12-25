import TreeThree.AfterSpikeCodeTerminal
import TreeThree.AfterSpikeLiftGroup

/-! One ancestor lift for separated codes on the spike-free domain.
The two marked groups force their children to match independently
of how many children each root originally had. -/
noncomputable section
namespace TreeThree.AfterSpikeLift
open TreeResearch
open ProfileTrees (E)
open RayShape (node child align up upIn upSize)
open StarWarm (B J)
open GuardPair (fork)
open Inside (Safe)
open PairStart (Big)
open AfterSpikeCode (Input)

structure Facts (n : Nat) (G : Tree 1) (cap : Nat) (T : Tree 1) : Prop where
  safe : Safe n T
  big : Big (n+1) T
  price : T.n ≤ cap
  forked : ∃ X Y, T = fork X Y
  depth : E (up (up G)) T
  ceiling : ¬ E (up (up (up G))) T
  avoids : ∀ {W : Fin (n+2) → Tree 1}, E G (node W) → ¬ E (node W) G → ¬ E (node W) T

variable {n a b c s : Nat} {T V P G : Tree 1} {f : Tree 1 → Tree 1}

private def View (n : Nat) (T : Tree 1) (a b : Nat) (h : Fin (a+b) → Tree 1) :=
  a ≤ n ∧ b ≤ n ∧ a+b ≤ n+2 ∧ E T (node h) ∧ E (node h) T ∧ T.n = (node h).n

private theorem view (hn : 5 ≤ n) (T : Tree 1) :
    ∃ (a b : Nat) (h : Fin (a+b) → Tree 1), ¬ E (B (n+1)) T → View n T a b h := by
  by_cases ban : ¬ E (B (n+1)) T
  · obtain ⟨d,h,l,r,sz⟩ := RayShape.split T
    have bd : d ≤ n+2 := by
      by_contra! bad
      exact ban (ProfileTrees.law.trans (RayShape.anyBush h bad) r)
    obtain ⟨a,b,ha,hb,eq⟩ : ∃ a b, a ≤ n ∧ b ≤ n ∧ d = a+b :=
      ⟨min d n,d-n,by omega,by omega,by omega⟩
    subst d
    exact ⟨a,b,h,fun _ => ⟨ha,hb,bd,l,r,sz⟩⟩
  exact ⟨0,0,fun _ => T,fun h => (ban h).elim⟩

private theorem lower {h : Fin (a+b) → Tree 1} (v : View n T a b h)
    (u : Input n (up P) T) (i) : Input n P (h i) := by
  have sub := ProfileTrees.law.trans (child h i) v.2.2.2.2.1
  refine ⟨fun e => u.1 (ProfileTrees.law.trans e sub),
    fun e => u.2.1 (ProfileTrees.law.trans e sub),fun e => ?_⟩
  exact u.2.2 (ProfileTrees.law.trans (align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)) v.2.2.2.2.1)

private theorem cost {h : Fin (a+b) → Tree 1} (v : View n T a b h)
    (ok : ∀ i, (f (h i)).n ≤ c*(h i).n + s) :
    (code a b G (f ∘ h)).n ≤ c*(T.n-1)+(n+2)*s+2*G.n+3 := by
  obtain ⟨_,_,le,_,_,sz⟩ := v
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ok i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at sum
  rw [codeSize,sz,RayShape.total,Nat.add_sub_cancel_left]
  simp only [Function.comp_apply]
  have := Nat.mul_le_mul_right s le
  omega

private theorem large (safe : Safe n T) (hit : E (J (n+1)) G) (depth : E (up (up G)) T) :
    Big (n+1) T := by
  have seen := ProfileTrees.law.trans (upIn G) (ProfileTrees.law.trans (upIn _) depth)
  refine ⟨⟨ProfileTrees.law.trans hit seen,safe.1⟩,?_⟩
  have a := ProfileTrees.mono hit
  have b := ProfileTrees.mono depth
  rw [UnaryWarm.jSize] at a
  rw [upSize,upSize] at b
  omega

/-- The construction preserves every degree-(n+2) omission common to
the marker and all child codes on the restricted domain. -/
theorem liftFull (hn : 5 ≤ n) (safe : Safe n G) (hit : E (J (n+1)) G)
    (good : ∀ X, Input n P X → Safe n (f X) ∧ ¬ E G (f X) ∧ (f X).n ≤ c*X.n+s)
    (back : ∀ X Y, Input n P X → Input n P Y → E (f X) (f Y) → E X Y) :
    ∃ g : Tree 1 → Tree 1,
      (∀ T, Input n (up P) T → Facts n G (c*(T.n-1)+(n+2)*s+2*G.n+3) (g T)) ∧
      (∀ T V, Input n (up P) T → Input n (up P) V → E (g T) (g V) → E T V) ∧
      (∀ W : Fin (n+2) → Tree 1, ¬ E (node W) G →
        (∀ X, Input n P X → ¬ E (node W) (f X)) →
        ∀ T, Input n (up P) T → ¬ E (node W) (g T)) := by
  choose a b h v using view hn
  let g (T : Tree 1) := code (a T) (b T) G (f ∘ h T)
  have keep (W : Fin (n+2) → Tree 1) (small : ¬ E (node W) G)
      (miss : ∀ X, Input n P X → ¬ E (node W) (f X)) (T) (u : Input n (up P) T) :
      ¬ E (node W) (g T) := by
    have w := v T u.1
    exact codeOmit hn w.1 w.2.1 small (fun i => miss _ (lower w u i))
  refine ⟨g,?_,?_,keep⟩
  · intro T u
    have w := v T u.1
    have ok (i) := good _ (lower w u i)
    have clear : Safe n (g T) := codeSafe hn w.1 w.2.1 safe (fun i => (ok i).1)
    have depth : E (up (up G)) (g T) := codeDepth ..
    refine ⟨clear,large clear hit depth,cost w (fun i => (ok i).2.2),
      ⟨_,_,rfl⟩,depth,codeCeiling (fun i => (ok i).2.1),?_⟩
    intro W cmp small
    exact keep W small (fun X m e => (good X m).2.1 (ProfileTrees.law.trans cmp e)) T u
  intro T V u w e
  have l := v T u.1
  have r := v V w.1
  obtain ⟨p,inj,cmp⟩ := matchesAtRoot
    (f:=f ∘ h T) (g:=f ∘ h V) (fun i => (good _ (lower r w i)).2.1) e
  have sub := align (f:=h T) (g:=h V) p inj (fun i =>
    back _ _ (lower l u i) (lower r w (p i)) (cmp i))
  exact ProfileTrees.law.trans l.2.2.2.1 (ProfileTrees.law.trans sub r.2.2.2.2.1)

theorem lift (hn : 5 ≤ n) (safe : Safe n G) (hit : E (J (n+1)) G)
    (good : ∀ X, Input n P X → Safe n (f X) ∧ ¬ E G (f X) ∧ (f X).n ≤ c*X.n+s)
    (back : ∀ X Y, Input n P X → Input n P Y → E (f X) (f Y) → E X Y) :
    ∃ g : Tree 1 → Tree 1,
      (∀ T, Input n (up P) T → Facts n G (c*(T.n-1)+(n+2)*s+2*G.n+3) (g T)) ∧
      (∀ T V, Input n (up P) T → Input n (up P) V → E (g T) (g V) → E T V) := by
  obtain ⟨g,ok,r,_⟩ := liftFull hn safe hit good back
  exact ⟨g,ok,r⟩

#print axioms liftFull
#print axioms lift
end TreeThree.AfterSpikeLift
end
