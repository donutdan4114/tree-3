import TreeThree.DelayMain

/-! Induction on an outside component. Each proper predecessor supplies a stopping rule. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}

/-- A residual of the strict pair game. S is an upward closed family
of components. Any pair with an outside component is permitted. -/
structure Sector (n : Nat) (P : Trio → Prop) (S : Tree 1 → Prop) : Prop where
  hn : 5 ≤ n
  base : ∀ {x}, P x → Remaining n x
  grow : ∀ {T V}, S T → E T V → S V
  spike : S (StrictSeeds.spike n)
  free : ∀ {T V}, Big (n+1) T → Big (n+1) V → ¬ S T → P (row (n+1) T V)
  other : ∀ {x T V}, P x → Both x (row (n+1) T V) →
    Big (n+1) T → Big (n+1) V → E (StrictSeeds.spike n) T → ¬ S V

variable {P : Trio → Prop} {S : Tree 1 → Prop} {H : Tree 1 → Trio → Prop}

def Within (n : Nat) (S : Tree 1 → Prop) (x : Trio) :=
  ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧ S T ∧ S V

/-- From the first proper predecessor onward we only need to rule out H.
Every changed pair and every filler takes the original removed pair. -/
def Freeze (n : Nat) (A : Tree 1) (H : Trio → Prop) (xs : List Trio) :=
  ∀ pre x tail, xs = pre ++ x::tail → Proper n A x → ∀ y ∈ x::tail, ¬ H y

def Limit (n t : Nat) (A : Tree 1) (H : Trio → Prop) (xs : List Trio) :=
  ∀ pre x tail, xs = pre ++ x::tail → Reach n A x →
    reserve ≤ 2*pre.length+t+3 ∧ ∀ y ∈ x::tail, ¬ H y

theorem firstLimit (n t : Nat) (A : Tree 1) (J : Trio → Prop) (xs : List Trio)
    (go : ∀ pre x tail, xs = pre ++ x::tail → Reach n A x →
      (∀ u ∈ pre, ¬ Reach n A u) → reserve ≤ 2*pre.length+t+3 ∧ ∀ y ∈ x::tail, ¬ J y) :
    Limit n t A J xs := by
  intro pre x tail e r
  induction pre using (measure List.length).wf.induction generalizing x tail with
  | h pre ih =>
    by_cases k : ∀ u ∈ pre, ¬ Reach n A u
    · exact go _ _ _ e r k
    push_neg at k
    obtain ⟨u,i,a⟩ := k
    obtain ⟨p,q,rfl⟩ := List.append_of_mem i
    rw [List.append_assoc,List.cons_append] at e
    have lt : p.length < (p ++ u::q).length := by simp
    obtain ⟨l,m⟩ := ih p lt _ _ e a
    exact ⟨by omega,fun y j => m _ (.tail _ (List.mem_append_right _ j))⟩

theorem sectorLimit (b : Sector n P S) {K : Tree 1 → Prop}
    (smaller : ∀ {A D}, K A → Big (n+1) D → E D A → K D)
    (nest : ∀ {A D y}, K A → Big (n+1) D → E D A → H A y → H D y)
    (fire : ∀ {A C pre x tail}, K A → ¬ S A → Big (n+1) A → Big (n+1) C →
      xs = pre ++ x::tail → (∀ u ∈ pre, ¬ Reach n A u) → Both x (row (n+1) A C) →
      Freeze n A (H A) tail → reserve ≤ 2*pre.length+t+3 ∧ ∀ y ∈ x::tail, ¬ H A y)
    (k : K A) (no : ¬ S A) (big : Big (n+1) A) : Limit n t A (H A) xs := by
  induction A using (measure fun T : Tree 1 => T.n).wf.induction with
  | h A ih =>
  apply firstLimit
  rintro pre x tail e ⟨D,C,g,d,c,f⟩ early
  by_cases lt : D.n < A.n
  · have r := ih D lt (smaller k d f) (fun h => no (b.grow h f)) d
    obtain ⟨l,m⟩ := r _ _ _ e ⟨_,_,g,d,c,ProfileTrees.law.refl _⟩
    exact ⟨l,fun y i h => m y i (nest k d f h)⟩
  have := ProfileTrees.mono f
  have rev := TrioNext.reverse f (by omega)
  have w : Both x (row (n+1) A C) :=
    ⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) f (ProfileTrees.law.refl _)),
     TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) rev (ProfileTrees.law.refl _)) g.2⟩
  apply fire k no big c e early w
  rintro p z zs rfl ⟨F,V,j,u,v,a,l⟩
  have r := ih F l (smaller k u a) (fun h => no (b.grow h a)) u
  rw [show pre ++ x::(p ++ z::zs) = (pre ++ x::p) ++ z::zs by simp] at e
  have m := (r _ _ _ e ⟨_,_,j,u,v,ProfileTrees.law.refl _⟩).2
  exact fun y i h => m y i (nest k u a h)

#print axioms firstLimit
#print axioms sectorLimit
end TreeThree.AfterSpike
end
