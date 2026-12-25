import TreeThree.AfterSpikeFirst

/-! After the spike pair, the common small component leaves exactly
two spare vertices over the least middle tree in its partner. Either
the root has full degree with one four-vertex child, or a proper
subtree receives the least middle tree. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child tip tipIn chain bush up upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves)
open UnaryWarm (jSize)
open QuadPhase (Trio)
open MixOrder (Both)
open PairStart (Big row aa ff dd)
open StrictSeeds (spike)
open Inside (m0 Rest)
open TrioNext (Opt)
variable {n d : Nat} {T V : Tree 1} {x : Trio} {xs : List Trio}

/-- The first four choices are grafts, then three unary extensions
and the least middle tree with a tip beside it. -/
def partner (n : Nat) : Fin 8 → Tree 1 :=
  ![m0 n, graft (n+1) (chain 3), graft (n+1) (up (bush 2)),
    graft (n+1) (fork tip (chain 1)), up (aa (n+1)), up (ff (n+1)),
    up (dd (n+1)), fork (J (n+1)) tip]

theorem partnerSize (n : Nat) (i : Fin 8) : (partner n i).n = n+6 := by
  have all : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [partner,m0,StarWarm.price,forkSize,aa,ff,dd,jSize] <;> omega

/-- At full degree, avoidance of the spike makes all children but
one tips. If every child is a tip any choice of distinguished child works. -/
theorem singleArm {f : Fin (n+2) → Tree 1} (no : ¬ E (spike n) (node f)) :
    ∃ T, E (graft (n+1) T) (node f) ∧ E (node f) (graft (n+1) T) := by
  have choose : ∃ i, (∃ j, 2 ≤ (f j).n) → 2 ≤ (f i).n := by
    by_cases h : ∃ j, 2 ≤ (f j).n
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun a => (h a).elim⟩
  obtain ⟨i,chosen⟩ := choose
  let p := Equiv.swap 0 i
  have small (j : Fin (n+1)) : (f (p j.succ)).n = 1 := by
    have pos := (f (p j.succ)).nonempty
    by_contra ne
    have more : 2 ≤ (f (p j.succ)).n := by omega
    have first : 2 ≤ (f (p 0)).n := by
      rw [show p 0 = i from Equiv.swap_apply_left _ _]
      exact chosen ⟨_,more⟩
    let a := Fin.succ (0 : Fin (n+1))
    let q := Equiv.swap a j.succ
    have zero : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne
      (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))
    have atA : q a = j.succ := Equiv.swap_apply_left _ _
    apply no
    apply align (p ∘ q) (p.injective.comp q.injective)
    intro b
    cases b using Fin.cases with
    | zero =>
      change E (chain 1) (f (p (q 0)))
      rw [zero]
      exact edge first
    | succ b =>
      cases b using Fin.cases with
      | zero =>
        change E (chain 1) (f (p (q a)))
        rw [atA]
        exact edge more
      | succ _ => exact tipIn _
  refine ⟨f (p 0),?_,?_⟩
  · apply align p p.injective
    intro j
    cases j using Fin.cases with
    | zero => exact ProfileTrees.law.refl _
    | succ _ => exact tipIn _
  apply align p.symm p.symm.injective
  intro j
  obtain ⟨a,rfl⟩ := p.surjective j
  rw [p.symm_apply_apply]
  cases a using Fin.cases with
  | zero => exact ProfileTrees.law.refl _
  | succ a => exact RayShape.one (small a)

/-- The four unordered rooted shapes on four vertices. -/
theorem fourVertex (size : T.n = 4) :
    E (bush 3) T ∨ E (chain 3) T ∨ E (up (bush 2)) T ∨ E (fork tip (chain 1)) T := by
  obtain ⟨m,f,_,r,c⟩ := RayShape.split T
  match m with
  | 0 => simp [RayShape.total] at c; omega
  | 1 =>
    rw [RayShape.degOne] at r c
    rw [upSize] at c
    by_cases h : E (bush 2) (f 0)
    · exact .inr (.inr (.inl (ProfileTrees.law.trans (RayShape.extend h) r)))
    have p := RayShape.pathOf h
    rw [show (f 0).n-1 = 2 by omega] at p
    have a := TrioNext.reverse p (by rw [RayShape.chainSize]; omega)
    exact .inr (.inl (ProfileTrees.law.trans (RayShape.extend a) r))
  | 2 =>
    right; right; right
    apply ProfileTrees.law.trans _ r
    have q : ∃ i, 2 ≤ (f i).n := by
      by_contra! none
      have sm (i) : (f i).n = 1 := by have := none i; have := (f i).nonempty; omega
      have := (RayShape.tiny f sm).2
      omega
    obtain ⟨i,h⟩ := q
    let p := Equiv.swap 1 i
    apply align p p.injective
    intro j
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) j with rfl|rfl
    · exact tipIn _
    rw [show p 1 = i from Equiv.swap_apply_left _ _]
    exact edge h
  | m+3 => exact .inl (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)

private theorem beside {f : Fin d → Tree 1} {j : Fin d} (a : 2 ≤ d)
    (hit : E T (f j)) : E (fork T tip) (node f) := by
  let p := Equiv.swap (Fin.castLE a 0) j
  apply align (p ∘ Fin.castLE a) (p.injective.comp (Fin.castLE_injective a))
  intro i
  rcases (by decide : ∀ b : Fin 2, b=0 ∨ b=1) i with rfl|rfl
  · rw [Function.comp_apply,show p (Fin.castLE a 0) = j from Equiv.swap_apply_left _ _]
    exact hit
  exact tipIn _

private theorem below (v : Big (n+1) V) (no : ¬ E (spike n) V) (size : V.n = n+6) :
    ∃ i, E (partner n i) V := by
  obtain ⟨d,f,l,r,c⟩ := RayShape.split V
  rcases project (ProfileTrees.law.trans v.1.1 l) with ⟨p,inj,_⟩|⟨j,a⟩
  · have le : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have z : d = n+2 := by
      by_contra ne
      exact v.1.2 (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)
    subst d
    obtain ⟨T,h,b⟩ := singleArm (f:=f) (fun e => no (ProfileTrees.law.trans e r))
    have fee := Nat.le_antisymm (ProfileTrees.mono h) (ProfileTrees.mono b)
    rw [StarWarm.price] at fee
    have out := ProfileTrees.law.trans h r
    rcases fourVertex (T:=T) (by omega) with u|u|u|u
    · exact ⟨0,ProfileTrees.law.trans (MixedWarm.extend u) out⟩
    · exact ⟨1,ProfileTrees.law.trans (MixedWarm.extend u) out⟩
    · exact ⟨2,ProfileTrees.law.trans (MixedWarm.extend u) out⟩
    exact ⟨3,ProfileTrees.law.trans (MixedWarm.extend u) out⟩
  by_cases h : 2 ≤ d
  · exact ⟨7,ProfileTrees.law.trans (beside h a) r⟩
  have z : d = 1 := by have := j.isLt; omega
  subst d
  have q : j = 0 := Subsingleton.elim _ _
  subst j
  rw [RayShape.degOne] at r c
  rw [upSize] at c
  have sub := ProfileTrees.law.trans (RayShape.upIn _) r
  have t : Big (n+1) (f 0) :=
    ⟨⟨a,fun e => v.1.2 (ProfileTrees.law.trans e sub)⟩,by omega⟩
  rcases StrictSeeds.oneOf t with u|u|u|u
  · exact ⟨6,ProfileTrees.law.trans (RayShape.extend u) r⟩
  · exact (no (ProfileTrees.law.trans u sub)).elim
  · exact ⟨4,ProfileTrees.law.trans (RayShape.extend u) r⟩
  exact ⟨5,ProfileTrees.law.trans (RayShape.extend u) r⟩

theorem partners (v : Big (n+1) V) (no : ¬ E (spike n) V) (size : V.n = n+6) :
    ∃ i, E (partner n i) V ∧ E V (partner n i) := by
  obtain ⟨i,e⟩ := below v no size
  exact ⟨i,e,TrioNext.reverse e ((partnerSize n i).trans size.symm)⟩

theorem eight (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    ∃ i, Both x (row (n+1) (spike n) (partner n i)) := by
  obtain ⟨V,g,v,no,size⟩ := common eq opt
  obtain ⟨i,h,b⟩ := partners v no size
  exact ⟨i,TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) b),
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) h) g.2⟩

#print axioms partnerSize
#print axioms singleArm
#print axioms fourVertex
#print axioms partners
#print axioms eight
end TreeThree.AfterSpike
end
