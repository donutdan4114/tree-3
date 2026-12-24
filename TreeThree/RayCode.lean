import TreeThree.RayNode

/-! Avoiding the three-vertex fork forces a path.
Avoiding the three-vertex path forces a star. -/
noncomputable section
namespace TreeThree.RayShape
open TreeResearch
open ProfileTrees (E)
variable {d n k l : Nat} {T A B : Tree 1}

def tip := node (d:=0) Fin.elim0
def up (A : Tree 1) := node (fun _ : Fin 1 => A)
def bush (d : Nat) := node (fun _ : Fin d => tip)
def chain : Nat → Tree 1
  | 0 => tip
  | m+1 => up (chain m)

def ray (kind : Bool) (k : Nat) : Tree 1 :=
  if kind then chain (k-1) else bush (k-1)

@[simp] theorem tipSize : tip.n = 1 := by simp [tip,total]
@[simp] theorem upSize (A) : (up A).n = 1 + A.n := by simp [up,total]
@[simp] theorem bushSize (d) : (bush d).n = 1+d := by simp [bush,total]
@[simp] theorem chainSize (d) : (chain d).n = 1+d := by
  induction d with
  | zero => exact tipSize
  | succ d ih => rw [chain,upSize,ih]; omega

theorem size (kind : Bool) {k : Nat} (h : 1 ≤ k) : (ray kind k).n = k := by
  cases kind <;> simp [ray] <;> omega

theorem tipIn (A) : E tip A := by
  obtain ⟨_,_,_,v,_⟩ := split A
  exact ProfileTrees.law.trans (align Fin.elim0 (fun {i} => i.elim0) (fun i => i.elim0)) v

theorem one (h : T.n = 1) : E T tip := TrioNext.reverse (tipIn _) (tipSize.trans h.symm)

theorem extend (h : E A B) : E (up A) (up B) :=
  align id Function.injective_id (fun _ => h)

theorem upIn (T) : E T (up T) := child (fun _ : Fin 1 => T) 0

theorem chainMono (le : k ≤ l) : E (chain k) (chain l) := by
  induction l,le using Nat.le_induction with
  | base => exact ProfileTrees.law.refl _
  | succ _ _ ih => exact ProfileTrees.law.trans ih (upIn _)

theorem anyBush (f : Fin d → Tree 1) (le : k ≤ d) : E (bush k) (node f) :=
  align (Fin.castLE le) (fun {_ _} h => Fin.ext (congrArg (Fin.val (n:=d)) h)) (fun _ => tipIn _)

theorem mono (kind : Bool) {k l : Nat} (_h : 1 ≤ k) (le : k ≤ l) :
    E (ray kind k) (ray kind l) := by
  cases kind
  · exact anyBush _ (Nat.sub_le_sub_right le 1)
  · exact chainMono (Nat.sub_le_sub_right le 1)

theorem banFork (n : Nat) : ¬ E (bush 2) (chain n) := by
  induction n with
  | zero => intro h; have a := ProfileTrees.mono h; simp [chain] at a
  | succ n ih =>
    intro h
    rw [chain] at h
    rcases project h with ⟨p,inj,_⟩|⟨i,e⟩
    · have a : 2 ≤ 1 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    · exact ih e

theorem banPath (n : Nat) : ¬ E (chain 2) (bush n) := by
  intro h
  change E (up (chain 1)) (bush n) at h
  rcases project h with ⟨p,inj,g⟩|⟨i,e⟩
  · have a : (chain 1).n ≤ tip.n := ProfileTrees.mono (g 0)
    simp at a
  · have a : (chain 2).n ≤ tip.n := ProfileTrees.mono e
    simp at a

theorem kindEq {a b : Bool} {k l : Nat} (h : 3 ≤ k) (e : E (ray a k) (ray b l)) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (banFork _ (ProfileTrees.law.trans (mono false (by decide : 1 ≤ 3) h) e)).elim
  · exact (banPath _ (ProfileTrees.law.trans (mono true (by decide : 1 ≤ 3) h) e)).elim
  · rfl

theorem degOne (f : Fin 1 → Tree 1) : node f = up (f 0) :=
  congrArg node (funext fun i => congrArg f (Subsingleton.elim i 0))

theorem edge (h : 2 ≤ T.n) : E (chain 1) T := by
  obtain ⟨d,f,_,v,s⟩ := split T
  have p : 0 < d := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simp [total] at s
    omega
  apply ProfileTrees.law.trans _ v
  exact align (fun _ => ⟨0,p⟩) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => tipIn _)

theorem tiny (f : Fin d → Tree 1) (h : ∀ i, (f i).n = 1) :
    E (node f) (bush d) ∧ (node f).n = 1+d := by
  exact ⟨align id Function.injective_id (fun i => one (h i)),by simp [total,h]⟩

theorem starOf (ban : ¬ E (chain 2) T) : E T (bush (T.n-1)) := by
  obtain ⟨d,f,u,v,s⟩ := split T
  have t : ∀ i, (f i).n = 1 := by
    intro i
    have pos := (f i).nonempty
    by_contra n
    exact ban (ProfileTrees.law.trans
      (align (fun _ => i) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => edge (T:=f i) (by omega))) v)
  obtain ⟨e,a⟩ := tiny f t
  rw [show T.n-1=d by omega]
  exact ProfileTrees.law.trans u e

theorem pathOf {T : Tree 1} (ban : ¬ E (bush 2) T) : E T (chain (T.n-1)) := by
  obtain ⟨d,f,u,v,s⟩ := split T
  match d with
  | 0 =>
    simp [total] at s
    rw [s]
    exact one s
  | 1 =>
    have r := child f 0
    have a := pathOf (T:=f 0) (fun e => ban
      (ProfileTrees.law.trans e (ProfileTrees.law.trans r v)))
    have b := (f 0).nonempty
    rw [degOne,upSize] at s
    rw [degOne] at u
    rw [show T.n-1=(f 0).n-1+1 by omega,chain]
    exact ProfileTrees.law.trans u (extend a)
  | _+2 => exact (ban (ProfileTrees.law.trans (anyBush f (by omega)) v)).elim
termination_by T.n
decreasing_by have := smaller f 0; omega

theorem below {kind : Bool} {k : Nat} {T : Tree 1}
    (h : E T (ray kind k)) : E T (ray kind T.n) := by
  cases kind
  · exact starOf (fun e => banPath _ (ProfileTrees.law.trans e h))
  · exact pathOf (fun e => banFork _ (ProfileTrees.law.trans e h))

#print axioms below
#print axioms kindEq

end TreeThree.RayShape
end
