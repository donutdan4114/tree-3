import TreeThree.JointWarmArms

/-! Use two distinct two-vertex extensions of the upper star.
Their cost agrees but the root arities differ. This buys enough
turns to start the long payload at allowance seven. -/
noncomputable section
namespace TreeThree.JointWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize tip tipSize up upSize upIn project)
open StarWarm (A B J opening leaves fitsA high graft price noLarger more noSmall mapped)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Play cost Match)
open TrioMore (Three)
variable {k s : Nat} {T U V W W' : Tree 1} {x : Trio}

def Run (k s : Nat) (P : Tree 1 → Tree 1 → Prop) : Prop :=
  ∃ ws, Play s ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
    ∀ z ∈ ws, ∃ T W, z = row k T W ∧ Middle k T ∧ Upper k W ∧ P T W

theorem Run.add {P : Tree 1 → Tree 1 → Prop} (r : Run k (s+1) P) (hk : 6 ≤ k)
    (t : Middle k T) (w : Upper k W) (fit : cost (row k T W) ≤ s)
    (miss : ∀ V W', P V W' → E T V → E W W' → False) :
    Run k s (fun V W' => V = T ∧ W' = W ∨ P V W') := by
  obtain ⟨ws,p,l,h⟩ := r
  refine ⟨row k T W::ws,⟨fit,?_,p⟩,l.trans (Nat.le_succ _),?_⟩
  · intro z m e
    obtain ⟨V,W',rfl,v,u,a⟩ := h z m
    exact (back hk t w v u e).elim (miss V W' a)
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,_,rfl,t,w,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨V,W',rfl,v,u,a⟩ := h z m
  exact ⟨_,_,rfl,v,u,.inr a⟩

theorem cancel (e : Match (row k (graft k T) W) (row k (graft k V) W)) : E T V := by
  have eq (S) : row k S W = TagTail.put ![J k,J k,W] 1 S := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq,eq] at e
  exact StarWarm.reflect (Second.putCancel e)

def Rest (k : Nat) (T W : Tree 1) :=
  W = up (B k) ∧ ¬ E (up (J k)) T

theorem start (hk : 6 ≤ k) : Run k (3*k+8+7) (Rest k) := by
  obtain ⟨us,ok,len,low⟩ := StarWarm.payload
  let f (V : Tree 1) := row k (graft k V) (up (B k))
  have p : Play (3*k+8+7) (us.map f) := by
    refine mapped (f:=f) (i:=3*k+8) (fun e => cancel e) ?_ ok (by omega)
    intro V
    rw [show f V = ![J k,graft k V,up (B k)] from rfl,cost3,jSize,price,upSize,bSize]
    omega
  refine ⟨_,p,by rw [List.length_map]; exact len,?_⟩
  intro z m
  obtain ⟨V,h,rfl⟩ := List.mem_map.mp m
  have miss : ¬ E (A k) V := fun e =>
    (low V h).2 (ProfileTrees.law.trans (more (by omega : 7 ≤ k+1)) e)
  have t : Middle k (graft k V) :=
    ⟨(MixedWarm.kitY hk).hit V (low V h).1,noLarger miss⟩
  exact ⟨_,_,rfl,t,above hk,rfl,fun e =>
    StarWarm.noStem miss (ProfileTrees.law.trans (RayShape.extend (high _ _)) e)⟩

theorem different (k : Nat) : ¬ E (up (up (B k))) (side k) := by
  intro e
  have eq : (up (up (B k))).n = (side k).n := by rw [upSize,upSize,side,price]; omega
  have bad : 2 ≤ 1 := RayShape.arity (TrioNext.reverse e eq) eq.le
  omega

theorem rows (hk : 6 ≤ k) : ∃ P, Run k (3*k+8+2) P := by
  have t := mid hk
  have u := above hk
  have v := u.raise hk
  have z : ¬ E (larger k) (B k) := noSmall (by rw [larger,bushSize,bSize]; omega)
  have dive {W} (e : E (larger k) (up W)) : E (larger k) W :=
    SecondLift.branchDive (by omega : 2 ≤ k+3) e
  have r := start hk
  have r := r.add hk t (extra hk) (by rw [row,cost3,jSize,side,price,bSize]; omega) (by
    rintro _ _ ⟨rfl,_⟩ _ e
    exact noSmall (by rw [upSize,side,price]; omega) e)
  have r := r.add hk t v (by rw [row,cost3,jSize,upSize,upSize,bSize]; omega) (by
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,_⟩) _ e
    · exact different k e
    exact noSmall (by simp only [upSize]; omega) e)
  have r := r.add hk t (v.raise hk) (by rw [row,cost3,jSize,upSize,upSize,upSize,bSize]; omega)
    (by
      rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,_⟩) _ e
      · exact noSmall (by simp only [upSize]; omega) e
      · exact noSmall (by rw [upSize,upSize,upSize,side,price]; omega) e
      exact noSmall (by simp only [upSize]; omega) e)
  have r := r.add hk (t.raise hk) u (by rw [row,cost3,jSize,upSize,upSize,jSize,bSize]; omega)
    (by
      have n : ¬ E (up (J k)) (J k) := noSmall (by rw [upSize]; omega)
      rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,b⟩) e _
      · exact n e
      · exact n e
      · exact n e
      exact b e)
  have r := r.add hk t (fresh hk) (by rw [row,cost3,jSize,larger,bushSize]; omega) (by
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,_⟩) _ e
    · exact z (dive e)
    · exact z (dive (dive (dive e)))
    · exact z (dive (dive e))
    · exact StarWarm.avoid (by omega : 1+1 < k+3) z e
    exact z (dive e))
  exact ⟨_,r⟩

#print axioms Run.add
#print axioms cancel
#print axioms start
#print axioms different
#print axioms rows
end TreeThree.JointWarm
end
