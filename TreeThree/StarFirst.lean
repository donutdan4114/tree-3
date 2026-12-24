import TreeThree.StarFirstHook

/-! For the two unary forbidden shapes, every child of the root
lies on a chain ordered by size. Record the children as rows.
For the asymmetric fork, use the hook representation. Each case
gives an order-reflecting projection of cost one less than the tree. -/
namespace TreeThree.StarFirst
open TreeResearch NativeBranches FundingShapes EJ
open Young (Part below mass Play)
open Small (E)
open MarkedNext (SameTree)
open MultiOrder (Only)
open DModel (Obj raw)
open DPrelude (green)
open T5 (forkTop)
open Shift (Payload)
open NineCover (pos)

variable {T U : Small.Bi} {A D X Y : Bi} {u : Obj} {n m t : Nat}
  {a : Fin n → Bi} {b : Fin m → Bi} {xs : List Small.Bi}

private theorem absent {p : Small.Bi} (c : ¬ Has X) (no : ¬ Enters A X)
    (eq : E (real (unary B A)) p) : ¬ E p (real (unary B X)) := by
  intro e
  have sub := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans eq e)
  rcases (constructorLaw ..).mp sub with ⟨_,_,_,hit⟩|⟨_,d⟩
  · exact no (hit 0)
  exact c (into (hasRoot _) d)

theorem childOrder (h : Payload A) (x : ¬ Has X) (y : ¬ Has Y)
    (a : ¬ Enters A X) (b : ¬ Enters A Y) (le : X.nodes.length ≤ Y.nodes.length) :
    Enters X Y := by
  rcases h with rfl|rfl
  · exact PayloadOrder.reflect (.inr rfl) x y (absent x a T5.stars.avoid)
      (absent y b T5.stars.avoid) le
  exact PayloadOrder.reflect (.inl rfl) x y (absent x a T5.chain.avoid)
    (absent y b T5.chain.avoid) le

def rows (a : Fin n → Bi) : Part := ⟨n,fun i => (a i).nodes.length,fun _ => pos _⟩

def Branches (A : Bi) (p : Part) (T : Small.Bi) :=
  ∃ n, ∃ a : Fin n → Bi, (∀ i, ¬ Has (a i)) ∧ (∀ i, ¬ Enters A (a i)) ∧
    p = rows a ∧ SameTree (graft C a) T

def Stems (p : Part) (T : Small.Bi) :=
  ∃ X, ¬ Has X ∧ Hook p X ∧ SameTree X T

def Chart (B : Bi) (r : Part → Small.Bi → Prop) :=
  (∀ T, Only 1 T → ¬ E (real B) T → ∃ p, r p T ∧ 1 + mass p = T.n) ∧
  (∀ {p q T U}, r p T → r q U → below p q → E T U)

theorem branchChart (h : Payload A) : Chart (unary C A) (Branches A) := by
  constructor
  · intro T c no
    obtain ⟨x,g,eq⟩ := greenObj c
    cases x with
    | bare => exact (g (EChain.self _)).elim
    | blue => exact (g (hasRoot _)).elim
    | @one n us =>
      let a := fun i => raw (us i)
      refine ⟨rows a,⟨n,a,children (a:=a) g,?_,rfl,eq⟩,
        (GoucherSize.sizeGraft C a).symm.trans eq.size⟩
      intro i e
      exact no (ProfileTrees.law.trans
        ((NativeBranches.exact ..).mp (SevenArms.rise (xs:=a) (i:=i) e)) eq.1)
  rintro p q T U ⟨n,a,x,c,rfl,e⟩ ⟨m,b,y,d,rfl,f⟩ ⟨g,inj,le⟩
  have sub : Enters (graft C a) (graft C b) :=
    (constructorLaw ..).mpr (.inl ⟨rfl,g,fun _ _ k => inj k,
      fun i => childOrder h (x i) (y _) (c i) (d _) (le i)⟩)
  exact ProfileTrees.law.trans e.2
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp sub) f.1)

theorem stemChart : Chart skew Stems := by
  constructor
  · intro T c no
    obtain ⟨x,g,eq⟩ := greenObj c
    have miss : ¬ Enters skew (raw x) :=
      fun e => no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) eq.1)
    obtain ⟨p,h⟩ : ∃ p, Hook p (raw x) := by
      rcases broomForm x g miss with e|⟨a,b,e⟩
      · rw [e]
        exact ⟨_,.zero⟩
      rw [e]
      exact ⟨_,.pos a b⟩
    exact ⟨p,⟨_,g,h,eq⟩,h.size.trans eq.size⟩
  rintro p q T U ⟨X,_,x,e⟩ ⟨Y,g,y,f⟩ le
  have sub := (NativeBranches.exact ..).mp (Hook.order x y le g)
  exact ProfileTrees.law.trans e.2 (ProfileTrees.law.trans sub f.1)

theorem replay {R : Part → Small.Bi → Prop} (h : Chart A R)
    (ok : TreeLegal (t+1) xs) (all : ∀ U ∈ xs, Only 1 U ∧ ¬ E (real A) U) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ p ∈ ys, ∃ T ∈ xs, R p T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨p,r,sz⟩ := h.1 _ (all T (.head _)).1 (all T (.head _)).2
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨p::ys,⟨?_,?_,leg⟩,by simp only [List.length_cons,len],?_⟩
    · have := ok.1
      omega
    · intro q m le
      obtain ⟨U,k,s⟩ := each q m
      exact ok.2.1 U k (h.2 r s le)
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,r⟩
    obtain ⟨U,k,s⟩ := each q m
    exact ⟨U,.tail _ k,s⟩

theorem project (ok : TreeLegal 4 (T::xs)) (all : ∀ U ∈ T::xs, Only 1 U)
    (bad : ¬ SameTree star T) : ∃ ys, Play 4 ys ∧ ys.length = xs.length := by
  have applyChart {B : Bi} {R : Part → Small.Bi → Prop} (chart : Chart B R)
      (e : E T (real B)) : ∃ ys, Play 4 ys ∧ ys.length = xs.length := by
    obtain ⟨ys,leg,len,_⟩ := replay (t:=4) chart ok.2.2 (fun U m =>
      ⟨all U (.tail _ m),fun d => ok.2.1 U m (ProfileTrees.law.trans e d)⟩)
    exact ⟨ys,leg,len⟩
  rcases starts (all T (.head _)) ok.1 bad with ⟨A,h,e⟩|e
  · exact applyChart (branchChart h) e
  exact applyChart stemChart e

theorem nonstar (opt : QuadPhase.OptimalGreen (T::xs)) (bad : ¬ SameTree star T) :
    ∃ ys, Play 4 ys ∧ ys.length = xs.length :=
  project opt.1 opt.2.1 bad

#print axioms branchChart
#print axioms stemChart
#print axioms project
#print axioms nonstar
end TreeThree.StarFirst
