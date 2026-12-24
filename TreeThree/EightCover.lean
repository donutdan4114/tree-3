import TreeThree.Seventh
import TreeThree.ShiftOne

/-! Eight possible forests after removing single-arm covers.
The two smaller forests can be tested separately by exchanging turns. -/
namespace TreeThree.EightCover
open NativeBranches FundingShapes EJ
open Small (E hit)
open T5 (arms frame pair)
open OpeningAD (first second)

variable {p Y T : Small.Bi} {z w X A : Bi} {n : Nat}

inductive Candidate where
  | gg | bg | ggg | bgg | gg_g | b_gg | bg_g | gb_g
  deriving DecidableEq

def two (x y : Bi) := arms x (fun _ : Fin 1 => y)
def three (x : Bi) := arms x (two (leaf C) (leaf C))

def shape (z : Bi) : Candidate → Bi
  | .gg => frame z (two (leaf C) (leaf C))
  | .bg => frame z (two (leaf B) (leaf C))
  | .ggg => frame z (three (leaf C))
  | .bgg => frame z (three (leaf B))
  | .gg_g => frame z (two (unary C (leaf C)) (leaf C))
  | .b_gg => frame z (two (leaf B) (unary C (leaf C)))
  | .bg_g => frame z (two (unary B (leaf C)) (leaf C))
  | .gb_g => frame z (two (unary C (leaf B)) (leaf C))

theorem small (size : z.nodes.length = 4) (u : Candidate) :
    (shape z u).nodes.length = if u = .gg ∨ u = .bg then 7 else 8 := by
  cases u <;> rw [shape,T5.frameSize size] <;> decide

private theorem greenNoBlue : ¬ Enters (leaf C) (leaf B) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨j,_⟩
  · contradiction
  exact j.elim0

private theorem noLeaves {xs : Fin n → Bi} (size : z.nodes.length = 4)
    (i : Fin n) (green : Enters (leaf C) (xs i)) :
    ¬ E (real (frame z xs)) (Seven.leaves z 0 0) := by
  intro e
  have a := (NativeBranches.exact ..).mpr
    (show E (real (frame z xs)) (real (SixClass.twoSides z 0 0)) from e)
  unfold SixClass.twoSides at a
  simp only [ite_self] at a
  obtain ⟨f,_,sub⟩ := T5.frameMatch size (fun _ => DPrelude.Tiny.blue) a
  exact greenNoBlue (into green (sub i))

theorem noBack (size : z.nodes.length = 4) (u : Candidate) :
    ¬ E (real (shape z u)) (Seven.leaves z 0 0) := by
  cases u <;> rw [shape] <;> apply noLeaves size 1 <;>
    first | exact EChain.self _ | exact SevenArms.up _

private theorem edge (sz : X.nodes.length = 2) :
    ∃ a b, Enters (unary a (leaf b)) X := by
  let U := real X
  have len : U.n = 2 := sz
  let i : Fin U.n := ⟨0,by omega⟩
  let j : Fin U.n := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  obtain ⟨s,t,above⟩ : ∃ s t, Small.Above U s t := by
    by_cases e : U.meet i j = i
    · exact ⟨i,j,e,ne⟩
    exact ⟨U.meet i j,i,OpeningMark.meetLeft ..,e⟩
  have toEdge (a b : Fin 2) : E (real (unary a (leaf b))) (Small.edge a b) := by
    rcases EJPrelude.twoCases a with rfl|rfl <;>
      rcases EJPrelude.twoCases b with rfl|rfl <;>
      rw [←Patterns.realize_eq] <;> exact Alphabet.fits_iff.mp (by decide +kernel)
  exact ⟨U.colour s,U.colour t,(NativeBranches.exact ..).mpr
    (ProfileTrees.law.trans (toEdge _ _) (Small.edge_iff.mpr ⟨s,t,rfl,rfl,above⟩))⟩

private theorem greenEdge (clear : ¬ Has X) (sz : X.nodes.length = 2) :
    Same (unary C (leaf C)) X := by
  obtain ⟨a,b,e⟩ := edge sz
  have ab : a = C := (EJPrelude.twoCases a).resolve_left (by
    intro eq
    subst a
    have h : Has (unary 0 (leaf b)) :=
      (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
    exact clear (into h e))
  subst a
  have bc : b = C := (EJPrelude.twoCases b).resolve_left (by
    intro eq
    subst b
    exact clear (into (SevenArms.up _) e))
  subst b
  exact ⟨e,SevenArms.rev e sz.symm⟩

private theorem blueEdge (blue : Has X) (clean : Shift.Clean X) (sz : X.nodes.length = 2) :
    Same (unary B (leaf C)) X ∨ Same (unary C (leaf B)) X := by
  obtain ⟨a,b,e⟩ := edge sz
  rcases EJPrelude.twoCases a with rfl|rfl <;> rcases EJPrelude.twoCases b with rfl|rfl
  · exact (clean.1.1 e).elim
  · exact .inl ⟨e,SevenArms.rev e sz.symm⟩
  · exact .inr ⟨e,SevenArms.rev e sz.symm⟩
  exact (EChain.blue_not_stem _ 1 (into blue (SevenArms.rev e sz.symm))).elim

private theorem greenLeaf (clear : ¬ Has X) (sz : X.nodes.length = 1) :
    Same (leaf C) X := ⟨DModel.green clear,SevenArms.rev (DModel.green clear) sz.symm⟩

private theorem pairEq {u v : Bi} {xs : Fin 2 → Bi}
    (a : Same u (xs 0)) (b : Same v (xs 1)) (z : Bi) :
    Same (frame z (two u v)) (frame z xs) := by
  have each (i : Fin 2) : Same (two u v i) (xs i) := by
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact a
    exact b
  exact ⟨MixedOrder.frameEnter ⟨id,Function.injective_id,fun i => (each i).1⟩ _,
    MixedOrder.frameEnter ⟨id,Function.injective_id,fun i => (each i).2⟩ _⟩

private theorem swapEq {u v : Bi} {xs : Fin 2 → Bi}
    (a : Same u (xs 1)) (b : Same v (xs 0)) (z : Bi) :
    Same (frame z (two u v)) (frame z xs) := by
  let f : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have inj : Function.Injective f := by unfold f Function.Injective; decide
  constructor
  · apply MixedOrder.frameEnter
    refine ⟨f,inj,?_⟩
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact a.1
    exact b.1
  apply MixedOrder.frameEnter
  refine ⟨f,inj,?_⟩
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact b.2
  exact a.2

private theorem tripleEq {u : Bi} {xs : Fin 3 → Bi}
    (a : Same u (xs 0)) (b : Same (leaf C) (xs 1)) (c : Same (leaf C) (xs 2)) (z : Bi) :
    Same (frame z (three u)) (frame z xs) := by
  have each (i : Fin 3) : Same (three u i) (xs i) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  exact ⟨MixedOrder.frameEnter ⟨id,Function.injective_id,fun i => (each i).1⟩ _,
    MixedOrder.frameEnter ⟨id,Function.injective_id,fun i => (each i).2⟩ _⟩

private theorem positive (A : Bi) : 1 ≤ A.nodes.length := List.length_pos_of_mem A.root

private theorem arity (size : z.nodes.length = 4) {xs : Fin n → Bi}
    (cost : (frame z xs).nodes.length ≤ 8) : n ≤ 3 := by
  have le (L : List (Fin n)) :
      L.length ≤ (L.map (fun i => (xs i).nodes.length)).sum := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons i L ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      have := positive (xs i)
      omega
  have h := le (List.finRange n)
  rw [List.length_finRange] at h
  rw [T5.frameSize size] at cost
  omega

private theorem twoCost (size : z.nodes.length = 4) {xs : Fin 2 → Bi}
    (cost : (frame z xs).nodes.length ≤ 8) :
    (xs 0).nodes.length + (xs 1).nodes.length ≤ 3 := by
  rw [T5.frameSize size] at cost
  simp only [List.finRange,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Function.comp_apply,Nat.add_zero] at cost
  change 5 + ((xs 0).nodes.length + (xs 1).nodes.length) ≤ 8 at cost
  omega

private theorem threeCost (size : z.nodes.length = 4) {xs : Fin 3 → Bi}
    (cost : (frame z xs).nodes.length ≤ 8) :
    (xs 0).nodes.length = 1 ∧ (xs 1).nodes.length = 1 ∧ (xs 2).nodes.length = 1 := by
  rw [T5.frameSize size] at cost
  simp only [List.finRange,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Function.comp_apply,Nat.add_zero] at cost
  change 5 + ((xs 0).nodes.length + ((xs 1).nodes.length + (xs 2).nodes.length)) ≤ 8 at cost
  have := positive (xs 0)
  have := positive (xs 1)
  have := positive (xs 2)
  omega

private def NoPair (z X : Bi) : Prop :=
  ∀ K : Bi, K.nodes.length = 3 → ¬ Enters first K → ¬ Enters second K →
    ¬ Enters X (pair z K)

private theorem excludes (no : NoPair z X) (cmp : Enters X (pair z A))
    (bound : A.nodes.length ≤ 3) (a : ¬ Enters first A) (b : ¬ Enters second A) : False := by
  have extend {K : Bi} (sz : K.nodes.length ≤ 3) (good : T5.Good (DPrelude.green 2) K) :
      ∃ D : Bi, D.nodes.length = 3 ∧ T5.Good (DPrelude.green 2) D ∧ Enters K D := by
    have pos := positive K
    have once : T5.Good (DPrelude.green 2) (unary C K) :=
      T5.Good.node (cs:=fun _ : Fin 1 => K) (fun _ => good)
    by_cases full : K.nodes.length = 3
    · exact ⟨K,full,good,EChain.self _⟩
    by_cases two : K.nodes.length = 2
    · exact ⟨unary C K,by rw [T5.unarySize,two],once,SevenArms.up _⟩
    exact ⟨unary C (unary C K),by rw [T5.unarySize,T5.unarySize]; omega,
      T5.Good.node (cs:=fun _ : Fin 1 => unary C K) (fun _ => once),
      into (SevenArms.up _) (SevenArms.up _)⟩
  have g : T5.Good (DPrelude.green 2) A := ⟨a,b,by
    intro e
    have h := EChain.mono e
    change 4 ≤ A.nodes.length at h
    omega⟩
  obtain ⟨D,sz,d,h⟩ := extend bound g
  apply no D sz d.1 d.2.1
  exact into cmp (MixedOrder.frameEnter (xs:=fun _ : Fin 1 => A) (ys:=fun _ : Fin 1 => D)
    ⟨id,Function.injective_id,fun _ => h⟩ _)

private theorem single (size : z.nodes.length = 4) (xs : Fin 1 → Bi)
    (cost : (frame z xs).nodes.length ≤ 8) (no : NoPair z (frame z xs))
    (a : ¬ Enters first (xs 0)) (b : ¬ Enters second (xs 0)) : False := by
  rw [T5.frameSize size] at cost
  simp only [List.finRange,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Function.comp_apply,Nat.add_zero] at cost
  change 5 + (xs 0).nodes.length ≤ 8 at cost
  apply excludes no _ (by omega : (xs 0).nodes.length ≤ 3) a b
  apply MixedOrder.frameEnter (ys:=fun _ : Fin 1 => xs 0)
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact EChain.self _

private theorem plain (size : z.nodes.length = 4) (xs : Fin n → Bi)
    (clear : ∀ i, ¬ Has (xs i)) (cost : (frame z xs).nodes.length ≤ 8)
    (no : NoPair z (frame z xs)) :
    ∃ u : Candidate, Same (shape z u) (frame z xs) := by
  have few := arity size cost
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact (no (DPrelude.green 2) rfl (EChain.blue_not_stem _ _)
      (EChain.blue_not_stem _ _) (MixedOrder.frameEnter
        (ys:=fun _ : Fin 1 => DPrelude.green 2)
        ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩ _)).elim
  · have g := DModel.limitedGreen (clear 0)
    exact (single size xs cost no g.1 g.2.1).elim
  · have sz := twoCost size cost
    have := positive (xs 0)
    have := positive (xs 1)
    by_cases a : (xs 0).nodes.length = 1
    · have h := greenLeaf (clear 0) a
      by_cases b : (xs 1).nodes.length = 1
      · exact ⟨.gg,pairEq (xs:=xs) h (greenLeaf (clear 1) b) _⟩
      exact ⟨.gg_g,swapEq (xs:=xs) (greenEdge (clear 1) (by omega)) h _⟩
    exact ⟨.gg_g,pairEq (xs:=xs) (greenEdge (clear 0) (by omega))
      (greenLeaf (clear 1) (by omega)) _⟩
  obtain ⟨a,b,c⟩ := threeCost size cost
  exact ⟨.ggg,tripleEq (xs:=xs) (greenLeaf (clear 0) a)
    (greenLeaf (clear 1) b) (greenLeaf (clear 2) c) _⟩

private theorem side (size : z.nodes.length = 4) (xs : Fin n → Bi)
    (clear : ∀ i, ¬ Has (xs i)) (blue : Has X) (clean : Shift.Clean X)
    (cost : (frame z (arms X xs)).nodes.length ≤ 8) (no : NoPair z (frame z (arms X xs))) :
    ∃ u : Candidate, Same (shape z u) (frame z (arms X xs)) := by
  have few := arity size cost
  have : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact (single size _ cost no clean.1.1 clean.1.2.1).elim
  · have sz := twoCost size cost
    change X.nodes.length + (xs 0).nodes.length ≤ 3 at sz
    have := positive (xs 0)
    have := positive X
    by_cases a : X.nodes.length = 1
    · have h : Same (leaf B) X := ⟨blue,SevenArms.rev blue a.symm⟩
      by_cases b : (xs 0).nodes.length = 1
      · exact ⟨.bg,pairEq (xs:=arms X xs) h (greenLeaf (clear 0) b) _⟩
      exact ⟨.b_gg,pairEq (xs:=arms X xs) h (greenEdge (X:=xs 0) (clear 0) (by omega)) _⟩
    have h := greenLeaf (clear 0) (by omega)
    rcases blueEdge blue clean (by omega) with e|e
    · exact ⟨.bg_g,pairEq (xs:=arms X xs) e h _⟩
    exact ⟨.gb_g,pairEq (xs:=arms X xs) e h _⟩
  obtain ⟨a,b,c⟩ := threeCost size cost
  exact ⟨.bgg,tripleEq (xs:=arms X xs) ⟨blue,SevenArms.rev blue a.symm⟩
    (greenLeaf (clear 0) b) (greenLeaf (clear 1) c) _⟩

private theorem markedShape (size : (unary B w).nodes.length = 4) (u : Shift.Mark)
    (cost : (Shift.shape w false u).nodes.length ≤ 8)
    (no : NoPair (unary B w) (Shift.shape w false u)) :
    ∃ y : Candidate, Same (shape (unary B w) y) (Shift.shape w false u) := by
  cases u with
  | root =>
    exact (no (DPrelude.green 2) rfl (EChain.blue_not_stem _ _)
      (EChain.blue_not_stem _ _) (T5Wide.pairMark _ _)).elim
  | plain xs clear => exact plain size xs clear cost no
  | side xs clear X blue clean => exact side size xs clear blue clean cost no
  | twin xs clear =>
    rw [Shift.shape,T5.frameSize size] at cost
    have h := List.single_le_sum (fun _ _ => Nat.zero_le _)
      (arms (unary B w) xs 0).nodes.length
      (List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩ :
        (arms (unary B w) xs 0).nodes.length ∈
          (List.finRange _).map (fun i => (arms (unary B w) xs i).nodes.length))
    rw [T5.main,size] at h
    omega

theorem cover (r : Shift.Order p Y w)
    (h : Seven.permit hit p Y (unary B w) 0 0 T)
    (small : T.n ≤ 8) (marked : E (real (unary B w)) T)
    (outside : ∀ K : Bi, K.nodes.length = 3 → ¬ Enters first K → ¬ Enters second K →
      ¬ E T (real (pair (unary B w) K))) :
    ∃ u : Candidate, E T (real (shape (unary B w) u)) ∧ E (real (shape (unary B w) u)) T := by
  obtain ⟨f,g⟩ := DModel.original h.1.1.1.1
  rcases ShiftClass.classify r h with low|⟨u,l,k⟩
  · exact (low.2 ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans marked f))).elim
  have toT := ProfileTrees.law.trans ((NativeBranches.exact ..).mp l) g
  have fromT := ProfileTrees.law.trans f ((NativeBranches.exact ..).mp k)
  obtain ⟨v,b,c⟩ := markedShape r.payload.size u ((ProfileTrees.mono toT).trans small)
    (fun K sz a d e => outside K sz a d (ProfileTrees.law.trans fromT ((NativeBranches.exact ..).mp e)))
  exact ⟨v,ProfileTrees.law.trans fromT ((NativeBranches.exact ..).mp c),
    ProfileTrees.law.trans ((NativeBranches.exact ..).mp b) toT⟩

#print axioms small
#print axioms noBack
#print axioms cover
end TreeThree.EightCover
