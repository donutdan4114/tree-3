import TreeThree.NineQuadBase

/-! Once the twin has been played, marked trees have exactly one tag.
Swapping it translates plays made only of marked trees, at no cost.
The unmarked subgame is the same in both rows. These statements leave
the comparisons from unmarked trees to later marked trees open. -/
namespace TreeThree.TwinRows
open TreeResearch
open GlobalExchange (peak peakSpec Outside)
open NativeBranches FundingShapes EJ
open Small (E)
open DGoal (Safe F L)
open DModel (raw view)
open NineQuad (Remain)
open Shift (Payload Clean)
open T5 (frame arms)
open MixedOrder (frameMatch frameEnter main larger)

variable {p Y p' Y' T : Small.Bi} {w w' : Bi}

def Inside (w : Bi) (T : Small.Bi) := ¬ E (real (unary B w)) T

theorem ideal (w : Bi) (S T : Small.Bi) (e : E S T) (h : Inside w T) : Inside w S :=
  fun k => h (ProfileTrees.law.trans k e)

theorem low (s : Payload w) (h : Safe T) : Inside w T := by
  rcases s with rfl|rfl
  · exact fun e => h.2 (ProfileTrees.law.trans T5.chain.require e)
  exact fun e => h.1.2 (ProfileTrees.law.trans T5.stars.require e)

private theorem fromSafe {a y : Bi} {q : Small.Bi} (s : T5.Setup p q a (unary B w) y)
    (first : p = F ∨ p = L) (h : Safe T) (free : Inside w T) :
    Remain p (real (unary B y)) w .twin T := by
  have prev : ¬ E p T := first.elim (fun e => e.symm ▸ h.1.2) (fun e => e.symm ▸ h.2)
  have pull {A} (cmp : Enters (unary B w) A) : ¬ E (real A) T := fun e =>
    free (ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp) e)
  exact ⟨⟨⟨⟨⟨⟨h.1.1,prev⟩,pull s.contains⟩,
    pull (into (SevenArms.up _) (SevenArms.up _))⟩,pull (main _)⟩,pull (main _)⟩,pull (main _)⟩

theorem allow (r : Shift.Order p Y w) (h : Safe T) : Remain p Y w .twin T := by
  have free := low r.payload h
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fromSafe T5.chain (.inl rfl) h free
  exact fromSafe T5.stars (.inr rfl) h free

theorem lowValid (r : Shift.Order p Y w) {X : Bi} (b : Has X) (c : Shift.Clean X) :
    NineQuad.Remain p Y w .twin (real X) :=
  allow r ⟨T5Short.eligible T5.chain b c.1,(T5Short.eligible T5.stars b c.2).2⟩

theorem inside (r : Shift.Order p Y w) :
    GlobalExchange.Inside (NineQuad.Remain p Y w .twin) (Inside w) = DGoal.Safe := by
  funext T
  apply propext
  refine ⟨fun ⟨h,a⟩ => ?_,fun h => ⟨allow r h,low r.payload h⟩⟩
  have first : DGoal.Eligible p T := h.1.1.1.1.1
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨first,fun e => a (ProfileTrees.law.trans (DUnique.reverse T5.chain.require rfl) e)⟩
  exact ⟨⟨first.1,fun e => a (ProfileTrees.law.trans (DUnique.reverse T5.stars.require rfl) e)⟩,first.2⟩

inductive Form where
  | root
  | plain {n : Nat} (xs : Fin n → Bi) (c : ∀ i, ¬ Has (xs i))
  | side {n : Nat} (xs : Fin n → Bi) (c : ∀ i, ¬ Has (xs i)) (le : n ≤ 1)
      (X : Bi) (b : Has X) (ok : Clean X)

def code (w : Bi) : Form → Bi
  | .root => unary B w
  | .plain xs _ => frame (unary B w) xs
  | .side xs _ _ X _ _ => frame (unary B w) (arms X xs)

theorem tag (w : Bi) (i : Form) : Enters (unary B w) (code w i) := by
  cases i with
  | root => exact EChain.self _
  | plain | side => exact main _

theorem classify (r : Shift.Order p Y w) (h : Outside (Remain p Y w .twin) (Inside w) T) :
    ∃ i : Form, Same (code w i) (raw (view T)) := by
  have ok := h.1.1.1.1.1.1.1
  have ban {u : Bi} (e : Same u (raw (view T))) {v : Bi} (no : ¬ E (real v) T) :
      ¬ Enters v u := fun cmp =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original ok).2)
  rcases ShiftClass.classify r h.1.1.1 with ⟨_,absent⟩|⟨u,e⟩
  · exact (h.2 (fun cmp => absent ((NativeBranches.exact ..).mpr
      (ProfileTrees.law.trans cmp (DModel.original ok).1)))).elim
  have no := ban e (v:=EightCover.shape (unary B w) .bgg) h.1.1.2
  cases u with
  | root => exact ⟨.root,e⟩
  | plain xs c => exact ⟨.plain xs c,e⟩
  | side xs c X b ok => exact ⟨.side xs c (NineTime.few b c no) X b ok,e⟩
  | twin xs c =>
    exfalso
    apply ban e h.1.2
    apply frameEnter
    exact ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,fun _ => EChain.self _⟩

private theorem noTwin {n : Nat} {xs : Fin n → Bi} (s : Payload w)
    (no : ∀ i, ¬ Enters (unary B w) (xs i)) :
    ¬ E (real (NineCover.shape (unary B w) .twin)) (real (frame (unary B w) xs)) := by
  intro cmp
  obtain ⟨f,_,sub⟩ := frameMatch (xs:=fun _ : Fin 1 => unary B w) s.size no
    ((NativeBranches.exact ..).mpr cmp)
  exact no (f 0) (sub 0)

theorem valid (r : Shift.Order p Y w) (i : Form) :
    Outside (Remain p Y w .twin) (Inside w) (real (code w i)) := by
  refine ⟨?_,fun h => h ((NativeBranches.exact ..).mp (tag _ i))⟩
  cases i with
  | root =>
    refine ⟨⟨ShiftGood.valid r .root,?_⟩,?_⟩ <;>
      exact fun e => larger r.payload.size _ ((NativeBranches.exact ..).mpr e)
  | plain xs c => exact ⟨NineTime.pure r c,noTwin r.payload (EightGreen.noTag c)⟩
  | side xs c le X b d =>
    refine ⟨NineTime.blue r b (.inl d) c le,noTwin r.payload ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact d.avoid r.payload
    | succ i => exact EightGreen.noTag c i

theorem reflect (s : Payload w') {i j : Form} (cmp : Enters (code w' i) (code w' j)) :
    Enters (code w i) (code w j) := by
  cases i with
  | root => exact tag _ _
  | plain | side =>
    cases j with
    | root => exact (larger s.size _ cmp).elim
    | plain ys c => exact frameEnter (frameMatch s.size (EightGreen.noTag c) cmp) _
    | side ys c le X b d => exact frameEnter (ShiftOrder.single s (d.avoid s) c cmp) _

theorem size (r : Payload w) (s : Payload w') (i : Form) :
    (code w' i).nodes.length = (code w i).nodes.length := by
  cases i with
  | root => exact s.size.trans r.size.symm
  | plain | side => rw [code,code,T5.frameSize r.size,T5.frameSize s.size]

theorem replay (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') {xs : List Small.Bi} {t : Nat}
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Outside (Remain p Y w .twin) (Inside w) T) :
    ∃ ys, TreeLegal t ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Form) (T : Small.Bi), U = real (code w' i) ∧ T ∈ xs ∧
        Same (code w i) (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real (code w' i)::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1.1.1] at le
      exact (size r.payload s.payload i).trans_le (le.trans ok.1)
    · intro U m cmp
      obtain ⟨j,P,rfl,mem,f⟩ := each U m
      have d := reflect (w:=w) s.payload (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all P (.tail _ mem)).1.1.1.1.1.1.1).2))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,P,u,mem,f⟩ := each U m
    exact ⟨j,P,u,.tail _ mem,f⟩

theorem transfer (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') (t : Nat) :
    peak t (Outside (Remain p Y w .twin) (Inside w)) ≤
      peak t (Outside (Remain p' Y' w' .twin) (Inside w')) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t (Outside (Remain p Y w .twin) (Inside w))).1
  obtain ⟨ys,leg,eq,each⟩ := replay r s ok all
  have cap := (peakSpec t (Outside (Remain p' Y' w' .twin) (Inside w'))).2 ys leg (by
    intro U m
    obtain ⟨i,_,rfl,_⟩ := each U m
    exact valid s i)
  rwa [eq,len] at cap

theorem outside (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') (t : Nat) :
    peak t (GlobalExchange.Outside (NineQuad.Remain p Y w .twin) (Inside w)) =
      peak t (GlobalExchange.Outside (NineQuad.Remain p' Y' w' .twin) (Inside w')) :=
  Nat.le_antisymm (transfer r s t) (transfer s r t)

#print axioms inside
#print axioms lowValid
#print axioms reflect
#print axioms replay
#print axioms outside
end TreeThree.TwinRows
