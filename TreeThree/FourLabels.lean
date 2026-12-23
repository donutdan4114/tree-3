import TreeThree.PayloadBound
import TreeThree.FifthFull

/-! From turn six onwards each of the two remaining languages needs only
four terminal labels. We forget the order between different labels. -/
namespace TreeThree.FourLabels
open NativeBranches FundingShapes EJ DModel Upper
open Small (E)
open Fifth (Follow)
open DGoal (F L)

def palette : Nat → Code
  | 0 => .empty
  | n+1 => .sum .unit (palette n)
def letter : Nat → Raw
  | 0 => .left .unit
  | n+1 => .right (letter n)

theorem letterCost (k) : cost (letter k) = 0 := by
  induction k with
  | zero => simp [letter,cost]
  | succ k ih => simp [letter,cost,ih]

theorem letterValid {k n} (h : k < n) : Valid (palette n) (letter k) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact .left .unit
    | succ k => exact .right (ih (by omega))

private theorem narrow {k l} (cmp : Emb (letter k) (letter l)) : k ≤ l := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | zero => exact (Emb.no_rl cmp).elim
    | succ l => exact Nat.succ_le_succ (ih (Emb.right_iff.mp cmp))

def language : Code := .tree .unit [palette 4]
def write : Obj → Raw
  | .bare => .node (some 0) (letter 0) []
  | .blue T _ => .node (some 0) (letter T.nodes.length) []
  | .one xs => .node none .unit (List.ofFn fun i => write (xs i))

private theorem tiny {p : Small.Bi} {Y : Bi} (which : p=F ∨ p=L)
    (len : (unary B Y).nodes.length = 5) (legal : DGoal.Eligible p (real (unary B Y)))
    {T : Bi} (h : ¬ Has T) (a : ¬ E p (real (unary B T)))
    (b : ¬ E (real (unary B Y)) (real (unary B T))) :
    T.nodes.length < 4 := by
  have pure : ¬ Has Y := by
    intro e
    obtain ⟨_,no,_⟩ := (EJPrelude.after_iff _).mp legal.1
    exact no ((constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => e⟩))
  rw [unary,GoucherSize.sizeGraft] at len
  simp [List.finRange,List.ofFn_succ] at len
  by_contra gt
  have cmp := PayloadOrder.reflect which pure h legal.2 a (by omega)
  exact b ((NativeBranches.exact ..).mp (Ladder.liftBlue cmp))

theorem bounded {p Y : Small.Bi} (step : Follow p Y) {T : Bi} (h : ¬ Has T)
    (a : ¬ E p (real (unary B T))) (b : ¬ E Y (real (unary B T))) :
    T.nodes.length < 4 := by
  obtain ⟨which,legal,len⟩ := Fifth.ok step
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact tiny (Y:=DPrelude.green 3) which len legal h a b
  exact tiny (Y:=T5.starTop) which len legal h a b

theorem valid {p Y : Small.Bi} (step : Follow p Y) {x : Obj}
    (hp : PayloadCode.Free p x) (hy : PayloadCode.Free Y x) : Valid language (write x) := by
  have leafOK (k) (h : k < 4) : Valid language (.node (some 0) (letter k) []) :=
    .node (.inr rfl) (letterValid h) (by simp)
  induction x with
  | bare => exact leafOK 0 (by decide)
  | blue T h => exact leafOK _ (bounded step h hp hy)
  | one xs ih =>
    refine .node (.inl rfl) Valid.unit ?_
    intro y m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ih i (PayloadCode.childFree hp i) (PayloadCode.childFree hy i)

theorem size (x : Obj) : cost (write x) ≤ (raw x).nodes.length := by
  induction x with
  | bare => rw [write,cost,letterCost]; exact Nat.le_refl _
  | blue T h =>
    rw [write,cost,letterCost,raw,unary,GoucherSize.sizeGraft]
    simp
  | @one n xs ih =>
    rw [write,cost,raw,GoucherSize.sizeGraft]
    have card (l : List (Fin n)) :
        (l.map (fun i => cost (write (xs i)))).sum ≤ (l.map (fun i => (raw (xs i)).nodes.length)).sum := by
      induction l with
      | nil => simp
      | cons i l h =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (ih i) h
    simpa [cost,List.finRange,List.map_ofFn,Function.comp_def] using card (List.finRange n)

open PayloadCode (Ordered Free decode childFree)

theorem reflect {p : Small.Bi} (order : Ordered p) {a b : Obj} (ha : Free p a) (hb : Free p b)
    (e : Emb (write a) (write b)) : Enters (raw a) (raw b) := by
  induction b generalizing a with
  | bare =>
    cases a with
    | bare => exact EChain.self _
    | blue T _ =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (Nat.not_le_of_gt (List.length_pos_of_mem T.root) (narrow sub)).elim
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | blue T h =>
    cases a with
    | bare => exact hasRoot _
    | blue S k =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,
          fun _ => order k h ha hb (narrow sub)⟩)
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | @one n xs ih =>
    have down (z) (m : z ∈ List.ofFn fun i => write (xs i)) (sub : Emb (write a) z) :
        Enters (raw a) (raw (.one xs)) := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      exact into (ih i ha (childFree hb i) sub) (rootChild (a:=fun j => raw (xs j)) i)
    cases a with
    | bare =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,m,h⟩
      · contradiction
      exact down z m h
    | blue S h =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,m,v⟩
      · contradiction
      exact down z m v
    | one ys =>
      rcases Emb.node_iff.mp e with ⟨_,_,k⟩|⟨z,m,v⟩
      · obtain ⟨f,inj,sub⟩ := decode k
        exact (constructorLaw ..).mpr (.inl ⟨rfl,f,inj,
          fun i => ih (f i) (childFree ha i) (childFree hb _) (sub i)⟩)
      exact down z m v

#print axioms reflect
end TreeThree.FourLabels
