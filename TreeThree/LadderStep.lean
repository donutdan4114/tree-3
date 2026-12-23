import TreeThree.Ladder

/-! The finite obstruction for the inputs grows w+2 branches per level.
The output marker grows w+4. It cannot appear inside a code produced
one level lower, which uses at most w+3 branches containing the old
marker at any vertex. -/
namespace TreeThree.Ladder
open NativeBranches FundingShapes
open DModel (Obj raw Limited)
open scoped Classical

def fan (k : Nat) (v : Bi) := graft C (fun _ : Fin k => v)
theorem fanSize (k : Nat) (v : Bi) :
    (fan k v).nodes.length = 1 + k*v.nodes.length := by
  rw [fan,GoucherSize.sizeGraft]
  simp [List.map_const']

theorem fanUp (v : Bi) {k : Nat} (p : 0 < k) : Enters v (fan k v) :=
  EJ.rootChild (a:=fun _ : Fin k => v) ⟨0,p⟩

theorem sparse {k n : Nat} {r : Bi} {ys : Fin n → Bi}
    (h : ¬ Enters (fan k r) (graft C ys)) : count r ys < k := by
  by_contra e
  have le : k ≤ count r ys := by omega
  let g := (Fintype.equivFin {i // Active r (ys i)}).symm
  let f (i : Fin k) := g (Fin.castLE le i)
  exact h ((constructorLaw ..).mpr (.inl ⟨rfl,fun i => (f i).val,
    fun _ _ eq => Fin.castLE_injective le (g.injective (Subtype.ext eq)),fun i => (f i).property⟩))

theorem escape {k n : Nat} {v : Bi} {ys : Fin n → Bi} (lt : count v ys < k)
    (no : ∀ i, ¬ Enters (fan k v) (ys i)) : ¬ Enters (fan k v) (graft C ys) := by
  intro z
  rcases (constructorLaw ..).mp z with ⟨_,f,inj,h⟩|⟨j,dive⟩
  · let g (i : Fin k) : {j // Active v (ys j)} := ⟨f i,h i⟩
    have hi : Function.Injective g := fun i j e => inj i j (congrArg Subtype.val e)
    have l := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin] at l
    exact (Nat.not_lt.mpr l) lt
  exact no j dive

structure Scheme where
  r : Bi
  v : Bi
  fee : Nat
  code : Obj → Bi
  hit : EJ.Has v
  safe : Limited v
  cost : ∀ x, (code x).nodes.length ≤ fee * (raw x).nodes.length
  avoid : ∀ x, ¬ Enters r (raw x) → ¬ Enters v (code x)
  good : ∀ x, ¬ Enters r (raw x) → Limited (code x)
  reflects : ∀ x y, ¬ Enters r (raw x) → ¬ Enters r (raw y) →
    Enters (code x) (code y) → Enters (raw x) (raw y)

variable (s : Scheme) [Width]

noncomputable def build : Obj → Bi
  | .bare => shell s.v B (n:=0) Fin.elim0
  | .blue X _ => shell s.v B (fun _ : Fin 1 => X)
  | .one xs => shell s.v C (fun i =>
      if Active s.r (raw (xs i)) then build (xs i) else s.code (xs i))

noncomputable def branch (x : Obj) :=
  if Active s.r (raw x) then build s x else s.code x

theorem greenNode {n : Nat} (xs : Fin n → Obj) :
    build s (.one xs) = shell s.v C (fun i => branch s (xs i)) := by rw [build]; rfl

theorem marked (x : Obj) : Active s.v (build s x) := by
  cases x <;> rw [build] <;> apply activeShell

theorem rigid (x : Obj) : Hard s.v (build s x) := by
  cases x <;> rw [build] <;> apply hardShell

theorem markedIff (x : Obj) : Active s.v (branch s x) ↔ Active s.r (raw x) := by
  unfold branch
  split
  · exact iff_of_true (marked s _) (by assumption)
  · rename_i h
    exact iff_of_false (s.avoid x h) h

def Pass (x : Obj) := ¬ Enters (fan (width+2) s.r) (raw x)

theorem sub {n : Nat} {xs : Fin n → Obj} (ok : Pass s (.one xs)) (i : Fin n) :
    Pass s (xs i) :=
  fun e => ok (EJ.into e (EJ.rootChild (a:=fun j => raw (xs j)) i))

theorem valid {n : Nat} {xs : Fin n → Obj} (ok : Pass s (.one xs)) :
    Valid s.v C (fun i => branch s (xs i)) := by
  constructor
  · have eq : count s.v (fun i => branch s (xs i)) = count s.r (fun i => raw (xs i)) := by
      apply Fintype.card_congr
      exact ⟨fun i => ⟨i.val,(markedIff s _).mp i.property⟩,
        fun i => ⟨i.val,(markedIff s _).mpr i.property⟩,fun i => rfl,fun i => rfl⟩
    rw [eq]
    exact Nat.le_of_lt_succ (sparse (k:=width+2) (ys:=fun i => raw (xs i)) ok)
  · exact fun h => ((by decide : C ≠ B) h).elim
  intro i a
  rw [branch,if_pos ((markedIff s _).mp a)]
  exact rigid _ _

theorem empty : Valid s.v B (n:=0) Fin.elim0 :=
  ⟨(Fintype.card_subtype_le _).trans (by simp),fun _ i => i.elim0,fun i => i.elim0⟩

theorem plain {X : Bi} (no : ¬ EJ.Has X) : Valid s.v B (fun _ : Fin 1 => X) :=
  ⟨(Fintype.card_subtype_le _).trans (by simp),fun _ _ e => no (EJ.into s.hit e),
    fun _ e => (no (EJ.into s.hit e)).elim⟩

omit [Width] in
theorem safePad (c : Fin 2) : Limited (pad s.v c) := by
  unfold pad
  split
  · exact s.safe
  exact DModel.limitedNode (xs:=fun _ : Fin 1 => s.v) fun _ => s.safe

theorem smallerPad (c : Fin 2) : (pad s.v c).nodes.length < (fan (width+4) s.v).nodes.length := by
  have le : 1 ≤ s.v.nodes.length := EChain.mono s.hit
  rw [fanSize,Nat.add_mul]
  unfold pad
  split
  · omega
  rw [usize]; omega

def Protected (x : Bi) := Limited x ∧ ¬ Enters (fan (width+4) s.v) x

theorem protectNode {n : Nat} {xs : Fin n → Bi} {c : Fin 2}
    (a : Valid s.v c xs) (h : ∀ i, Protected s (xs i)) : Protected s (shell s.v c xs) := by
  have safe (i) : Protected s (slots s.v c xs i) := by
    cases i using Fin.addCases with
    | left i => rw [slots,EJ.join_left]; exact h i
    | right i =>
      rw [slots,EJ.join_right]
      exact ⟨safePad s c,fun e => (Nat.not_lt.mpr (EChain.mono e)) (smallerPad s c)⟩
  refine ⟨DModel.limitedNode fun i => (safe i).1,escape ?_ (fun i => (safe i).2)⟩
  rw [saturated _ _ a.few]
  unfold goal
  split <;> omega

theorem protect (x : Obj) (ok : Pass s x) : Protected s (build s x) := by
  induction x with
  | bare =>
    rw [build]
    exact protectNode s (empty s) fun i => i.elim0
  | blue X no =>
    rw [build]
    exact protectNode s (plain s no) fun _ => ⟨DModel.limitedGreen no,
      fun e => no (EJ.into s.hit (EJ.into (fanUp s.v (by omega : 0<width+4)) e))⟩
  | one xs ih =>
    rw [greenNode]
    apply protectNode s (valid s ok)
    intro i
    rw [branch]
    split
    · exact ih i (sub s ok i)
    rename_i no
    exact ⟨s.good _ no,fun e => s.avoid _ no (EJ.into (fanUp s.v (by omega : 0<width+4)) e)⟩

end TreeThree.Ladder
