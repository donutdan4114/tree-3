import TreeThree.CapacityShape
import TreeThree.Small

/-! The two overlapping degree-height rectangles in ResearchAutomata.md.
The count is derived directly for the native moving-root tree game. -/
namespace TreeThree.Capacity
open StandardTree NativeChildren BinaryNative GlobalExchange ProfileTrees
open Small (Bi edge edge_iff hit fan path)
open scoped Classical

/-- All-1 payloads with degree at most d and at most h vertices per path. -/
def Box (d : Nat) : Nat → Pt → Prop
  | 0 => fun _ => False
  | h+1 => Level 1 d (Box d h)

def cells (d : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (cells d h + d).choose d

def nodes (d : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => 1 + d * nodes d h

/-- A single 0-root over a nonempty all-1 tree of edge height at most h. -/
def Rectangle (d h : Nat) (T : Bi) := Node 0 1 (Box d (h+1)) (top T)

abbrev C (d h : Nat) := cells d (h+1)
abbrev M (d h : Nat) := 1 + nodes d (h+1)

variable {p r : Pt} {d e h k t : Nat} {T U : Bi}

theorem Box.colour (ok : Box d h p) : p.tree.colour p.root = 1 := by
  cases h with
  | zero => contradiction
  | succ h =>
    obtain ⟨_,_,node⟩ := ok
    exact node.1

theorem Box.mono (a : d ≤ e) (b : h ≤ k) (ok : Box d h p) : Box e k p := by
  induction h generalizing k p with
  | zero => contradiction
  | succ h ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨n,le,c,eq,children⟩ := ok
      exact ⟨n,le.trans a,c,eq,fun i => ih (Nat.le_of_succ_le_succ b) (children i)⟩

theorem Box.closed (d h : Nat) : Closed (Box d h) := by
  induction h with
  | zero => exact fun {_ _} _ h => h.elim
  | succ h ih =>
    rintro p r embed ⟨n,le,c,eq,children⟩
    rcases (nativeMatchOrDive ..).mp embed with ⟨label,f,inj,maps⟩|⟨i,dive⟩
    · refine ⟨(branches p).length,(branchBound f inj).trans (eq.le.trans le),
        label.trans c,rfl,fun i => ih (maps i) (children _)⟩
    · exact Box.mono (Nat.le_refl _) (Nat.le_succ _) (ih dive (children _))

theorem Box.inter (a : Box d h p) (b : Box e k p) : Box d k p := by
  induction k generalizing h p with
  | zero => contradiction
  | succ k ih =>
    cases h with
    | zero => contradiction
    | succ h =>
      obtain ⟨n,le,c,eq,left⟩ := a
      obtain ⟨_,_,_,_,right⟩ := b
      exact ⟨n,le,c,eq,fun i => ih (left i) (right i)⟩

theorem Box.spectrum (d h : Nat) : Spectrum (Box d h) (cells d h) := by
  induction h with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ h => h.elim⟩
  | succ h ih => exact levelSpectrum (closed d h) ih d 1

private theorem massLimit {P : Pt → Prop} {c : Fin 2} {k m : Nat}
    (ok : Node c k P p) (bound : ∀ s, P s → mass s ≤ m) :
    mass p ≤ 1 + k*m := by
  have est (xs : List (Branch p)) :
      (xs.map (fun i => mass (pointAt p i))).sum ≤ xs.length * m := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
      exact Nat.add_le_add (bound _ (ok.2.2 i)) ih
  rw [NativeChildren.split,←ok.2.1]
  exact Nat.add_le_add_left (est _) _

theorem Box.bound (ok : Box d h p) : mass p ≤ nodes d h := by
  induction h generalizing p with
  | zero => contradiction
  | succ h ih =>
    obtain ⟨k,le,node⟩ := ok
    exact (massLimit node (fun _ => ih)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

theorem Rectangle.size (d h : Nat) : Size (Rectangle d h) (C d h) := by
  unfold C
  have s := nodeSpectrum (Box.closed d (h+1)) (Box.spectrum d (h+1)) 1 0
  rw [Nat.multichoose_one_right] at s
  exact s.size

theorem Rectangle.cheap (d h : Nat) : Cheap (Rectangle d h) (M d h) := by
  intro T ok
  have b := massLimit ok (fun _ x => Box.bound x)
  rw [Nat.one_mul,show mass (top T) = T.n from full T] at b
  exact b

theorem Rectangle.mono (a : d ≤ e) (b : h ≤ k) (x : Rectangle d h T) :
    Rectangle e k T :=
  ⟨x.1,x.2.1,fun i => Box.mono a (Nat.succ_le_succ b) (x.2.2 i)⟩

/-- Within the union, membership in any rectangle passes to predecessors. -/
theorem Rectangle.down (x : Rectangle d h T) (y : Rectangle e k U) (cmp : E T U) :
    Rectangle e k T := by
  rcases (nativeMatchOrDive ..).mp (whole.mpr cmp) with ⟨_,f,_,each⟩|⟨i,dive⟩
  · exact ⟨x.1,x.2.1,fun i => Box.closed _ _ (each i) (y.2.2 _)⟩
  · have bad := (Box.closed _ _ dive (y.2.2 i)).colour
    rw [x.1] at bad
    contradiction

theorem Rectangle.meet (deg : e ≤ d) (height : h ≤ k) :
    (fun T => Rectangle d h T ∧ Rectangle e k T) = Rectangle e h := by
  funext T
  apply propext
  exact ⟨fun x => ⟨x.1.1,x.1.2.1,fun i => (x.2.2.2 i).inter (x.1.2.2 i)⟩,
    fun x => ⟨x.mono deg (Nat.le_refl _),x.mono (Nat.le_refl _) height⟩⟩

def Leaves (T : Bi) := hit T ∧ ¬ E (edge 0 0) T ∧ ¬ E (edge 0 1) T

theorem Rectangle.edge (x : Rectangle d h T) : E (Small.edge 0 1) T := by
  let p := top T
  have pos : 0 < (branches p).length := x.2.1.symm ▸ Nat.zero_lt_succ _
  let i : Branch p := (branches p).get ⟨0,pos⟩
  exact edge_iff.mpr ⟨p.root,i.val,x.1,(x.2.2 i).colour,i.property.1,i.property.2.1⟩

theorem Rectangle.before (d h : Nat) : Before (Rectangle d h) Leaves :=
  fun _ x _ y cmp => y.2.2 (law.trans x.edge cmp)

/-- Both rectangles are allowed initially. The smaller height sector pays for
the larger one, even when the latter is unaffordable at the start. -/
def Region (d h e k : Nat) (T : Bi) :=
  Rectangle d h T ∨ Rectangle e k T ∨ Leaves T

def amount (d h e k : Nat) := C d h - C e h + C e k

theorem rectangleJump (deg : e ≤ d) (height : h ≤ k) (first : M d h ≤ t)
    (second : M e k ≤ t + (C d h - C e h)) :
    peak t (Region d h e k) =
      amount d h e k + peak (t + amount d h e k) Leaves := by
  let left (T : Bi) := Rectangle d h T ∧ ¬Rectangle e k T
  have size : Size left (C d h - C e h) :=
    difference (Rectangle.cheap d h) (Rectangle.size d h)
      (by rw [Rectangle.meet deg height]; exact Rectangle.size _ _)
      (fun _ _ a _ b => a.down b)
  have eq : Region d h e k = (fun T => left T ∨ Rectangle e k T ∨ Leaves T) := by
    funext T
    apply propext
    exact ⟨fun h => h.elim (fun x => if b : Rectangle e k T then
        Or.inr (Or.inl b) else Or.inl ⟨x,b⟩) Or.inr,fun h => h.imp And.left id⟩
  rw [eq]
  exact stages (fun _ a _ b cmp => a.2 (a.1.down b cmp))
    (fun x a => Rectangle.before _ _ x a.1) (Rectangle.before _ _)
    (fun x a => (Rectangle.cheap _ _ x a.1).trans first)
    (fun y b => (Rectangle.cheap _ _ y b).trans second) size (Rectangle.size _ _)

#print axioms Rectangle.size
#print axioms rectangleJump
end TreeThree.Capacity
