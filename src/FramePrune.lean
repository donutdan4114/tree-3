import MarkedSelection

/-! Compress a marked chart by dropping empty branches and suppressing unmarked
unary continuations. A selected fan reserves three extra leaf children. A
selected unary run with one continuing branch reserves one additional leaf. -/
namespace FramePrune
open MarkedFrame MarkedSelection

def stub : Frame := .node none .none []
def fan : Option (Fin 3) → Option (Fin 3) → Fan
  | none,none => .none
  | some i,none | none,some i => .single i
  | some i,some j => if i≤j then .double i j else .double j i

def noFan (r : Option (Fin 3)) : List Frame → Frame
  | [] => .node r .none []
  | [c] => if r.isSome then .node r .none [c,stub] else c
  | a::b::rest => .node r .none (a::b::rest)

def join (r : Option (Fin 3)) (f : Fan) (kids : List Frame) :=
  if f=.none then noFan r kids else .node r f (stub::stub::stub::kids)

def prune : Pick → Frame
  | .node _ _ _ r a b kids => join r (fan a b) ((kids.filter busy).map prune)
termination_by p => sizeOf p
decreasing_by
  have h := List.sizeOf_lt_of_mem (by assumption)
  simp_wf; omega

theorem fanLabels (a b : Option (Fin 3)) : (fan a b).marks.Perm (a.toList++b.toList) := by
  cases a with
  | none => cases b <;> exact .rfl
  | some i => cases b with
    | none => exact .rfl
    | some j => by_cases h : i≤j
                · simp [fan,h,Fan.marks]
                · simp only [fan,if_neg h,Fan.marks,Option.toList,List.cons_append,List.nil_append]
                  exact .swap _ _ _

theorem fanOrdered (p : Values) (inc : ∀ i j, i≤j → p i≤p j) (a b : Option (Fin 3)) : (fan a b).Ordered p := by
  cases a with
  | none => cases b <;> trivial
  | some i => cases b with
    | none => trivial
    | some j => by_cases h : i≤j
                · simpa [fan,h,Fan.Ordered] using inc i j h
                · simpa [fan,h,Fan.Ordered] using inc j i (by omega)

private theorem stubNm : stub.Normal := by simp [stub,Frame.Normal]
private theorem stubOrd (p : Values) : stub.Ordered p := by simp [stub,Frame.Ordered,Fan.Ordered]

theorem joinNormal (r : Option (Fin 3)) (f : Fan) (kids : List Frame) (good : ∀c∈kids, c.Normal) :
    (join r f kids).Normal := by
  by_cases h : f=.none
  · subst f; rw [join,if_pos rfl]
    cases kids with
    | nil => simp [noFan,Frame.Normal]
    | cons a kids => cases kids with
      | nil => cases r <;> simp [noFan,Frame.Normal,stubNm,good] at *
      | cons b tail => rw [noFan,Frame.Normal]; exact ⟨by simp,fun h => (h rfl).elim,good⟩
  · simpa [join,h,Frame.Normal,stubNm] using good

theorem joinOrdered (p : Values) (r : Option (Fin 3)) (f : Fan) (kids : List Frame)
    (ordered : f.Ordered p) (good : ∀c∈kids, c.Ordered p) : (join r f kids).Ordered p := by
  by_cases h : f=.none
  · subst f; rw [join,if_pos rfl]
    cases kids with
    | nil => simp [noFan,Frame.Ordered,Fan.Ordered]
    | cons a kids => cases kids with
      | nil => cases r <;> simp [noFan,Frame.Ordered,Fan.Ordered,stubOrd,good] at *
      | cons b tail => rw [noFan,Frame.Ordered]; exact ⟨trivial,good⟩
  · simpa [join,h,Frame.Ordered,ordered,stubOrd] using good

theorem joinMarks (r : Option (Fin 3)) (f : Fan) (kids : List Frame) :
    (join r f kids).marks=r.toList++f.marks++kids.flatMap Frame.marks := by
  by_cases h : f=.none
  · subst f; rw [join,if_pos rfl]
    cases kids with
    | nil => simp [noFan,Frame.marks,Fan.marks]
    | cons a kids => cases kids with
      | nil => cases r <;> simp [noFan,Frame.marks,Fan.marks,stub]
      | cons b tail => simp only [noFan,Frame.marks]
  · simp [join,h,Frame.marks,stub,Fan.marks]

theorem joinCharge (r : Option (Fin 3)) (f : Fan) (kids : List Frame)
    (selected : 0<r.toList.length+f.marks.length+kids.length) :
    (join r f kids).fixed+1≤6*(r.toList.length+f.marks.length)+(kids.map Frame.fixed).sum+kids.length := by
  by_cases h : f=.none
  · subst f; rw [join,if_pos rfl]
    cases kids with
    | nil => cases r <;> simp [noFan,Frame.fixed,Fan.marks] at *
    | cons x xs => cases xs with
      | nil => cases r <;> simp [noFan,Frame.fixed,Fan.marks,stub] <;> omega
      | cons y ys => cases r <;> simp [noFan,Frame.fixed,Fan.marks] <;> omega
  · cases f <;> simp_all [join,Frame.fixed,Fan.marks,stub] <;> omega

theorem unbusy {p : Pick} (h : busy p=false) : labels p=[] := by
  cases e : labels p with
  | nil => rfl
  | cons x xs => simp [busy,e] at h
theorem isBusy {p : Pick} : busy p=true ↔ 0<(labels p).length := by
  cases eq : labels p <;> simp [busy,eq]

theorem activeLabels (xs : List Pick) : (xs.filter busy).flatMap labels=xs.flatMap labels := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases b : busy x=true
    · simp [List.filter_cons,b,ih]
    · simp [List.filter_cons,b,ih,unbusy (show busy x=false by cases e : busy x <;> simp_all)]

theorem doNormal (p : Pick) : (prune p).Normal := by
  cases p with
  | node k l e r a b kids =>
    rw [prune]; apply joinNormal
    intro x hx; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx; exact doNormal c
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp hc).1)) (by simp_wf; omega)

theorem doOrdered (p : Pick) (u : Values) (inc : ∀ i j, i≤j → u i≤u j) : (prune p).Ordered u := by
  cases p with
  | node k l e r a b kids =>
    rw [prune]; apply joinOrdered _ _ _ _ (fanOrdered _ inc _ _)
    intro x hx; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx; exact doOrdered c u inc
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp hc).1)) (by simp_wf; omega)

theorem doMarks (p : Pick) : (prune p).marks.Perm (labels p) := by
  cases p with
  | node k l e r a b kids =>
    rw [prune,joinMarks,labels]
    have per (cs : List Pick) (good : ∀c∈cs,(prune c).marks.Perm (labels c)) :
        ((cs.map prune).flatMap Frame.marks).Perm (cs.flatMap labels) := by
      induction cs with
      | nil => exact .rfl
      | cons c cs ih =>
        exact (good c (by simp)).append (ih (fun y hy => good y (List.mem_cons_of_mem _ hy)))
    have targets := per (kids.filter busy) (fun c _ => doMarks c)
    rw [activeLabels] at targets
    simpa only [List.append_assoc] using (List.Perm.append_left r.toList (fanLabels a b)).append targets
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp (by assumption)).1)) (by simp_wf; omega)

theorem charge (p : Pick) (has : 0<(labels p).length) : (prune p).fixed+1≤6*(labels p).length := by
  cases p with
  | node k l e r a b kids =>
    have sum (cs : List Pick) (good : ∀c∈cs,(prune c).fixed+1≤6*(labels c).length) :
        ((cs.map prune).map Frame.fixed).sum+cs.length≤6*(cs.flatMap labels).length := by
      induction cs with
      | nil => simp
      | cons c cs ih =>
        have a := good c (by simp)
        have b := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append]; omega
    let cs := kids.filter busy
    have forestCost := sum cs (fun c m => charge c (isBusy.mp (List.mem_filter.mp m).2))
    have fs : cs.flatMap labels=kids.flatMap labels := activeLabels _
    rw [fs] at forestCost
    have counts := (fanLabels a b).length_eq
    rw [List.length_append] at counts
    rw [labels] at has ⊢
    simp only [List.length_append] at has ⊢
    rw [prune]
    have selected : 0<r.toList.length+(fan a b).marks.length+(cs.map prune).length := by
      simp only [List.length_map]
      by_cases zero : cs.length=0
      · have empty := List.length_eq_zero_iff.mp zero
        have allEmpty : kids.flatMap labels=[] := fs.symm.trans (by rw [empty]; rfl)
        rw [allEmpty] at has; simp only [List.length_nil] at has; omega
      · omega
    have root := joinCharge r (fan a b) (cs.map prune) selected
    simp only [List.length_map] at root
    change (join r (fan a b) (cs.map prune)).fixed+1≤_
    omega
termination_by sizeOf p
decreasing_by
  subst p
  exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_filter.mp (by assumption)).1) (by simp_wf; omega)

#print axioms charge
#print axioms doMarks
end FramePrune
