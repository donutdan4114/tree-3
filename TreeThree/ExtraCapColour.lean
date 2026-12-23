import TreeThree.ExtraCapLabels

/-! Removing an initial terminal preserves the entire green skeleton.
A red tree here means any tree with at least one terminal. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper

abbrev Lang (b : Code) := Code.tree .unit [b]
def tip (x : Raw) := Raw.node (some 0) x []

inductive Red : Raw → Prop where
  | tip (x : Raw) : Red (tip x)
  | green {xs : List Raw} {p} : p ∈ xs → Red p → Red (green xs)

theorem root {b y} (v : Valid (Lang b) y) :
    (∃ x, y = tip x ∧ Valid b x) ∨ (∃ xs, y = green xs ∧ ∀ u∈xs, Valid (Lang b) u) := by
  cases v with
  | @node _ _ t x ys arity label all =>
    cases t with
    | some j =>
      cases j with
      | succ j => simp [rootType] at label; cases label
      | zero =>
        have len : ys.length = 0 := by simp at arity; omega
        have en : ys = [] := List.eq_nil_of_length_eq_zero len
        subst ys
        exact .inl ⟨x,rfl,label⟩
    | none =>
      change Valid .unit x at label
      cases label
      exact .inr ⟨ys,rfl,all⟩

theorem clear {y} (v : Valid U y) : ∃ xs, y = green xs ∧ ∀ u∈xs, Valid U u := by
  cases v with
  | @node _ _ t x ys arity label all =>
    cases t with
    | some j => change Valid .empty x at label; cases label
    | none =>
      change Valid .unit x at label
      cases label
      exact ⟨ys,rfl,all⟩

theorem clearLang {y} (v : Valid U y) (b : Code) : Valid (Lang b) y := by
  induction eq : cost y using Nat.strongRecOn generalizing y with
  | ind n ih =>
    obtain ⟨xs,rfl,all⟩ := clear v
    refine .node (.inl rfl) Valid.unit ?_
    intro z m
    exact ih _ (by have := cost_member m; rw [green,cost] at eq; omega) (all _ m) rfl

theorem separate {x y} (h : Red x) (v : Valid U y) : ¬ Emb x y := by
  induction eq : cost y using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    obtain ⟨ys,rfl,all⟩ := clear v
    have child (z) (m : z ∈ ys) (x) (hx : Red x) : ¬ Emb x z :=
      ih _ (by have := cost_member m; rw [green,cost] at eq; omega) hx (all z m) rfl
    intro e
    cases h with
    | tip =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,m,k⟩
      · contradiction
      exact child z m _ (.tip _) k
    | green m h =>
      rcases Emb.node_iff.mp e with ⟨_,_,f,_,sub⟩|⟨z,k,d⟩
      · obtain ⟨i,rfl⟩ := List.get_of_mem m
        exact child _ (ys.get_mem (f i)) _ h (sub i)
      exact child z k _ (.green m h) d

def First (z : Raw) :=
  (∃ a, z = tip a) ∨ ∃ x xs, z = green (x::xs) ∧ Red x

def Wide (z : Raw) := ∃ x y xs, z = green (x::y::xs)

theorem First.red {z} (h : First z) : Red z := by
  rcases h with ⟨a,rfl⟩|⟨x,xs,rfl,m⟩
  · exact .tip _
  exact .green (.head _) m

def dye (f : Raw → Raw) : Raw → Raw
  | .node none x xs => .node none x (xs.map (dye f))
  | .node (some i) x xs => .node (some i) (f x) (xs.map (dye f))
  | z => z

@[simp] theorem dye_green (f xs) : dye f (green xs) = green (xs.map (dye f)) := by
  rw [green,dye]; rfl

@[simp] theorem dye_tip (f x) : dye f (tip x) = tip (f x) := by
  rw [tip,dye]; rfl

theorem Red.dyeRed {x} (h : Red x) (f) : Red (dye f x) := by
  induction h with
  | tip => rw [dye_tip]; exact .tip _
  | green m _ ih => rw [dye_green]; exact .green (List.mem_map_of_mem m) ih

theorem dyeClear {x} (h : Valid U x) (f) : dye f x = x := by
  induction eq : cost x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨xs,rfl,all⟩ := clear h
    rw [dye_green]
    apply congrArg green
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _); exact fun y m =>
      ih _ (by have := cost_member m; rw [green,cost] at eq; omega) (all y m) rfl

private inductive Change (b : Code) (x : Raw) (f : Raw → Raw) : Header where
  | free : Change b x f none .unit [] none .unit
  | tip {y} : Valid b y → ¬ Emb x y → Change b x f (some 0) y [] (some 0) (f y)

private theorem changeReflect {b c x f} (h : ∀ y, Valid b y → ¬ Emb x y → MapOK b c x f y) :
    HeaderReflects (Change b x f) := by
  intro t a k u v t' a' k' v' p q e
  cases p <;> cases q
  · exact ⟨rfl,.unit,Match.nil ..⟩
  rename_i a na d nd
  exact ⟨rfl,(h _ a na).reflect _ d nd e,Match.nil ..⟩

private theorem paintOne {b c x f} (h : ∀ y, Valid b y → ¬ Emb x y → MapOK b c x f y)
    {y} (v : Valid (Lang b) y) (m : ¬ Emb (tip x) y) :
    Lift (Change b x f) y (dye f y) ∧ Valid (Lang c) (dye f y) ∧ cost (dye f y) ≤ cost y := by
  induction eq : cost y using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rcases root v with ⟨a,rfl,va⟩|⟨xs,rfl,all⟩
    · have na : ¬ Emb x a := fun e => m (Emb.node_iff.mpr (.inl ⟨rfl,e,Match.nil ..⟩))
      have ok := h _ va na
      rw [dye_tip]
      refine ⟨.node (kept:=[]) .rfl (.tip va na) rfl (fun i => i.elim0),
        .node (.inr rfl) ok.valid (by simp),?_⟩
      rw [←eq]
      simp [tip,cost,ok.fee]
    have kids (z) (k : z∈xs) := ih _ (by have := cost_member k; rw [green,cost] at eq; omega)
      (all z k) (fun e => m (.dive k e)) rfl
    rw [dye_green]
    have len : xs.length = (xs.map (dye f)).length := by simp
    refine ⟨.node (kept:=xs) (.of_eq (by simp)) .free len ?_,.node (.inl rfl) Valid.unit ?_,?_⟩
    · intro i
      simp only [List.get_eq_getElem,List.getElem_map]
      exact (kids _ (xs.get_mem i)).1
    · intro z mz
      obtain ⟨u,k,rfl⟩ := List.mem_map.mp mz
      exact (kids u k).2.1
    rw [←eq]
    simp only [green,cost,List.map_map]
    apply Nat.add_le_add_left
    have le (z) (k : z∈xs) := (kids z k).2.2
    clear kids v m eq all len
    induction xs with
    | nil => exact Nat.le_refl _
    | cons z xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (le _ (.head _)) (ih (fun a ha => le a (.tail _ ha)))

theorem repaint {b c x f} (h : ∀ y, Valid b y → ¬ Emb x y → MapOK b c x f y) :
    ∀ y, Valid (Lang b) y → ¬ Emb (tip x) y → MapOK (Lang b) (Lang c) (tip x) (dye f) y := by
  intro y v m
  obtain ⟨a,b,c⟩ := paintOne h v m
  exact ⟨b,c,fun z vz mz => liftReflects (changeReflect h) a (paintOne h vz mz).1⟩

#print axioms repaint
end TreeThree.ExtraCap
