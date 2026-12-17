import NativeChartBounds

namespace NativeChartLabels
open NativeCharts NativeComb NativeBranches

/-- The binary left-child/right-sibling representation of an ordered forest. -/
inductive Shape where
  | empty
  | join (kids siblings : Shape)
  deriving DecidableEq

def forest (kids : List Shape) := kids.foldr Shape.join .empty
def shape : Form → Shape
  | .node _ _ _ kids => forest (kids.map shape)

def joints : Shape → Nat
  | .empty => 0
  | .join a b => 1+joints a+joints b

theorem forestEq {xs ys : List Shape} (e : forest xs=forest ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih => cases ys with
    | nil => contradiction
    | cons y ys => exact List.cons.injEq .. |>.mpr ⟨(Shape.join.inj e).1,ih (Shape.join.inj e).2⟩

theorem forestCount (xs : List Shape) : joints (forest xs)=(xs.map (fun s => joints s+1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 1+joints x+joints (forest xs)=_; rw [ih]; simp [Nat.add_comm]

theorem shapeCount (f : Form) : joints (shape f)+1=size f := by
  cases f with
  | node k l e kids =>
    rw [shape,size,forestCount,List.map_map]
    have eq : kids.map ((fun s => joints s+1) ∘ shape)=kids.map size := by
      apply List.map_congr_left; intro x mem; exact shapeCount x
    rw [eq]; omega
termination_by sizeOf f
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

def bits : Shape → List Bool
  | .empty => [false]
  | .join a b => bits a ++ bits b ++ [true]

def shift (stack : List Shape) : Bool → List Shape
  | false => .empty :: stack
  | true => match stack with
    | y::x::s => .join x y :: s
    | _ => []

theorem decode (s : Shape) (stack : List Shape) : (bits s).foldl shift stack=s::stack := by
  induction s generalizing stack with
  | empty => rfl
  | join a b ha hb => simp [bits,List.foldl_append,ha,hb,shift]

theorem bitsInj {a b : Shape} (e : bits a=bits b) : a=b :=
  (List.cons.inj ((decode a []).symm.trans ((congrArg (fun l : List Bool => l.foldl shift []) e).trans (decode b [])))).1

theorem bitsLength (s : Shape) : (bits s).length=2*joints s+1 := by
  induction s with
  | empty => rfl
  | join a b ha hb => simp [bits,joints,ha,hb]; omega

def number : List Bool → Nat
  | [] => 1
  | false::xs => 2*number xs
  | true::xs => 2*number xs+1

theorem numberPos (xs : List Bool) : 0<number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp [number] <;> omega

theorem numberInj {xs ys : List Bool} (eq : number xs=number ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => have h := numberPos ys; cases y <;> simp [number] at eq <;> omega
  | cons x xs ih => cases ys with
    | nil => have h := numberPos xs; cases x <;> simp [number] at eq <;> omega
    | cons y ys =>
      cases x <;> cases y <;> simp only [number] at eq
      all_goals first | exact congrArg (_::·) (ih (by omega)) | omega

theorem numberBound (xs : List Bool) : number xs<2^(xs.length+1) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp only [number,List.length_cons,Nat.pow_succ _ (xs.length+1)] <;> omega

def tag (f : Form) := number (bits (shape f))

theorem tagEq {f g : Form} (eq : tag f=tag g) : shape f=shape g := bitsInj (numberInj eq)

theorem tagBound (f : Form) {z : Nat} (small : size f≤z) : tag f<4^(z+1) := by
  have b := numberBound (bits (shape f))
  rw [bitsLength] at b
  have c := shapeCount f
  have e : 4^(z+1)=2^(2*(z+1)) := (Nat.pow_mul 2 2 (z+1)).symm
  rw [e]
  exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))

theorem flattenLength {α : Type} (g : α→List Nat) (xs : List α) :
    (xs.flatMap g).length=(xs.map (fun a => (g a).length)).sum := by simp [List.length_flatMap]

theorem timesSum {α : Type} (g : α→Nat) (m : Nat) (xs : List α) :
    (xs.map (fun a => m*g a)).sum=m*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

theorem width (f : Form) : (coords f).length=3*size f := by
  cases f with
  | node k l e kids =>
    rw [coords,size,List.length_append,flattenLength]
    have eq : kids.map (fun a => (coords a).length)=kids.map (fun a => 3*size a) := by
      apply List.map_congr_left; intro a mem; exact width a
    rw [eq,timesSum,Nat.mul_add]; simp
termination_by sizeOf f
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

#print axioms tagEq
#print axioms tagBound
#print axioms width
end NativeChartLabels
