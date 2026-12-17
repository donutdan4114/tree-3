import MarkedSpines

/-! Contracted finite spanning trees for the selected resources of a native
chart. Each fixed node has no fixed unary continuation. A fan mark lives at
a retained branching vertex. Its additional arms keep their native sizes. -/
namespace MarkedFrame
abbrev Values := Fin 3 → Nat
inductive Fan where
  | none
  | single (total : Fin 3)
  | double (edges total : Fin 3)
  deriving DecidableEq

inductive Frame where
  | node (run : Option (Fin 3)) (fan : Fan) (kids : List Frame)

def spacing := 1024

def runSize (p : Values) : Option (Fin 3) → Nat
  | none => 0
  | some i => spacing * p i

def Fan.leaves (p : Values) : Fan → Nat
  | .none => 0
  | .single i => spacing*p i
  | .double a b => spacing*(p b-p a)

def Fan.edges (p : Values) : Fan → Nat
  | .double a _ => spacing*p a
  | _ => 0

def expand (p : Values) : Frame → NativeCharts.Form
  | .node run fan kids =>
    .node (runSize p run) (fan.leaves p) (fan.edges p) (kids.map (expand p))

def Frame.fixed : Frame → Nat
  | .node _ _ kids => 1+(kids.map Frame.fixed).sum

def Frame.Normal : Frame → Prop
  | .node _ fan kids =>
    kids.length≠1 ∧ (fan≠.none → 3≤kids.length) ∧ ∀c∈kids, c.Normal

def Fan.marks : Fan → List (Fin 3)
  | .none => []
  | .single i => [i]
  | .double a b => [a,b]

def Frame.marks : Frame → List (Fin 3)
  | .node run fan kids => run.toList ++ fan.marks ++ kids.flatMap Frame.marks

def Fan.Ordered (p : Values) : Fan → Prop
  | .double a b => p a≤p b
  | _ => True

def Frame.Ordered (p : Values) : Frame → Prop
  | .node _ fan kids => fan.Ordered p ∧ ∀c∈kids, c.Ordered p

def model (p : Values) (F : Frame) := NativeCharts.build (expand p F)

theorem modelNode (p : Values) (r : Option (Fin 3)) (fan : Fan) (kids : List Frame) :
    model p (.node r fan kids)=MarkerRank.stem (runSize p r)
      (NativeCharts.base (fan.leaves p) (fan.edges p) (kids.map (model p))) := by
  simp only [model,expand,NativeCharts.build,List.map_map,Function.comp_def]; rfl

theorem fixedPositive (F : Frame) : 0<F.fixed := by cases F <;> simp only [Frame.fixed] <;> omega
theorem kidsBound (kids : List Frame) : kids.length≤(kids.map Frame.fixed).sum := by
  induction kids with
  | nil => simp
  | cons c kids ih =>
    have := fixedPositive c
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem countWell (p : Values) (F : Frame) (normal : F.Normal) :
    NativeCharts.WellFormed (expand p F) := by
  cases F with
  | node r f kids =>
    rw [Frame.Normal] at normal
    rw [expand,NativeCharts.WellFormed,List.length_map]
    refine ⟨?_,?_⟩
    · by_cases flat : f=.none
      · subst f; simpa [Fan.leaves,Fan.edges] using normal.1
      · have := normal.2.1 flat; omega
    · rintro c hc; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      exact countWell p x (normal.2.2 x hx)
termination_by sizeOf F
decreasing_by subst F; exact Nat.lt_trans (List.sizeOf_lt_of_mem hx) (by simp_wf; omega)

end MarkedFrame
