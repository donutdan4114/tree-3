import TreeThree.ShiftClass
import TreeThree.ShiftOrder
import TreeThree.ShiftGood
import TreeThree.ShiftCross

/-! Transport a whole continuation, with no restriction on how
often the marked and unmarked trees alternate. Each budget is
increased by the same constant, independent of the length. -/
namespace TreeThree.ShiftReplay
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open T5 (arms frame)
open DModel (raw view)
open Small (hit E)
open Shift (Clean Payload Mark shape)

abbrev Moves (p Y : Small.Bi) (w : Bi) := Seven.permit hit p Y (unary B w) 0 0

variable {p Y q Z T : Small.Bi} {w v A D : Bi} {xs : List Small.Bi} {t d : Nat}
  {code : Mark → Bi} {low : Bi → Bi} {guard : Bi → Prop}

structure Rules (w v : Bi) (q Z : Small.Bi) (d : Nat) (code : Mark → Bi) (low : Bi → Bi)
    (guard : Bi → Prop) : Prop where
  mark : ∀ x, Enters (unary B v) (code x)
  avoid : ∀ {A}, Clean A → ¬ Enters (unary B v) (low A)
  order : ∀ x y, Enters (code x) (code y) → Enters (shape w false x) (shape w false y)
  cross : ∀ {A}, Has A → Clean A → ∀ x, Enters (low A) (code x) → Enters A (shape w false x)
  cancel : ∀ {A D}, Enters (low A) (low D) → Enters A D
  valid : ∀ x, Moves q Z v (real (code x)) ∧ guard (code x)
  clean : ∀ {A}, Clean A → Has A → Moves q Z v (real (low A)) ∧ guard (low A)
  cost : ∀ x, (code x).nodes.length ≤ (shape w false x).nodes.length + d
  price : ∀ A, (low A).nodes.length ≤ A.nodes.length + d

def Image (w : Bi) (code : Mark → Bi) (low : Bi → Bi) (X V : Bi) :=
  (Clean X ∧ V = low X) ∨ ∃ u, Same (shape w false u) X ∧ V = code u

variable (r : Shift.Order p Y w) (f : Rules w v q Z d code low guard)

include f in
theorem reflect {X V : Bi} (h : Image w code low A X) (g : Image w code low D V)
    (m : Has A) (e : Enters X V) : Enters A D := by
  rcases h with ⟨a,rfl⟩|⟨x,a,rfl⟩ <;> rcases g with ⟨b,rfl⟩|⟨y,b,rfl⟩
  · exact f.cancel e
  · exact into (f.cross m a y e) b.1
  · exact (f.avoid b (into (f.mark x) e)).elim
  exact into a.2 (into (f.order x y e) b.1)

include r f in
theorem encode (h : Moves p Y w T) :
    ∃ V, Image w code low (raw (view T)) V ∧ V.nodes.length ≤ T.n + d ∧
      Moves q Z v (real V) ∧ guard V := by
  have sz := DModel.size h.1.1.1.1
  rcases ShiftClass.classify r h with ⟨a,_⟩|⟨x,a⟩
  · refine ⟨_,.inl ⟨a,rfl⟩,?_,f.clean a (DModel.mark h.1.1.1.1)⟩
    rw [←sz]
    exact f.price _
  refine ⟨_,.inr ⟨x,a,rfl⟩,?_,f.valid x⟩
  rw [←sz]
  exact (f.cost x).trans (Nat.add_le_add_right (EChain.mono a.1) _)

include r f in
theorem replay (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Moves p Y w T) :
    ∃ ys, TreeLegal (t+d) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, Moves q Z v U ∧ ∃ V, U = real V ∧ guard V ∧
        ∃ T ∈ xs, Image w code low (raw (view T)) V := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨V,hv,le,el,g⟩ := encode r f h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real V::ys,⟨le.trans (Nat.add_le_add_right ok.1 _),?_,?_⟩,by simp [len],?_⟩
    · intro U m e
      obtain ⟨_,D,rfl,_,P,mem,hD⟩ := each U m
      have cmp := reflect f hv hD (DModel.mark h.1.1.1.1) ((NativeBranches.exact ..).mpr e)
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1).1
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp)
          (DModel.original (all P (.tail _ mem)).1.1.1.1).2))
    · rw [show t+d+1=t+1+d by omega]
      exact leg
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨el,V,rfl,g,T,.head _,hv⟩
    obtain ⟨a,D,b,c,P,n,l⟩ := each U m
    exact ⟨a,D,b,c,P,.tail _ n,l⟩

theorem fee (a : Payload w) (b : Payload v) (x : Mark) :
    (shape v true x).nodes.length ≤ (shape w false x).nodes.length + 3 := by
  cases x with
  | root => rw [shape,shape,a.size,b.size]; decide
  | plain xs _ =>
    simp only [shape,if_true,Bool.false_eq_true,if_false]
    rw [Spare.price b.size,T5.frameSize a.size,T5.frameSize b.size]
  | side xs _ X _ _ =>
    rw [shape,shape,T5.frameSize a.size,T5.frameSize b.size]
    omega
  | twin xs _ =>
    rw [shape,shape,T5.frameSize a.size,T5.frameSize b.size]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,Function.comp_def,T5.main,
      T5.slot,List.sum_cons,a.size,b.size]
    omega

/-- The original three-vertex payment also works over a whole sequence.
In this form, no mixed side changes. -/
theorem paidRules (a : Payload w) (s : Shift.Order q Z v) :
    Rules w v q Z 3 (shape v true) Greens.low (fun _ => True) where
  mark := Shift.tag v true
  avoid := by
    intro X c
    have no := c.avoid s.payload
    rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact GreensLow.avoid T5.chain no
    exact GreensLow.avoid T5.stars no
  order := ShiftOrder.reflect a s.payload
  cross := fun b c => ShiftCross.paidCross a s.payload b c
  cancel := GreensLow.reflect
  valid := fun x => ⟨ShiftGood.valid s x,trivial⟩
  clean := fun c _ => ⟨ShiftGood.low s c,trivial⟩
  cost := fee a s.payload
  price := by intro X; rw [GreensLow.size]; omega

include r in
theorem paid (s : Shift.Order q Z v) (t : Nat) :
    peak t (Moves p Y w) ≤ peak (t+3) (Moves q Z v) := by
  obtain ⟨xs,h,k,l⟩ := (peakSpec t (Moves p Y w)).1
  obtain ⟨ys,g,n,m⟩ := replay r (paidRules r.payload s) h k
  have le := (peakSpec (t+3) (Moves q Z v)).2 ys g (fun U u => (m U u).1)
  rwa [n,l] at le

#print axioms replay
#print axioms paid
end TreeThree.ShiftReplay
