import TreeThree.WeakCombPlane

/-! The first lower-fork tree cuts both remaining planes. A path
at this step fits into the same argument by adjoining a terminal
fork. Each plane then uses at most nineteen lines. -/
namespace TreeThree.WeakComb
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

variable {u v w : Nat} {ys : List Piece} {x y : Piece}

theorem cutoff (l : Low x) (fit : fee x ≤ 20) :
    ∃ a b, a+b ≤ 19 ∧ Hit x (.o a b) := by
  rcases l with ⟨a,rfl⟩|⟨a,b,rfl⟩
  · rw [fee] at fit
    exact ⟨a,0,by omega,pathOne (by omega)⟩
  rw [fee] at fit
  exact ⟨a,b,by omega,ident _⟩

def lateGroup (u v a : Nat) (x : Piece) :=
  let j := index a (coord u v x).1 (coord u v x).2
  match x with
  | .o _ _ => 1+j
  | .t _ _ _ => 20+j
  | _ => 0

theorem lateSlot (u v a i j) :
    lateGroup u v a (slot u v i j) = 20+index a i j := by
  unfold lateGroup
  rw [slotCoord]
  unfold slot
  split_ifs <;> rfl

def Late (u v a : Nat) (x : Piece) :=
  (∃ i, x = .p i) ∨ (∃ i j, x = .o i j ∧ index a i j < 19) ∨
    (∃ i j, x = slot u v i j ∧ index a i j < 19)

theorem late (h : a+b ≤ 19) (k : Within u v x) (no : ¬ Hit (.o a b) x) :
    Late u v a x := by
  rcases k with g|⟨i,j,rfl⟩|⟨i,j,rfl⟩
  · exact .inl g
  · exact .inr (.inl ⟨i,j,rfl,(indexSmall (v:=b) (fun p =>
      no (oneMono p.1 p.2))).trans_le h⟩)
  exact .inr (.inr ⟨i,j,rfl,(indexSmall (v:=b) (fun p =>
    no (slotHit u v p.1 p.2))).trans_le h⟩)

theorem lateBound (l : Late u v a x) : lateGroup u v a x < 39 := by
  rcases l with ⟨i,rfl⟩|⟨i,j,rfl,k⟩|⟨i,j,rfl,k⟩
  · exact Nat.zero_lt_succ _
  · simp only [lateGroup,coord]
    omega
  rw [lateSlot]
  omega

theorem lateOrder (l : Late u v a x) (r : Late u v a y)
    (eq : lateGroup u v a x = lateGroup u v a y) (le : fee x ≤ fee y) : Hit x y := by
  rcases l with ⟨i,rfl⟩|⟨i,j,rfl,s⟩|⟨i,j,rfl,s⟩ <;>
    rcases r with ⟨k,rfl⟩|⟨k,m,rfl,d⟩|⟨k,m,rfl,d⟩ <;>
    (try simp only [lateSlot,slotCost] at eq le) <;>
    (try simp only [lateGroup,coord,fee] at eq le) <;> try omega
  · exact monoPath (by omega)
  · have h := indexOrder (Nat.add_left_cancel eq) (by omega)
    exact oneMono h.1 h.2
  have h := indexOrder (Nat.add_left_cancel eq) (by omega)
  exact slotOrder u v h.1 h.2

theorem lines (ok : Play t ys) (limit : t ≤ 21) (all : ∀ x ∈ ys, Late u v a x) :
    t+ys.length < 844424930131964 := by
  have cap := WeakCount.lines (l:=39) ok (lateGroup u v a) fee
    (fun x m => ⟨lateBound (all x m),le_rfl⟩)
    (fun x m y n => lateOrder (all x m) (all y n))
  omega

theorem afterTwo (h : u+v+w ≤ 1) (ok : Play 7 ys)
    (ban : ∀ x ∈ ys, ¬ Enters (two u v w) (tree x)) :
    7+ys.length < 844424930131964 := by
  obtain ⟨pre,tail,rfl,out,kind⟩ := GlobalExchange.splitAt Low ys
  obtain ⟨init,post,_⟩ := GlobalExchange.splitLegal ok
  have cap := before (u:=u) (v:=v) init (fun x m =>
    within h (ban x (List.mem_append_left _ m))) out
  rw [List.length_append]
  rcases kind with rfl|⟨x,rest,rfl,l⟩
  · rw [List.length_nil]
    omega
  obtain ⟨a,b,fit,e⟩ := cutoff l (post.1.trans cap)
  have small (y : Piece) (m : y ∈ rest) : Late u v a y :=
    late fit (within h (ban y (List.mem_append_right _ (.tail _ m)))) (fun d =>
      post.2.1 _ m (compose e d))
  have := lines post.2.2 (by omega) small
  rw [List.length_cons]
  omega

#print axioms afterTwo
end TreeThree.WeakComb
