import TreeThree.BinPattern
import OuterReserveSaturation

/-! Truncate each free unary run to v, then replace it by v forks. All
lead trees of size at most v still embed. This reduces three infinite
families to three individual test trees. -/
namespace TreeThree.BinSaturation
open StandardTree NativeChildren BinarySpine NativeChartBounds
open NativeBranches (real graft)
open NativeComb (Mono push leaf)
open OuterReserveSaturation BinPattern
open MarkerRank (stem unary)
open BinaryNative (top)

def packed : Nat → Mono → Mono
  | 0,x => x
  | n+1,x => push true (packed n x)

theorem chain {v : Nat} {A B C : Mono} (a : Dom v A B) (b : Dom v B C) :
    Dom v A C := fun p h e => b p h (a p h e)

theorem self (v : Nat) (x : Mono) : Dom v x x := fun _ _ e => e

theorem same {v n : Nat} {a b : Fin n → Mono} (each : ∀ i, Dom v (a i) (b i)) :
    Dom v (graft 0 a) (graft 0 b) := by
  intro p h e
  apply (graftCases p b).mpr
  rcases (graftCases p a).mp e with ⟨g,inj,arms⟩|⟨i,sub⟩
  · exact Or.inl ⟨g,inj,fun i => each _ _ (Nat.le_trans (Nat.le_of_lt (smaller p i)) h) (arms i)⟩
  · exact Or.inr ⟨i,each _ _ h sub⟩

theorem branch {v : Nat} {A B : Mono} (ab : Dom v A B) :
    Dom v (push true A) (push true B) := by
  apply same
  intro i
  unfold NativeComb.arms
  split
  · exact ab
  · exact self _ _

theorem more {v : Nat} {A B : Mono} (ab : Dom v A B) :
    Dom v (unary A) (push true B) := by
  intro p h e
  apply (graftCases p (NativeComb.arms true B)).mpr
  rcases (graftCases p (fun _ : Fin 1 => A)).mp e with ⟨g,inj,each⟩|⟨i,sub⟩
  · exact Or.inl ⟨fun _ => (0 : Fin 2),fun i j _ => inj i j (Subsingleton.elim _ _),
      fun i => ab _ (Nat.le_trans (Nat.le_of_lt (smaller p i)) h) (each i)⟩
  · exact Or.inr ⟨(0 : Fin 2),ab _ h sub⟩

private theorem expand {v : Nat} {A B : Mono} (ab : Dom v A B)
    (m k : Nat) (le : m ≤ k) : Dom v (stem m A) (packed k B) := by
  induction k generalizing m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact ab
  | succ k ih =>
    cases m with
    | succ m => exact more (ih _ (by omega))
    | zero =>
      intro p h e
      exact (graftCases p (NativeComb.arms true (packed k B))).mpr
        (Or.inr ⟨(0 : Fin 2),ih 0 (Nat.zero_le _) p h e⟩)

theorem fill {v : Nat} {A B : Mono} (ab : Dom v A B) (m : Nat) :
    Dom v (stem m A) (packed v B) := chain (trimStem m v A) (expand ab _ _ (Nat.min_le_right _ _))

def pattern (a b c : Nat) (endTree : Mono) :=
  stem a (push true (stem b (push true (stem c endTree))))

theorem shrink (v a b c : Nat) (x : Mono) :
    Dom v (pattern a b c x) (packed (3*v+2) x) := by
  have sum (j k : Nat) : packed (j+k) x = packed j (packed k x) := by
    induction j with
    | zero => simp [packed]
    | succ j ih => rw [Nat.succ_add,packed,ih]; rfl
  have split : packed (3*v+2) x = packed v (push true (packed v (push true (packed v x)))) := by
    rw [show 3*v+2=v+((v+(v+1))+1) by omega,sum,packed,sum,packed]
  rw [split]
  exact fill (branch (fill (branch (fill (self v x) c)) b)) a

theorem dense_eq (n : Nat) : packed n leaf = dense n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packed,ih]
    unfold dense
    rw [List.replicate_succ]
    rfl

theorem cap_eq (n : Nat) : packed n BinPattern.star = BinPattern.cap n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packed,ih,BinPattern.cap]

theorem capped (v a b c : Nat) :
    Dom v (pattern a b c BinPattern.star) (BinPattern.cap (3*v+2)) := by
  rw [←cap_eq]
  exact shrink _ _ _ _ _

theorem denseCore (v a b c : Nat) : Dom v (pattern a b c leaf) (dense (3*v+2)) := by
  rw [←dense_eq]
  exact shrink _ _ _ _ _

theorem tripleCore (v a b c : Nat) :
    Dom v (triple (pattern a b c leaf)) (triple (dense (3*v+2))) := by
  apply same
  intro i
  unfold arms3
  split
  · exact denseCore _ _ _ _
  · exact self _ _

theorem sideCore (v a b c : Nat) :
    Dom v (side (pattern a b c leaf)) (side (dense (3*v+2))) := by
  apply same
  intro i
  unfold CompilerMarkers.pairKids
  split
  · exact self _ _
  · exact denseCore _ _ _ _

theorem spine (a b c : Nat) :
    NativeComb.tree (ChartCore.spine a [b,c]) = pattern a b c leaf := by
  have lead (n : Nat) (xs : List Bool) :
      NativeComb.tree (List.replicate n false ++ xs) = stem n (NativeComb.tree xs) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,NativeComb.tree,ih,OuterReserveIdeal.unary]
      rfl
  simp only [ChartCore.spine,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    lead,NativeComb.tree,List.append_nil,pattern]
  have := lead c []
  rw [List.append_nil] at this
  rw [this]
  rfl

end TreeThree.BinSaturation
