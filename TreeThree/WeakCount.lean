import NativeSheets
import TreeThree.SortedPairs

/-! Charge bounded classes before the remaining moves, regardless of
when they occurred. Handle one unrestricted plane with extra lines. -/
namespace TreeThree.WeakCount
open TreeResearch
variable {α β : Type} {R : α → α → Prop} {C : α → Nat}
  {xs ys : List α} {t k l n : Nat}


theorem mapOn {S : β → β → Prop} {D : β → Nat} (ok : Legal R C t xs) (f : α → β)
    (fits : ∀ x ∈ xs, D (f x) ≤ C x)
    (reflect : ∀ x ∈ xs, ∀ y ∈ xs, S (f x) (f y) → R x y) :
    Legal S D t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Nat.le_trans (fits x (.head _)) ok.1,?_,ih ok.2.2
      (fun y m => fits _ (.tail _ m))
      (fun y m z k => reflect _ (.tail _ m) _ (.tail _ k))⟩
    intro z m e
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 y a (reflect _ (.head _) _ (.tail _ a) e)

theorem lines (ok : Legal R C t xs) (group rank : α → Nat)
    (fits : ∀ x ∈ xs, group x < l ∧ rank x ≤ C x)
    (lift : ∀ x ∈ xs, ∀ y ∈ xs, group x = group y → rank x ≤ rank y → R x y) :
    t+xs.length+1 ≤ (t+1)*2^l := by
  let f (x : α) := NativeSheets.Tag.line (group x) (rank x)
  have play : NativeSheets.Play t (xs.map f) :=
    mapOn ok f (fun x m => (fits x m).2)
      (fun x m y b h => lift x m y b h.1 h.2)
  have h := NativeSheets.lineBound l t _ play (by
    intro u m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact (fits x a).1)
  rwa [List.length_map] at h

theorem charge (ok : Legal R C t xs) (P : α → Prop) (code : α → Nat)
    (fits : ∀ x ∈ xs, ¬ P x → code x < k)
    (same : ∀ x ∈ xs, ¬ P x → ∀ y ∈ xs, ¬ P y → code x = code y → R x y) :
    ∃ ys, Legal R C (t+k) ys ∧ xs.length ≤ k+ys.length ∧ ∀ y∈ys, y ∈ xs ∧ P y := by
  classical
  let keep (x : α) := decide (P x)
  let skip (x : α) := !(keep x)
  have lens (us : List α) : us.length = (us.filter keep).length + (us.filter skip).length := by
    induction us with
    | nil => rfl
    | cons x us ih =>
      dsimp only [skip] at ih
      cases e : keep x <;> simp [skip,e] <;> omega
  have bad : xs.Pairwise (fun x y => ¬ R x y) := by
    clear fits same
    induction xs generalizing t with
    | nil => exact .nil
    | cons x xs ih => exact List.pairwise_cons.mpr ⟨ok.2.1,ih ok.2.2⟩
  have rule (x : α) (a : x ∈ xs.filter skip) : x ∈ xs ∧ ¬P x := by
    simpa [skip,keep] using List.mem_filter.mp a
  have nd : ((xs.filter skip).map code).Nodup := by
    have gen (us : List α) (inc : ∀ x ∈ us, x ∈ xs.filter skip)
        (h : us.Pairwise (fun x y => ¬ R x y)) : (us.map code).Nodup := by
      induction us with
      | nil => exact .nil
      | cons x us ih =>
        obtain ⟨a,b⟩ := List.pairwise_cons.mp h
        refine List.nodup_cons.mpr ⟨?_,ih (fun y m => inc _ (.tail _ m)) b⟩
        intro mem
        obtain ⟨y,m,e⟩ := List.mem_map.mp mem
        obtain ⟨u,v⟩ := rule x (inc x (.head _))
        obtain ⟨q,r⟩ := rule y (inc y (.tail _ m))
        exact a _ m (same x u v y q r e.symm)
    exact gen _ (fun _ m => m) (bad.filter _)
  have len : ((xs.filter skip).map code).length ≤ (List.range k).length := by
    apply NativeChildren.count nd
    intro z m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (fits x (rule x a).1 (rule x a).2)
  rw [List.length_map,List.length_range] at len
  refine ⟨xs.filter keep,relax (DecimalExchange.insidePlay _ _ keep ok)
    (Nat.add_le_add_left len t),by have := lens xs; omega,?_⟩
  intro y m
  simpa [keep] using List.mem_filter.mp m

/-- A plane and l lines. The cost of a line is at least k plus its rank. -/
def loose (k : Nat) : Nat → Nat → Nat
  | 0, t => (t+2)*2^t
  | l+1, t => max ((t+2)*2^(t+(l+1))) (loose k l (2*t+1-k))

theorem easy (k l t : Nat) : (t+2)*2^(t+l) ≤ loose k l t := by
  cases l with
  | zero => exact Nat.le_refl _
  | succ l => exact Nat.le_max_left _ _

theorem plane (ok : Legal R C t xs) (P : α → Prop) (a b i r : α → Nat)
    (pair : ∀ x ∈ xs, P x → a x + b x ≤ C x)
    (line : ∀ x ∈ xs, ¬P x → i x < l ∧ k + r x ≤ C x)
    (both : ∀ x ∈ xs, P x → ∀ y ∈ xs, P y → a x ≤ a y → b x ≤ b y → R x y)
    (single : ∀ x ∈ xs, ¬P x → ∀ y ∈ xs, ¬P y → i x = i y → r x ≤ r y → R x y) :
    t+xs.length+1 ≤ loose k l t := by
  classical
  induction l using Nat.strongRecOn generalizing t xs i with
  | ind l ih =>
    cases xs with
    | nil =>
      exact Nat.le_trans (Nat.le_trans (Nat.le_succ (t+1))
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) (easy _ _ _)
    | cons x xs =>
      by_cases h : P x
      · have size := Nat.le_trans (pair x (.head _) h) ok.1
        have low (y) (m : y ∈ xs) (g : P y) : a y < a x ∨ b y < b x := by
          apply Classical.byContradiction
          intro bad
          exact ok.2.1 _ m (both x (.head _) h y (.tail _ m) g (by omega) (by omega))
        let group (y) := if P y then if a y < a x then a y else a x + b y else t+i y
        let rank (y) := if P y then if a y < a x then b y else a y else r y
        have fit : ∀ y ∈ xs, group y < t+l ∧ rank y ≤ C y := by
          intro y m
          by_cases g : P y
          · have := pair y (.tail _ m) g
            have := low y m g
            simp only [group,rank,if_pos g]
            split <;> omega
          have := line y (.tail _ m) g
          simp only [group,rank,if_neg g]
          omega
        have bound := lines ok.2.2 group rank fit (by
          intro y m z j eq le
          by_cases u : P y <;> by_cases v : P z
          · have := low y m u
            have := low z j v
            apply both y (.tail _ m) u z (.tail _ j) v
            all_goals simp only [group,rank,if_pos u,if_pos v] at eq le
            all_goals by_cases o : a y < a x <;> by_cases p : a z < a x <;>
              simp [o,p] at eq le <;> omega
          · have := low y m u
            simp only [group,if_pos u,if_neg v] at eq
            split at eq <;> omega
          · have := low z j v
            simp only [group,if_neg u,if_pos v] at eq
            split at eq <;> omega
          simp only [group,rank,if_neg u,if_neg v] at eq le
          exact single y (.tail _ m) u z (.tail _ j) v (by omega) le)
        rw [List.length_cons,show t+(xs.length+1)+1=t+1+xs.length+1 by omega]
        exact Nat.le_trans bound (easy _ _ _)
      have top := line x (.head _) h
      have price := ok.1
      cases l with
      | zero => omega
      | succ l =>
        let keep y := P y ∨ i y ≠ i x
        have cheap (y) (m : y ∈ xs) (g : ¬keep y) : r y < r x := by
          have py : ¬P y := fun u => g (.inl u)
          have eq : i x = i y := by
            apply Classical.byContradiction
            intro e
            exact g (.inr (Ne.symm e))
          exact Nat.lt_of_not_ge fun le => ok.2.1 _ m
            (single x (.head _) h y (.tail _ m) py eq le)
        obtain ⟨ys,leg,sz,all⟩ := charge ok.2.2 keep r cheap (by
          intro y m u z n v eq
          apply single y (.tail _ m) (fun g => u (.inl g)) z (.tail _ n) (fun g => v (.inl g))
          · exact (Classical.byContradiction (fun e => u (.inr e)) : i y = i x).trans
              (Classical.byContradiction (fun e => v (.inr e)) : i z = i x).symm
          exact Nat.le_of_eq eq)
        let j y := if i y < i x then i y else i y - 1
        have diff (y) (m : y ∈ ys) (g : ¬P y) : i y ≠ i x :=
          (all y m).2.resolve_left g
        have sub (y) (m : y ∈ ys) : y ∈ x::xs := .tail _ (all _ m).1
        have cap := ih l (Nat.lt_succ_self _) (t:=2*t+1-k) (xs:=ys)
          (relax leg (by omega)) j (fun y m => pair y (sub _ m)) (by
            intro y m g
            have := line y (sub y m) g
            have := diff _ m g
            unfold j
            split <;> omega)
          (fun y m g z n => both y (sub _ m) g z (sub _ n)) (by
            intro y m g z n f eq le
            have := diff y m g
            have := diff z n f
            apply single y (sub _ m) g z (sub _ n) f _ le
            unfold j at eq
            split at eq <;> split at eq <;> omega)
        rw [loose,List.length_cons]
        exact Nat.le_trans (by omega : t+(xs.length+1)+1 ≤ 2*t+1-k+ys.length+1)
          (Nat.le_trans cap (Nat.le_max_right _ _))

#print axioms plane
end TreeThree.WeakCount
