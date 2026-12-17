import PairTags
import NativeChildren
import DeleteIndex

namespace PairContainers
open NativeBranches NativeComb CompilerMarkers PairTags MarkerRank

def items (bar : Mono) : List Mono → Mono
  | [] => bar
  | x::xs => tri x (items bar xs) bar

theorem withBar (bar : Mono) (xs : List Mono) : Enters bar (items bar xs) := by
  cases xs with
  | nil => exact ident _
  | cons x xs => exact triChild₂ (ident _)

theorem tooLarge (bar x : Mono) (xs : List Mono) : ¬Enters (items bar (x::xs)) bar := by
  intro cmp; have h := embSize cmp
  change (tri _ _ _).nodes.length≤_ at h
  rw [triSize] at h; omega

theorem safeList {d : Nat} (large : 3<d) (h : Nat) (xs : List Mono)
    (heads : ∀ x∈xs, ¬ Enters (marker d h) x) : ¬Enters (marker d (h+1)) (items (marker d h) xs) := by
  have nb : ¬Enters (marker d (h+1)) (marker d h) := by rw [markerOrder]; omega
  induction xs with
  | nil => exact nb
  | cons x xs ih =>
    intro e
    obtain ⟨i,hit⟩ := forcedDive _ _ _ _ large e
    rcases cases3 i with rfl|rfl|rfl
    · exact avoidUp (by omega) (Nat.le_succ h) (heads x (by simp)) hit
    · exact ih (fun z hz => heads z (List.mem_cons_of_mem x hz)) hit
    · exact nb hit

theorem itemsReflect (bar : Mono) (xs ys : List Mono) (heads : ∀ y∈ys, ¬Enters bar y)
    (e : Enters (items bar xs) (items bar ys)) : NativeWQO.Sub Enters xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact (tooLarge bar x xs e).elim
  | cons y ys ih =>
    cases xs with
    | nil => exact NativeWQO.nilSub _
    | cons x xs =>
      let below := fun z (mem : z∈ys) => heads z (List.mem_cons_of_mem y mem)
      have blocked := heads y (by simp)
      rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨i,hit⟩
      · have a : f 1≠0 := by
          intro eq; have w := hit 1; rw [eq] at w
          exact blocked (compose (withBar bar xs) w)
        have b : f 2≠0 := by
          intro eq; have w := hit 2; rw [eq] at w; exact blocked w
        obtain ⟨hd,ord|rev⟩ := PairTags.slots inj a b
        · have w := hit 0; rw [hd] at w
          have tail := hit 1; rw [ord.1] at tail
          exact .take w (ih xs below tail)
        · have w := hit 0; rw [hd] at w
          have tail := hit 1; rw [rev.1] at tail
          cases xs with
          | nil => exact .take w (NativeWQO.nilSub _)
          | cons z zs => exact (tooLarge bar z zs tail).elim
      · rcases cases3 i with rfl|rfl|rfl
        · exact (blocked (compose (withBar bar (x::xs)) hit)).elim
        · exact .skip (ih (x::xs) below hit)
        · exact (tooLarge bar x xs hit).elim

def fields (head : Mono) (side : Fin r → Mono) : Fin (r+1) → Mono := Fin.cases head side
def shell (head : Mono) (side : Fin r → Mono) := graft 0 (fields head side)

theorem hasSlot {mark : Mono} {r : Nat} {head : Mono} {side : Fin r → Mono}
    (i : Fin r) (h : Enters mark (side i)) : Enters mark (shell head side) :=
  enterChild _ (fields head side) i.succ h

theorem onto {f : Fin n → Fin n} (inject : ∀ i j, f i=f j → i=j) (k : Fin n) : ∃ i, f i=k := by
  classical
  apply Classical.byContradiction; intro no
  let g (i : Fin n) := DeleteIndex.undo k (f i) (fun eq => no ⟨i,eq⟩)
  have sec (i) : DeleteIndex.skip k (g i)=f i := DeleteIndex.back ..
  have := NativeChildren.finiteInjection g (fun i j eq => inject i j
    ((sec i).symm.trans ((congrArg (DeleteIndex.skip k) eq).trans (sec j))))
  have := k.isLt; omega

theorem slotReflect {r : Nat} (pos : 0<r) {bar head tail : Mono} {left right : Fin r → Mono}
    (marked : ∀ i, Enters bar (left i)) (safe : ¬Enters bar tail)
    (e : Enters (shell head left) (shell tail right)) :
    (Enters head tail ∧ ∃ f : Fin r → Fin r, (∀ i j, f i=f j → i=j) ∧
       ∀ i, Enters (left i) (right (f i))) ∨ ∃ j, Enters (shell head left) (right j) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨j,dive⟩
  · left
    have nz (i : Fin r) : f i.succ≠0 := by
      intro eq; have h := hit i.succ; rw [eq] at h; exact safe (compose (marked i) h)
    obtain ⟨k,k0⟩ := onto inj 0
    have head0 : f 0=0 := by cases k using Fin.cases with
                              | zero => exact k0
                              | succ i => exact (nz i k0).elim
    have hcmp := hit 0; rw [head0] at hcmp
    let g (i : Fin r) := (f i.succ).pred (nz i)
    have sec (i : Fin r) : (g i).succ=f i.succ := Fin.succ_pred ..
    refine ⟨hcmp,g,?_,?_⟩
    · intro i j eq
      have := inj i.succ j.succ ((sec i).symm.trans ((congrArg Fin.succ eq).trans (sec j)))
      exact Fin.succ_inj.mp this
    · intro i; have h := hit i.succ; rw [←sec] at h; exact h
  · cases j using Fin.cases with
    | zero => exact (safe (compose (hasSlot ⟨0,pos⟩ (marked _)) dive)).elim
    | succ j => exact Or.inr ⟨j,dive⟩

theorem shellAvoid {d h r : Nat} (arity : r+1<d) (head : Mono) (side : Fin r → Mono)
    (safeHead : ¬Enters (marker d (h+1)) head) (safeSide : ∀ i, ¬Enters (marker d (h+1)) (side i)) :
    ¬Enters (marker d (h+1)) (shell head side) := by
  intro e
  obtain ⟨i,hit⟩ := forcedDive _ _ _ _ arity e
  cases i using Fin.cases with
  | zero => exact safeHead hit
  | succ i => exact safeSide i hit

#print axioms itemsReflect
#print axioms slotReflect
end PairContainers
