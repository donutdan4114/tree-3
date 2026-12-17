import CombLate
namespace CombReserve
open TreeResearch CombLevels FinalLines
open GlobalExchange (peak peakSpec)
open FinalReserve (Alive smallerAlive)

def Pool (pre : List (Tree 1)) (T : Tree 1) := ThreeOrMore T ∧ Alive pre T

private theorem sumLe {xs ys : List Nat} (h : CombReplay.fits xs ys) : xs.sum≤ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact Nat.add_le_add h.1 (ih h.2)

private theorem sumsEq {xs ys : List Nat} (h : CombReplay.fits xs ys) (e : ys.sum≤xs.sum) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [CombReplay.fits]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have xy := h.1; have tails := sumLe h.2
      simp only [List.sum_cons] at e
      exact List.cons.injEq .. |>.mpr ⟨by omega,ih h.2 (by omega)⟩

theorem coordsInj {x y : Word} (eq : coords x=coords y) : x=y := by
  cases x; cases y; simp_all [coords]

def ge (x y : Word) := decide (forks y<forks x ∨ forks y=forks x ∧ weight y≤weight x)

private theorem ordered {x y : Word} (ord : ge x y=true) (e : E (tree x) (tree y)) : x=y := by
  have f := forkMono e
  have desc := of_decide_eq_true ord
  have same : forks x=forks y := by omega
  have wb : weight y≤weight x := by omega
  apply coordsInj (sumsEq ((coordOrder same).mp e) ?_)
  dsimp [coords,weight] at *; omega

theorem count (pre : List (Tree 1)) (j : Nat) (us : List Word) (uniq : us.Nodup)
    (fit : ∀ s∈us, weight s≤j) (allow : ∀ s∈us, 3≤forks s ∧ Alive pre (tree s)) :
    us.length≤peak j (Pool pre) := by
  let vs := us.mergeSort ge
  have perm : vs.Perm us := List.mergeSort_perm ..
  have sorted := List.sorted_mergeSort (le:=ge)
    (fun a b c x y => by simp [ge] at *; omega) (fun a b => by simp [ge]; omega) us
  have build {ts : List Word} (nd : ts.Nodup) (ord : ts.Pairwise (fun a b => ge a b=true))
      (small : ∀ x∈ts, weight x≤j) : TreeLegal j (ts.map tree) := by
    clear fit
    induction ts generalizing j with
    | nil => trivial
    | cons s ts ih =>
      obtain ⟨d,nd⟩ := List.pairwise_cons.mp nd
      obtain ⟨o,so⟩ := List.pairwise_cons.mp ord
      refine ⟨by rw [cost]; exact small s (by simp),?_,ih (j+1) nd so (fun z hz =>
        Nat.le_trans (small z (List.mem_cons_of_mem _ hz)) (by omega))⟩
      intro T ht e; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact d z hz (ordered (o z hz) e)
  have legal := build (perm.nodup_iff.mpr uniq) sorted (fun z hz => fit z (perm.mem_iff.mp hz))
  have bound := (peakSpec j (Pool pre)).2 _ legal (by
    intro T ht; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have p := allow z (perm.mem_iff.mp hz); exact ⟨⟨z,canonical z,p.1⟩,p.2⟩)
  simpa only [List.length_map,perm.length_eq] using bound

def trunc : Nat → List Nat → List Nat
  | _,[] => []
  | k,a::xs => min a k ::trunc (k-a) xs

theorem truncLen (k : Nat) (xs : List Nat) : (trunc k xs).length=xs.length := by
  induction xs generalizing k <;> simp_all [trunc]

theorem truncSum {k : Nat} (xs : List Nat) (ok : k≤xs.sum) : (trunc k xs).sum=k := by
  induction xs generalizing k with
  | nil => simp at ok; simp [trunc,ok]
  | cons a xs ih =>
    simp only [List.sum_cons] at ok
    simp only [trunc,List.sum_cons,ih (by omega : k-a≤xs.sum)]
    omega

theorem truncFits (k : Nat) (xs : List Nat) : CombReplay.fits (trunc k xs) xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons a xs ih => exact ⟨Nat.min_le_left ..,ih _⟩

def clip (s : Word) (k : Nat) : Word := ⟨min s.initial k,trunc (k-s.initial) s.runs⟩

theorem clipForks (s : Word) (k : Nat) : forks (clip s k)=forks s := truncLen ..

theorem clipSize {s : Word} {k : Nat} (fit : k≤(coords s).sum) :
    weight (clip s k)=1+k+2*forks s := by
  have h := truncSum (coords s) fit
  dsimp [coords,trunc] at h
  change 1+min s.initial k+(trunc (k-s.initial) s.runs).sum+2*forks (clip s k)=_
  rw [clipForks]; omega

theorem clipEmb (s : Word) (k : Nat) : E (tree (clip s k)) (tree s) :=
  (coordOrder (clipForks s k)).mpr (truncFits k (coords s))

/-- Fix the fork count of the oversized later survivor. Large j relative to the
first fork cap supplies enough pruneable unary positions without deleting a fork. -/
theorem sizeFund {pre : List (Tree 1)} {s : Word} {u j : Nat} (width : forks s<u) (out : 3≤forks s)
    (live : Alive pre (tree s)) (huge : j<weight s) : j-2*u≤peak j (Pool pre) := by
  let n := j-2*u
  have fits (i : Nat) (hi : i<n) : i≤(coords s).sum := by
    dsimp [n] at hi; dsimp [coords,weight] at *; omega
  let zs := (List.range n).map (clip s)
  have nod : zs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt eq
    have lim : i<n := by simpa [zs] using hi
    have lim' : k<n := by simpa [zs] using hk
    change ((List.range n).map _)[i]=((List.range n).map _)[k] at eq
    simp only [List.getElem_map,List.getElem_range] at eq
    have h := congrArg weight eq; rw [clipSize (fits i lim),clipSize (fits k lim')] at h; omega
  have q := count pre j zs nod (by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have lim := List.mem_range.mp hi
    rw [clipSize (fits i lim)]; dsimp [n] at lim; omega) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨clipForks s i ▸ out,smallerAlive live (clipEmb s i)⟩)
  simpa [zs,n] using q
end CombReserve
