import OrdinaryQuadrant
import CombReplay
import Exchange

namespace OneFork
open TreeResearch

inductive Shape where
  | path (a : Nat) -- a unary letters and a final leaf
  | fork (x y : Nat) -- x unary letters, a fork, and y unary letters
  deriving DecidableEq

def weight : Shape → Nat
  | .path a => 1+a
  | .fork x y => 3+x+y

def rel : Shape → Shape → Prop
  | .path a, .path b => a≤b
  | .path a, .fork i j => a≤i+j+1
  | .fork _ _, .path _ => False
  | .fork x y, .fork i j => x≤i ∧ y≤j

abbrev Play := Legal rel weight

def word : Shape → List Nat
  | .path a => CombReplay.word a []
  | .fork x y => CombReplay.word x [y]

theorem allOnes {a : Nat} {xs : List Nat} (good : ∀ i ∈ xs, 1≤i) :
    CombFrontier.greedy (CombReplay.ones a []) xs = true ↔ a≤xs.length := by
  induction xs generalizing a with
  | nil => cases a <;> simp [CombFrontier.greedy,CombReplay.ones,List.replicate_succ]
  | cons x xs ih =>
    cases a with
    | zero => simp [CombReplay.ones,CombFrontier.greedy]
    | succ a =>
      have one := good x (List.mem_cons_self ..)
      rw [CombReplay.onesStep]
      simp only [CombFrontier.greedy,one,if_true,List.length_cons,Nat.succ_le_succ_iff]
      exact ih (fun i hi => good i (List.mem_cons_of_mem _ hi))

theorem nativeEq (a b : Shape) :
    CombFrontier.native (word a) (word b)=true ↔ rel a b := by
  rw [←CombFrontier.greedy_exact]
  cases a with
  | path a =>
    cases b with
    | path b =>
      change CombFrontier.greedy (CombReplay.ones a []) (CombReplay.ones b [])=true ↔ a≤b
      rw [allOnes]
      · simp [CombReplay.ones]
      · intro i hi
        simp [CombReplay.ones,List.mem_replicate] at hi
        omega
    | fork i j =>
      rw [show word (.path a)=CombReplay.ones a [] by rfl,allOnes]
      · simp [word,CombReplay.word,CombReplay.suffix,CombReplay.ones,rel];omega
      · intro v hv
        simp [word,CombReplay.word,CombReplay.suffix,CombReplay.ones,List.mem_replicate] at hv
        omega
  | fork x y =>
    cases b with
    | path b =>
      change _ ↔ False
      rw [iff_false]
      intro h
      have count := CombReplay.countBound h
      simp [word,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix] at count
    | fork i j =>
      constructor
      · intro h
        obtain ⟨a,b,_⟩ := CombReplay.runsReflect (xs:=[y]) (ys:=[j]) rfl h
        exact ⟨a,b⟩
      · intro h
        exact CombReplay.runsGraft h.1 ⟨h.2,trivial⟩

def forkList : List Shape → List OrdinaryQuadrant.Cell
  | [] => []
  | .path _ :: xs => forkList xs
  | .fork x y :: xs => (x,y)::forkList xs

def paths : List Shape → List Nat
  | [] => []
  | .path a :: xs => a::paths xs
  | .fork _ _ :: xs => paths xs

theorem counts (xs : List Shape) : (forkList xs).length+(paths xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [forkList,paths] <;> omega

theorem forkMem {xs : List Shape} {z : OrdinaryQuadrant.Cell} (h : z∈forkList xs) :
    Shape.fork z.1 z.2 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    cases v with
    | path _ => exact List.mem_cons_of_mem _ (ih h)
    | fork a b =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem pathMem {xs : List Shape} {a : Nat} (h : a∈paths xs) :
    Shape.path a ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | fork _ _ => exact List.mem_cons_of_mem _ (ih h)
    | path a =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem cheapForks {xs : List Shape} {j w : Nat} (good : Play j xs)
    (cheap : ∀ z ∈ forkList xs, OrdinaryQuadrant.weight z≤w) :
    OrdinaryQuadrant.Play w (forkList xs) := by
  induction xs generalizing j w with
  | nil => trivial
  | cons v xs ih =>
    cases v with
    | path _ => exact ih good.2.2 cheap
    | fork a b =>
      refine ⟨cheap _ (List.mem_cons_self ..),?_,?_⟩
      · intro z hz
        exact good.2.1 _ (forkMem hz)
      · exact ih good.2.2 (fun z hz => Nat.le_trans (cheap z (List.mem_cons_of_mem _ hz)) (by omega))

/-- Extracting all actual forks at the original, two-unit-shifted clock is
    legal, even from an arbitrary interleaving of paths and forks. -/
theorem extract {xs : List Shape} {w : Nat} (good : Play (w+2) xs) :
    OrdinaryQuadrant.Play w (forkList xs) := by
  induction xs generalizing w with
  | nil => trivial
  | cons v xs ih =>
    cases v with
    | path a =>
      apply cheapForks good.2.2
      intro z hz
      have no := good.2.1 _ (forkMem hz)
      have fit := good.1
      simp [rel] at no
      simp [weight] at fit
      simp [OrdinaryQuadrant.weight]
      omega
    | fork a b =>
      have fit := good.1
      refine ⟨by simp [weight] at fit; dsimp [OrdinaryQuadrant.weight]; omega,?_,?_⟩
      · intro z hz
        exact good.2.1 _ (forkMem hz)
      · exact ih (w:=w+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using good.2.2)

theorem boundedDescending {m : Nat} {xs : List Nat}
    (pair : xs.Pairwise (fun a b => b<a)) (bound : ∀ a∈xs, a<m) : xs.length≤m := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have small := bound a (List.mem_cons_self ..)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
    have b := ih tail head
    simp only [List.length_cons]
    omega

theorem decreasing {xs : List Shape} {j : Nat} (h : Play j xs) :
    (paths xs).Pairwise (fun a b => b<a) := by
  induction xs generalizing j with
  | nil => exact List.Pairwise.nil
  | cons v xs ih =>
    cases v with
    | fork _ _ => exact ih h.2.2
    | path a =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih h.2.2⟩
      intro b hb
      have no := h.2.1 _ (pathMem hb)
      exact Nat.lt_of_not_ge no

theorem pathCount {xs : List Shape} {j : Nat} (h : Play j xs) :
    (paths xs).length ≤ j+(forkList xs).length := by
  induction xs generalizing j with
  | nil => simp [paths,forkList]
  | cons v xs ih =>
    cases v with
    | fork a b =>
      have t := ih h.2.2
      simpa [paths,forkList,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t
    | path a =>
      have fit := h.1
      have cut := h.2.1
      have tail := boundedDescending (m:=a) (decreasing h.2.2)
        (fun b hb => Nat.lt_of_not_ge (cut _ (pathMem hb)))
      simp only [paths,List.length_cons]
      dsimp [weight] at fit
      omega

theorem upper {xs : List Shape} {s : Nat} (good : Play (s+2) xs) :
    s+2+xs.length ≤ 2^(s+2) := by
  have forks := OrdinaryQuadrant.allUpper (extract good)
  have ray := pathCount good
  have total := counts xs
  rw [Nat.pow_succ]
  omega

def makeFork (z : OrdinaryQuadrant.Cell) := Shape.fork z.1 z.2

theorem lift {xs : List OrdinaryQuadrant.Cell} {j : Nat} (h : OrdinaryQuadrant.Play j xs) :
    Play (j+2) (xs.map makeFork) := by
  induction xs generalizing j with
  | nil => trivial
  | cons x xs ih =>
    have f := h.1
    refine ⟨by dsimp [weight,makeFork]; dsimp [OrdinaryQuadrant.weight] at f; omega,?_,?_⟩
    · intro z hz e
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact h.2.1 _ ha e
    · exact ih h.2.2

def ray : Nat → List Shape
  | 0 => []
  | n+1 => .path n :: ray n

theorem rayMember {x : Shape} {n : Nat} (h : x∈ray n) : ∃ a<n, x=.path a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,Nat.lt_succ_self _,rfl⟩
    · obtain ⟨a,lt,rfl⟩ := ih h
      exact ⟨a,by omega,rfl⟩

theorem rayLength (n : Nat) : (ray n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ray,ih]

theorem rayLegal {n j : Nat} (h : n≤j) : Play j (ray n) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    refine ⟨by dsimp [weight]; omega,?_,ih (by omega)⟩
    intro x hx
    obtain ⟨a,lt,rfl⟩ := rayMember hx
    exact Nat.not_le_of_lt lt

/-- Precise optimum in the native at-most-one-fork comb game. The result is
    a NEXT turn; the last turn is one less. -/
theorem exactClock (s : Nat) :
    (∃ xs, Play (s+2) xs ∧ s+2+xs.length=2^(s+2)) ∧
    (∀ xs, Play (s+2) xs → s+2+xs.length≤2^(s+2)) := by
  obtain ⟨⟨xs,h,eq⟩,_⟩ := OrdinaryQuadrant.exactClock s
  let fs := xs.map makeFork
  let w := s+2+fs.length
  have len : fs.length=xs.length := by simp [fs]
  have play := DecimalExchange.join (lift h) (rayLegal (n:=w) (Nat.le_refl _))
  have all : Play (s+2) (fs++ray w) := by
    apply play
    intro a ha b hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := rayMember hb
    exact id
  refine ⟨⟨_,all,?_⟩,fun _ => upper⟩
  rw [List.length_append,rayLength,Nat.pow_succ]
  dsimp [w]
  omega

#print axioms nativeEq
#print axioms exactClock
end OneFork
