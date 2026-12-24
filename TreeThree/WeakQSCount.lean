import TreeThree.WeakQSBase
import TreeThree.WeakRoot

/-! Bound the three-plane game by splitting at the first term.
A root move cuts all planes into lines. A Q move cuts its own plane
into lines and leaves at most six S points. An S start must be S(0,0),
so the next term lies in the root or Q plane. -/
namespace TreeThree.WeakQS
open TreeResearch

variable {t k : Nat} {u x y : Move} {xs : List Move}

theorem Play.tail (p : Play t (x::xs)) : Play (t+1) xs :=
  ⟨p.1.2.2,fun _ m => p.2 _ (.tail _ m)⟩

/-- Split at the first coordinate below the threshold. The line number
plus its rank recovers the sum of the original coordinates. -/
def slot (k : Nat) (x : Move) := if x.i < k then x.i else k+x.j
def rank (k : Nat) (x : Move) := if x.i < k then x.j else x.i-k

theorem sum (k : Nat) (x : Move) : slot k x + rank k x = x.i+x.j := by
  unfold slot rank
  split <;> omega

theorem slotMono (e : slot k x = slot k y) (h : rank k x ≤ rank k y) :
    x.i ≤ y.i ∧ x.j ≤ y.j := by
  unfold slot at e
  unfold rank at h
  split_ifs at e h <;> omega

theorem slotBound (m : u.plane = x.plane ∨ u.plane = .root) (no : ¬ below u x) :
    slot u.i x < u.i+u.j := by
  have g : ¬ (u.i ≤ x.i ∧ u.j ≤ x.j) := fun r => no (.inl ⟨m,r⟩)
  unfold slot
  split <;> omega

def index : Plane → Nat
  | .root => 0
  | .q => 1
  | .s => 2

theorem indexLimit (x : Move) : index x.plane ≤ 2 := by
  cases x.plane <;> decide

theorem byIndex {a b : Plane} (e : index a = index b) : a = b := by
  cases a <;> cases b <;> simp [index] at e ⊢

theorem rootFirst (p : Play t (u::xs)) (le : t ≤ 8) (g : u.plane = .root) :
    t+(u::xs).length ≤ 211106232532988 := by
  have h := p.1.1
  simp [cost,g] at h
  have small (x) (m : x ∈ xs) : slot u.i x < 7 :=
    Nat.lt_of_lt_of_le (slotBound (.inr g) (p.1.2.1 _ m)) (by omega)
  let group x := 7*index x.plane + slot u.i x
  have r := WeakCount.lines (l:=21) p.1.2.2 group (rank u.i) (by
    intro x m
    have a := small x m
    have b := indexLimit x
    have c := sum u.i x
    unfold group cost
    omega) (by
    intro x m y n e a
    have b := small x m
    have c := small y n
    unfold group at e
    exact .inl ⟨.inl (byIndex (by omega)),slotMono (by omega) a⟩)
  rw [List.length_cons]
  norm_num at r
  omega

def cut (k : Nat) (x : Move) : WeakRoot.Move :=
  if x.plane = .root then .point (x.i,x.j) else .line (slot k x) (rank k x)

theorem cutting {L : List Nat} (p : Play t xs) (q : u.plane = .q)
    (rootQ : ∀ x ∈ xs, x.plane ≠ .s)
    (avoid : ∀ x ∈ xs, ¬ below u x) (room : u.i+u.j ≤ L.length)
    (fees : ∀ n < L.length, L[n]?.getD 0 ≤ 4+n) :
    WeakRoot.Play t L (xs.map (cut u.i)) := by
  have type (x) (m : x ∈ xs) (h : x.plane ≠ .root) : x.plane = .q := by
    have a := rootQ x m
    cases e : x.plane <;> simp [e] at h a ⊢
  have low (x) (m : x ∈ xs) (h : x.plane ≠ .root) : slot u.i x < L.length :=
    Nat.lt_of_lt_of_le (slotBound (.inl (q.trans (type x m h).symm)) (avoid x m)) room
  constructor
  · apply WeakCount.mapOn p.1
    · intro x m
      unfold cut
      split
      · rename_i h
        simp only [WeakRoot.cost,Sorted.weight,cost,h]
        omega
      rename_i h
      have := fees _ (low x m h)
      have := sum u.i x
      simp only [WeakRoot.cost,cost,type x m h]
      omega
    intro x m y n cmp
    unfold cut at cmp
    split at cmp <;> split at cmp
    · rename_i a b
      exact .inl ⟨.inr a,cmp⟩
    · exact False.elim cmp
    · exact False.elim cmp
    rename_i a b
    exact .inl ⟨.inl ((type x m a).trans (type y n b).symm),slotMono cmp.1 cmp.2⟩
  intro z m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
  unfold cut
  split
  · rename_i h
    exact p.2 _ k (by simp [h])
  rename_i h
  exact low _ k h

def number (x : Move) := if x.j = 0 then 0 else if x.j = 1 then 1+x.i else 3+x.i

theorem smallS (p : u.plane = .q) (b : u.i+u.j ≤ 3) (v : valid x)
    (s : x.plane = .s) (no : ¬ below u x) : x.i ≤ x.j ∧ x.j ≤ 2 := by
  have le := v (by simp [s])
  refine ⟨le,?_⟩
  by_contra bad
  apply no
  exact .inr ⟨p,s,by omega⟩

theorem distinctS (e : number x = number y) (a : x.i ≤ x.j ∧ x.j ≤ 2)
    (b : y.i ≤ y.j ∧ y.j ≤ 2) : x.i ≤ y.i ∧ x.j ≤ y.j := by
  unfold number at e
  split_ifs at e <;> omega

theorem qFirst (p : Play t (u::xs)) (le : t ≤ 7) (g : u.plane = .q) :
    t+(u::xs).length ≤ 211106232532988 := by
  have h := p.1.1
  simp [cost,g] at h
  have mass : u.i+u.j ≤ 3 := by omega
  have low (x) (m : x ∈ xs) (s : ¬ x.plane ≠ .s) :=
    smallS g mass (p.tail.2 x m) (not_not.mp s) (p.1.2.1 x m)
  obtain ⟨ys,r,l,all⟩ := WeakCount.charge (k:=6) p.1.2.2 (fun x => x.plane ≠ .s)
    number (by
      intro x m n
      have := low x m n
      unfold number
      split_ifs <;> omega) (by
      intro x m a y n b e
      exact .inl ⟨.inl ((not_not.mp a).trans (not_not.mp b).symm),
        distinctS e (low x m a) (low y n b)⟩)
  have py : Play 14 ys :=
    ⟨relax r (by omega),fun _ m => p.tail.2 _ (all _ m).1⟩
  have cap := WeakRoot.fourteen (cutting py g (fun _ m => (all _ m).2)
    (fun _ m => p.1.2.1 _ (all _ m).1) mass (by
      intro n hn
      change n < 3 at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> decide))
  rw [List.length_map] at cap
  rw [List.length_cons]
  omega

theorem noS (p : Play 8 (u::xs)) (all : ∀ x ∈ u::xs, x.plane ≠ .s) :
    8+(u::xs).length ≤ 211106232532988 := by
  have ne := all _ (.head _)
  cases g : u.plane with
  | root => exact rootFirst p le_rfl g
  | q =>
    have h := p.1.1
    simp [cost,g] at h
    have mass : u.i+u.j ≤ 4 := by omega
    have cap := WeakRoot.nine (cutting p.tail g (fun _ m => all _ (.tail _ m))
      p.1.2.1 mass (by
        intro n hn
        change n < 4 at hn
        rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> decide))
    rw [List.length_map] at cap
    rw [List.length_cons]
    omega
  | s => exact (ne g).elim

theorem bound (p : Play t xs) (le : t ≤ 7) : t+xs.length ≤ 211106232532988 := by
  cases xs with
  | nil => simp; omega
  | cons u xs =>
    cases g : u.plane with
    | root => exact rootFirst p (by omega) g
    | q => exact qFirst p le g
    | s =>
      have h := p.1.1
      simp [cost,g] at h
      have all (x) (m : x ∈ xs) (s : x.plane = .s) : False :=
        p.1.2.1 _ m (.inl ⟨.inl (g.trans s.symm),by omega,by omega⟩)
      have next : Play 8 xs := by
        rw [show 8 = t+1 by omega]
        exact p.tail
      cases xs with
      | nil => simp; omega
      | cons x xs =>
        have := noS next all
        rw [List.length_cons]
        omega

#print axioms bound
end TreeThree.WeakQS
