import TreeThree.TwoCoordWord

/-! Converse, uniqueness and exact count for the optimal quadrant histories. -/
namespace TreeThree.TwoCoord
open OrdinaryQuadrant

private theorem armWeight (b : Bool) (u : Cell) (i : Nat) :
    weight (arm b u i) = 1+u.1+u.2+i := by
  cases b <;> simp [weight,arm] <;> omega

private theorem runPlay {b : Bool} {u : Cell} {m w : Nat} (fit : u.1+u.2+m ≤ w) :
    Play w (line (arm b u) m) := by
  induction m generalizing w with
  | zero => trivial
  | succ m ih =>
    refine ⟨by rw [armWeight]; omega, ?_, ih (by omega)⟩
    intro y hy e
    obtain ⟨i,h,rfl⟩ := lineMem.mp hy
    exact Nat.not_le_of_lt h ((armOrder ..).mp e)

theorem walkOpt (bs : List Bool) (t : Nat) :
    Play (bs.length+t) (walk t bs) ∧
    (∀ y ∈ walk t bs, ¬below (counts bs) y) ∧
    bs.length+t+(walk t bs).length+2 = 2^bs.length*(t+2) := by
  induction bs generalizing t with
  | nil => simp [counts,walk,Play,TreeResearch.Legal]
  | cons b bs ih =>
    obtain ⟨ok,small,eq⟩ := ih (2*t+2)
    have sum := countSum bs
    rw [walk,counts,List.length_cons]
    refine ⟨appendPlay (runPlay (by omega)) ?_ ?_,?_,?_⟩
    · rw [lineLength,show bs.length+1+t+(t+1)=bs.length+(2*t+2) by omega]
      exact ok
    · intro x hx y hy e
      obtain ⟨i,_,rfl⟩ := lineMem.mp hx
      apply small y hy
      cases b <;> simp [arm,below] at e ⊢ <;> omega
    · intro y hy e
      rcases List.mem_append.mp hy with m|m
      · obtain ⟨i,_,rfl⟩ := lineMem.mp m
        cases b <;> simp [arm,inc,below] at e <;> omega
      apply small y m
      cases b <;> simp [inc,below] at e ⊢ <;> omega
    rw [List.length_append,lineLength,Nat.pow_succ,Nat.mul_assoc,
      show 2*(t+2)=2*t+2+2 by omega]
    omega

def Optimal (d : Nat) (xs : List Cell) :=
  Play (d+1) xs ∧ d+1+xs.length+2=2^(d+2)

theorem achieve (bs : List Bool) : Optimal bs.length (history bs) := by
  obtain ⟨ok,small,eq⟩ := walkOpt bs 2
  have sum := countSum bs
  refine ⟨⟨by unfold weight; omega,small,ok⟩,?_⟩
  rw [history,List.length_cons,Nat.pow_succ,Nat.pow_succ]
  omega

private theorem decodeUnique {a b : List Bool} {t : Nat}
    (sum : counts a = counts b) (h : walk t a = walk t b) : a=b := by
  induction a generalizing b t with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b => simp [walk,line] at h
  | cons c a ih =>
    cases b with
    | nil => simp [walk,line] at h
    | cons e b =>
      rw [walk,walk] at h
      have first : arm c (counts a) t = arm e (counts b) t := by
        rw [line,line] at h
        exact (List.cons.inj h).1
      have same : c=e ∧ counts a=counts b := by
        rw [counts,counts] at sum
        cases c <;> cases e <;> simp [arm,inc] at first sum ⊢
        all_goals first | exact Prod.ext (by omega) (by omega) | omega
      obtain ⟨rfl,s⟩ := same
      have tail := List.append_inj_right h (by rw [lineLength,lineLength])
      exact congrArg (List.cons c) (ih s tail)

theorem unique {a b : List Bool} (h : history a = history b) : a=b :=
  decodeUnique (List.cons.inj h).1 (List.cons.inj h).2

def words : Nat → List (List Bool)
  | 0 => [[]]
  | d+1 => (words d).map (List.cons false) ++ (words d).map (List.cons true)

theorem wordsMem {d : Nat} {bs : List Bool} : bs ∈ words d ↔ bs.length=d := by
  induction d generalizing bs with
  | zero => simp [words]
  | succ d ih =>
    cases bs with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words,ih]

theorem wordsLength (d : Nat) : (words d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [words,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

theorem mapDistinct {α β : Type} {xs : List α} {f : α → β} (h : xs.Nodup)
    (inj : ∀ {x y}, f x = f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ok⟩
    intro hit
    obtain ⟨y,m,e⟩ := List.mem_map.mp hit
    exact no (inj e ▸ m)

theorem wordsDistinct (d : Nat) : (words d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words]
    apply List.pairwise_append.mpr
    refine ⟨mapDistinct ih (fun e => (List.cons.inj e).2),
      mapDistinct ih (fun e => (List.cons.inj e).2),?_⟩
    intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    cases e

def histories (d : Nat) := (words d).map history

/-- An explicit duplicate-free list of exactly the optimal histories.
Its length counts shapes, without names for the vertices of a tree. -/
theorem count (d : Nat) :
    (histories d).Nodup ∧ (histories d).length = 2^d ∧
      ∀ xs, xs ∈ histories d ↔ Optimal d xs := by
  refine ⟨mapDistinct (wordsDistinct d) unique,by rw [histories,List.length_map,wordsLength],?_⟩
  intro xs
  constructor
  · intro m
    obtain ⟨bs,mem,rfl⟩ := List.mem_map.mp m
    rw [←wordsMem.mp mem]
    exact achieve bs
  rintro ⟨ok,eq⟩
  obtain ⟨bs,h,rfl⟩ := classify ok eq
  exact List.mem_map.mpr ⟨bs,wordsMem.mpr h,rfl⟩

#print axioms count
#print axioms unique
end TreeThree.TwoCoord
