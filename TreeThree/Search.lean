import TreeThree.Alphabet
import GlobalExchange

/-! At each state retain only choices with no strictly larger available
supertree within the current budget. Every continuation after the discarded
choice survives after such a replacement. -/
namespace Search
open TreeResearch StandardTree GlobalExchange Alphabet

variable {q : Nat}

def options (t : Nat) (p : Tree q → Bool) := (symbols q t).filter p

def extendible (xs : List (Tree q)) (x : Tree q) : Bool :=
  xs.any (fun y => decide (x.n < y.n) && fits x y)

def frontier (t : Nat) (p : Tree q → Bool) :=
  let xs := options t p
  xs.filter (fun x => !(extendible xs x))

def remove (p : Tree q → Bool) (x y : Tree q) := p y && !(fits x y)

theorem available {t : Nat} {p : Tree q → Bool} {x : Tree q} :
    x ∈ options t p ↔ x.n ≤ t ∧ p x = true := by
  simp only [options,List.mem_filter,mem_symbols]

theorem valid {t : Nat} {p : Tree q → Bool} {x : Tree q} (m : x ∈ frontier t p) :
    x.n ≤ t ∧ p x = true := available.mp (List.mem_filter.mp m).1

theorem covers {t : Nat} {p : Tree q → Bool} {x : Tree q} (m : x ∈ options t p) :
    ∃ y ∈ frontier t p, Nonempty (Embedding x y) := by
  by_cases e : extendible (options t p) x = true
  · obtain ⟨z,hz,h⟩ := List.any_eq_true.mp e
    obtain ⟨lt,fit⟩ := Bool.and_eq_true _ _ |>.mp h
    have bigger : x.n < z.n := of_decide_eq_true lt
    have cap := (available.mp hz).1
    obtain ⟨y,hy,⟨f⟩⟩ := covers hz
    obtain ⟨g⟩ := fits_iff.mp fit
    exact ⟨y, hy, ⟨f.comp g⟩⟩
  · exact ⟨x,List.mem_filter.mpr ⟨m,by simp [e]⟩,
      ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩⟩
termination_by t - x.n
decreasing_by omega

theorem keep {p : Tree q → Bool} {x y : Tree q} :
    remove p x y = true ↔ p y = true ∧ ¬Nonempty (Embedding x y) := by
  simp [remove,← fits_iff]

noncomputable def rank (t : Nat) (p : Tree q → Bool) := peak t (fun x => p x = true)

theorem decrease {t : Nat} {p : Tree q → Bool} {x : Tree q} (m : x ∈ frontier t p) :
    rank (t+1) (remove p x) < rank t p := by
  obtain ⟨a,b⟩ := valid m
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec (t+1) (fun y => remove p x y = true)).1
  have h : TreeLegal t (x::xs) := ⟨a,fun y hy => (keep.mp (px y hy)).2,hx⟩
  have cap := (peakSpec t (fun y => p y = true)).2 _ h (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact b
    · exact (keep.mp (px y e)).1)
  rw [List.length_cons,lx] at cap
  exact cap

theorem best {t : Nat} {p : Tree q → Bool} (h : rank t p ≠ 0) :
    ∃ x ∈ frontier t p, rank t p ≤ rank (t+1) (remove p x) + 1 := by
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec t (fun y => p y = true)).1
  cases xs with
  | nil => exact (h lx.symm).elim
  | cons x tail =>
    obtain ⟨y,hy,⟨f⟩⟩ := covers (available.mpr ⟨hx.1,px x (by simp)⟩)
    have good : Permit (fun z => remove p y z = true) tail := by
      intro z hz
      refine keep.mpr ⟨px z (List.mem_cons_of_mem _ hz),?_⟩
      rintro ⟨g⟩
      exact hx.2.1 z hz ⟨g.comp f⟩
    have ub := (peakSpec (t+1) (fun z => remove p y z = true)).2 _ hx.2.2 good
    refine ⟨y,hy,?_⟩
    unfold rank
    rw [← lx,List.length_cons]
    exact Nat.succ_le_succ ub

def solve (t : Nat) (p : Tree q → Bool) : Nat :=
  ((frontier t p).attach.map (fun x => solve (t+1) (remove p x.val) + 1)).max?.getD 0
termination_by rank t p
decreasing_by exact decrease x.property

theorem correct (t : Nat) (p : Tree q → Bool) : solve t p = rank t p := by
  rw [solve]
  by_cases z : rank t p = 0
  · have empty : frontier t p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      have := decrease m
      omega
    have ee : (frontier t p).attach = [] := by simp [List.eq_nil_iff_forall_not_mem,empty]
    rw [ee, z]; rfl
  · suffices e : ((frontier t p).attach.map (fun x =>
        solve (t+1) (remove p x.val) + 1)).max? = some (rank t p) by rw [e]; rfl
    apply List.max?_eq_some_iff'.mpr
    constructor
    · obtain ⟨x,hx,good⟩ := best z
      refine List.mem_map.mpr ⟨⟨x,hx⟩,List.mem_attach ..,?_⟩
      have h := decrease hx
      change solve (t+1) (remove p x) + 1 = _
      rw [correct (t+1) (remove p x)]
      omega
    · intro b hb
      obtain ⟨⟨x,hx⟩,_,rfl⟩ := List.mem_map.mp hb
      change solve (t+1) (remove p x) + 1 ≤ _
      rw [correct (t+1) (remove p x)]
      exact decrease hx
termination_by rank t p
decreasing_by all_goals exact decrease hx

#print axioms correct
end Search
