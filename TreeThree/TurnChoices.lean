import Batteries.Data.List.Basic
import TreeThree.Alphabet
import StandardMaximum

/-!
One factor for each turn, with a zero-score choice ending the play.
All later choices must then be zero. Pairwise compatibility of the
nonzero choices expresses precisely the bad-sequence condition.
-/
namespace TreeThree.TurnChoices
open TreeResearch

abbrev Move := Option (Tree 3)

def score : Move → Nat
  | none => 0
  | some _ => 1

def legal : Move → Move → Bool
  | _, none => true
  | none, some _ => false
  | some s, some t => !Alphabet.fits s t

def Good (fs : List (List Move)) (xs : List Move) :=
  List.Forall₂ (fun f x => x ∈ f) fs xs ∧ xs.Pairwise (fun a b => legal a b = true)

def choices (k : Nat) : List Move := none :: (Alphabet.symbols 3 k).map some

private def window (k : Nat) : Nat → List (List Move)
  | 0 => []
  | n+1 => choices k :: window (k+1) n

def turns (n : Nat) : List (List Move) := window 1 n

theorem small (x : Move) : score x ≤ 1 := by cases x <;> simp [score]

private theorem width (k n : Nat) : (window k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [window,List.length_cons,ih]

theorem slots (n : Nat) : (turns n).length = n := width 1 n

theorem realChoice {s : Tree 3} {k : Nat} : some s ∈ choices k ↔ s.n ≤ k := by
  simp [choices, Alphabet.mem_symbols]

theorem realPair {s t : Tree 3} :
    legal (some s) (some t) = true ↔ ¬Nonempty (Embedding s t) := by
  rw [←Alphabet.fits_iff]
  simp [legal]

private theorem zeros (k n : Nat) : Good (window k n) (List.replicate n none) := by
  induction n generalizing k with
  | zero => exact ⟨.nil,.nil⟩
  | succ n ih =>
    rw [window,List.replicate_succ]
    refine ⟨.cons (.head _) (ih (k+1)).1, List.pairwise_cons.mpr ⟨?_,(ih (k+1)).2⟩⟩
    intro y hy
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    rfl

private theorem pad {k : Nat} {xs : List (Tree 3)} (ok : TreeLegal k xs) (r : Nat) :
    Good (window k (xs.length+r)) (xs.map some ++ List.replicate r none) := by
  induction xs generalizing k with
  | nil => simpa using zeros k r
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih ok.2.2
    rw [List.length_cons,Nat.succ_add,window,List.map_cons,List.cons_append]
    refine ⟨.cons (realChoice.mpr ok.1) a,List.pairwise_cons.mpr ⟨?_,b⟩⟩
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact realPair.mpr (ok.2.1 z hz)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      rfl

private theorem points (xs : List (Tree 3)) (r : Nat) :
    ((xs.map some ++ List.replicate r none).map score).sum = xs.length := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,List.map_cons,List.sum_cons,ih,score,List.length_cons,
      Nat.add_comm]

theorem lower (n : Nat) (h : StandardTree.TREE 3 ≤ n) :
    ∃ xs, Good (turns n) xs ∧ (xs.map score).sum = StandardTree.TREE 3 := by
  obtain ⟨xs,ok,len⟩ := (StandardTree.specification 3).1
  have play := pad ok (n-xs.length)
  rw [show xs.length + (n-xs.length) = n by omega] at play
  exact ⟨_,play,(points _ _).trans len⟩

private theorem afterStop {xs : List Move} (h : ∀ y ∈ xs, legal none y = true) :
    (xs.map score).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    rw [List.map_cons,List.sum_cons,ih (fun y hy => h y (.tail _ hy))]
    cases x with
    | none => rfl
    | some _ => contradiction

private theorem recover {k n : Nat} {xs : List Move} (h : Good (window k n) xs) :
    ∃ ys, TreeLegal k ys ∧ ys.length = (xs.map score).sum ∧
      ∀ y ∈ ys, some y ∈ xs := by
  induction n generalizing k xs with
  | zero =>
    have ok := h.1
    rw [window] at ok
    cases ok
    exact ⟨[],trivial,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨ok,pairs⟩ := h
    rw [window] at ok
    cases ok with
    | cons hx rest =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
      rename_i x _
      cases x with
      | none =>
        exact ⟨[],trivial,by rw [List.map_cons,List.sum_cons,afterStop head]; rfl,by simp⟩
      | some t =>
        obtain ⟨ys,good,len,cover⟩ := ih ⟨rest,tail⟩
        refine ⟨t::ys,⟨realChoice.mp hx,?_,good⟩,?_,?_⟩
        · intro y hy
          exact realPair.mp (head (some y) (cover y hy))
        · rw [List.length_cons,len,List.map_cons,List.sum_cons,score,Nat.add_comm]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact .head _
          · exact .tail _ (cover _ hy)

theorem upper {n xs} (h : Good (turns n) xs) :
    (xs.map score).sum ≤ StandardTree.TREE 3 := by
  obtain ⟨ys,good,len,_⟩ := recover h
  rw [←len]
  exact (StandardTree.specification 3).2 ys good

#print axioms lower
#print axioms upper
end TreeThree.TurnChoices
