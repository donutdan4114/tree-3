import TreeThree.ElevenQuadChart

/-! Starting the width-four block at turn eleven with anything
other than two green edges and two green leaves allows at most
23 more consecutive width-four moves. -/
namespace TreeThree.Eleven
open TreeResearch
open NativeBranches (real)
open FundingShapes (Bi)
open MarkedNext (SameTree)
open Shift (Payload)
open Small (E)
open Table (part raw Avoid single)

variable {w U : Bi} {xs : List Small.Bi} {T : Small.Bi} {t : Nat}

private theorem project (s : Payload w) (u : Payload U) (ok : TreeLegal (9+t) xs)
    (all : ∀ S ∈ xs, Quad w S) (no : ∀ S ∈ xs, ¬ E (real (single w U)) S) :
    ∃ ys, Legal Partition.below Partition.mass t ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, ∃ (S : Small.Bi) (c : Table),
        S ∈ xs ∧ y = part c ∧ SameTree (raw w c) S ∧ Avoid U c := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons S xs ih =>
    obtain ⟨c,e⟩ := Table.represent (all S (.head _))
    have a := Table.omitted e (no S (.head _))
    obtain ⟨ys,leg,len,each⟩ := ih (t:=t+1) ok.2.2
      (fun _ m => all _ (.tail _ m)) (fun _ m => no _ (.tail _ m))
    refine ⟨part c::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have size := e.size
      rw [Table.size s] at size
      have := ok.1
      omega
    · intro y m le
      obtain ⟨D,d,k,rfl,f,b⟩ := each y m
      have sub := (NativeBranches.exact ..).mp (Table.compare u a b le w)
      exact ok.2.1 _ k (ProfileTrees.law.trans e.2 (ProfileTrees.law.trans sub f.1))
    intro y h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨S,c,.head _,rfl,e,a⟩
    obtain ⟨D,d,k,g⟩ := each _ m
    exact ⟨D,d,.tail _ k,g⟩

theorem early (s : Payload w) (ok : TreeLegal 11 (T::xs)) (first : Quad w T)
    (miss : ¬SameTree (Target w) T) (all : ∀ S ∈ xs, Quad w S) :
    xs.length ≤ 23 := by
  obtain ⟨c,e⟩ := Table.represent first
  obtain ⟨U,u,sub⟩ := Table.exclusion s c e ok.1 miss
  obtain ⟨ys,h,len,_⟩ := project (t:=3) s u ok.2.2 all (fun S m g =>
    ok.2.1 _ m (ProfileTrees.law.trans sub g))
  rw [←len]
  exact Partition.bound h

theorem short (s : Payload w) (ok : TreeLegal 11 (T::xs)) (first : Quad w T)
    (miss : ¬SameTree (Target w) T) (all : ∀ S ∈ xs, Quad w S) :
    xs.length ≤ 10000 :=
  (early s ok first miss all).trans (by decide)

#print axioms early
#print axioms short
end TreeThree.Eleven
