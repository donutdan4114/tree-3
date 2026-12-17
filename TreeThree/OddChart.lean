import TreeThree.OddBudget
import TreeThree.Merge
import TreeThree.Survivor

/-! Encode the survivors of an opening one layer below the top at an
odd turn. The two projections on the lower layer have distinct labels.
A third label is used for all surviving upper moves. -/
namespace TreeThree.OddChart
open TreeResearch Classes CombLevels StandardTree
open CombChart (view viewRep)
open FinalLines (E comp)
open CombReplay (fits)
open Survivor (Enter)
open OddBudget (rel bill)

theorem size (s : Word) : weight s = (coords s).sum + (2*forks s+1) := by
  simp only [coords,weight,List.sum_cons]
  omega

theorem spine (s : Word) : (numeric s).length = forks s + (coords s).sum := by
  have aux (xs : List Nat) : (CombReplay.suffix xs).length = xs.length + xs.sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [CombReplay.suffix,CombReplay.ones,ih]; omega
  simp [numeric,CombReplay.word,CombReplay.ones,aux,forks,coords]
  omega

private theorem len (s : Word) : (coords s).length = forks s+1 := rfl

private def typeOfWord (a s : Word) :=
  (forks s = forks a ∧ ¬fits (coords a) (coords s)) ∨
  (forks s = forks a+1 ∧ ¬Enter (coords a) (coords s))

private def encode (a : Word) (f : List Nat → List Nat) (s : Word) : Cell :=
  if forks s = forks a then defect (coords a) (coords s) else ⟨2,f (coords s)⟩

private theorem survivors {a s : Word} (two : (coords a).sum = 2)
    (lower : forks a ≤ forks s) (avoid : ¬E (tree a) (tree s)) : typeOfWord a s := by
  have no : ¬ (numeric a).length ≤ forks s :=
    fun h => avoid (Fixed.spineEmbeds (canonical a) (canonical s) h)
  rw [spine,two] at no
  by_cases h : forks s = forks a
  · exact Or.inl ⟨h,fun cmp => avoid ((coordOrder h.symm).mpr cmp)⟩
  · exact Or.inr ⟨by omega,fun cmp => avoid (Merge.enter cmp)⟩

private theorem coding {a : Word} (two : (coords a).sum = 2) :
    ∃ c : Word → Cell,
      (∀ s, typeOfWord a s → room (forks a) 3 0 (c s) ∧ bill (forks a) (c s) ≤ weight s) ∧
      (∀ s t, typeOfWord a s → typeOfWord a t → rel (c s) (c t) → E (tree s) (tree t)) := by
  obtain ⟨f,shape,within,cross⟩ := Survivor.project two
  refine ⟨encode a f, ?_, ?_⟩
  · intro s hs
    rw [size]
    rcases hs with ⟨eq,bad⟩|⟨eq,bad⟩
    · obtain ⟨id,d,b⟩ := defect_ok (show (coords a).length = (coords s).length by
        rw [len,len,eq]) bad
      rw [two] at id
      rw [len] at d
      simp only [encode,if_pos eq,bill,if_neg (Nat.ne_of_lt id),Classes.cost]
      exact ⟨Or.inl ⟨by omega,by omega⟩, by omega⟩
    · obtain ⟨d,b⟩ := shape (coords s) (by rw [len,len,eq]) bad
      rw [len] at d
      simp only [encode,if_neg (show forks s ≠ forks a by omega),bill,if_true,Classes.cost]
      exact ⟨Or.inl ⟨Nat.succ.inj d,(by decide : 2 < 3)⟩, by omega⟩
  · intro s t hs ht cmp
    rcases hs with ⟨es,bs⟩|⟨es,bs⟩ <;> rcases ht with ⟨et,bt⟩|⟨et,bt⟩
    · have ls : (coords a).length = (coords s).length := by rw [len,len,es]
      have lt : (coords a).length = (coords t).length := by rw [len,len,et]
      have id := (defect_ok lt bt).1
      rw [two] at id
      simp only [encode,if_pos es,if_pos et,rel] at cmp
      exact (coordOrder (es.trans et.symm)).mpr
        (defect_reflect ls lt bs bt ⟨by omega,cmp.2⟩)
    · simp only [encode,if_pos es,if_neg (show forks t ≠ forks a by omega),rel] at cmp
      exact Merge.enter (cross _ _ (by rw [len,len,es]) (by rw [len,len,et]) bs bt cmp.2)
    · have id := (defect_ok (show (coords a).length = (coords t).length by
        rw [len,len,et]) bt).1
      rw [two] at id
      simp only [encode,if_neg (show forks s ≠ forks a by omega),if_pos et,rel] at cmp
      omega
    · simp only [encode,if_neg (show forks s ≠ forks a by omega),
        if_neg (show forks t ≠ forks a by omega),rel] at cmp
      exact (coordOrder (es.trans et.symm)).mpr
        (within _ _ (by rw [len,len,es]) (by rw [len,len,et]) bs bt cmp.2)

theorem opening {m : Nat} {T : Tree 1} {xs : List (Tree 1)}
    (hm : 64 ≤ m) (ok : TreeLegal (2*m+3) (T::xs)) (first : Fixed.layer m T)
    (all : Permit (Fixed.atLeast m) xs) :
    2*m+3+(T::xs).length < Layers.step m (2*m+4) := by
  obtain ⟨w,rep,eq⟩ := first
  have fee := ok.1
  rw [rep.1,size,eq] at fee
  obtain ⟨a,fa,two,emb⟩ := Merge.extend (x:=w) (by omega)
  have am : forks a=m := fa.trans eq
  obtain ⟨c,cheap,reflects⟩ := coding two
  have valid (X) (hX : X ∈ xs) :
      Represents X (view X) ∧ typeOfWord a (view X) := by
    obtain ⟨v,rv,ge⟩ := all X hX
    have r := viewRep (T:=X) ⟨v,rv⟩
    refine ⟨r,survivors two ?_ (fun e => ok.2.1 X hX
      (comp rep.2.1 (comp emb (comp e r.2.2))))⟩
    rw [am]
    exact ge.trans (forkMono (comp rv.2.2 r.2.1))
  let code (X : Tree 1) := c (view X)
  have play : Legal rel (bill (forks a)) (2*m+4) (xs.map code) := by
    refine transfer code ok.2.2 ?_ ?_
    · intro X hX Y hY cmp
      exact comp (valid X hX).1.2.1
        (comp (reflects _ _ (valid X hX).2 (valid Y hY).2 cmp) (valid Y hY).1.2.2)
    · intro X hX
      exact (cheap _ (valid X hX).2).2.trans_eq (valid X hX).1.1.symm
  have space : fitsRoom (forks a) 3 0 (xs.map code) := by
    intro y hy
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hy
    exact (cheap _ (valid X hX).2).1
  rw [am] at play space
  have small := OddBudget.bound hm play space
  rw [List.length_map] at small
  rw [List.length_cons]
  omega

end TreeThree.OddChart
