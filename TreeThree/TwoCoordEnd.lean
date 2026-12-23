import TreeThree.TwoCoordSuffix

/-! The last k letters of the word give a complete, duplicate-free
classification of the last 2^z - 2^(z-k-1) - k trees. -/
namespace TreeThree.TwoCoord
open TreeResearch OrdinaryQuadrant
open Phase (z)
open FriedmanOrderBridge (TREE)

variable {r k : Nat}

theorem walkUnique {a b : List Bool} {t : Nat} (pos : 0<t)
    (h : walk t a = walk t b) : a=b := by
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
      obtain ⟨first,tail⟩ := List.append_inj h (by rw [lineLength,lineLength])
      have same : c=e := by
        cases t with
        | zero => omega
        | succ t =>
          cases c <;> cases e <;> simp [line,arm] at first ⊢ <;> omega
      subst e
      exact congrArg (List.cons c) (ih (by omega) tail)

theorem walkAppend (a b : List Bool) (t : Nat) :
    ∃ p, walk t (a++b) = p ++ walk (2^a.length*(t+2)-2) b := by
  induction a generalizing t with
  | nil => exact ⟨[],by simp⟩
  | cons c a ih =>
    obtain ⟨p,e⟩ := ih (2*t+2)
    refine ⟨line (arm c (counts (a++b))) (t+1) ++ p,?_⟩
    rw [List.cons_append,walk,e,List.append_assoc,List.length_cons,Nat.pow_succ,
        Nat.mul_assoc,show 2*(t+2)=2*t+2+2 by omega]

noncomputable def span (r k : Nat) := 2^(z r-k-1)-2
noncomputable def width (r k : Nat) := 2^(z r-1)-2^(z r-k-1)-k
noncomputable def endings (r k : Nat) := (words k).map (walk (span r k))

theorem spanPos (fit : k ≤ z r-3) : 0 < span r k := by
  have big := large r
  have := linearPow (z r-k-1)
  unfold span
  omega

theorem widthEq (fit : k ≤ z r-3) {bs : List Bool} (len : bs.length=k) :
    (walk (span r k) bs).length = width r k := by
  have big := large r
  have e := (walkOpt bs (span r k)).2.2
  have pos := spanPos fit
  have eq : span r k+2=2^(z r-k-1) := by unfold span at *; omega
  rw [len,eq,←Nat.pow_add,show k+(z r-k-1)=z r-1 by omega] at e
  unfold width
  omega

theorem breakWord {a b : List Bool} (len : a.length + k = z r-3) :
    ∃ p, history (a++b) = p ++ walk (span r k) b := by
  obtain ⟨p,e⟩ := walkAppend a b 2
  have big := large r
  have eq : 2^a.length*(2+2)-2 = span r k := by
    unfold span
    rw [show z r-k-1=a.length+2 by omega,Nat.pow_add]
  rw [eq] at e
  exact ⟨counts (a++b)::p,by rw [history,e,List.cons_append]⟩

theorem endOfHistory (fit : k ≤ z r-3) {cells : List Cell}
    (m : cells ∈ histories (z r-3)) :
    ∃ p tail, cells = p ++ tail ∧ tail ∈ endings r k ∧ tail.length=width r k := by
  obtain ⟨bs,h,rfl⟩ := List.mem_map.mp m
  have n := wordsMem.mp h
  let a := bs.take (z r-3-k)
  let b := bs.drop (z r-3-k)
  have ha : a.length+k=z r-3 := by unfold a; rw [List.length_take]; omega
  have hb : b.length=k := by unfold b; rw [List.length_drop]; omega
  have split : a++b=bs := List.take_append_drop ..
  obtain ⟨p,e⟩ := breakWord (r:=r) (k:=k) (a:=a) (b:=b) ha
  rw [split] at e
  exact ⟨p,_,e,List.mem_map.mpr ⟨b,wordsMem.mpr hb,rfl⟩,widthEq fit hb⟩

/-- The last width(r,k) coordinates, followed by the fixed path block,
as a shape description of an actual terminal segment. -/
def Last (k : Nat) (colour : Fin (r+3)) (xs : List (TreeResearch.Tree (r+3)))
    (tail : List Cell) : Prop :=
  tail.length = width r k ∧ ∃ p, Ending (r:=r) colour xs (p ++ tail)

theorem everyTail (fit : k ≤ z r-3) {xs : List (TreeResearch.Tree (r+3))}
    (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    ∃ colour tail, Last (r:=r) k colour xs tail ∧ tail ∈ endings r k := by
  obtain ⟨colour,cells,e,m⟩ := every legal opt
  obtain ⟨p,tail,rfl,hit,len⟩ := endOfHistory fit m
  exact ⟨colour,tail,⟨len,p,e⟩,hit⟩

/-- Exact number of distinct final segments for every number of
remaining coordinate drops, including zero and one. -/
theorem endCount (fit : k ≤ z r-3) (colour : Fin (r+3)) :
    (endings r k).Nodup ∧ (endings r k).length=2^k ∧
    ∀ tail, tail ∈ endings r k ↔
      ∃ xs, TreeLegal 1 xs ∧ xs.length=TREE (r+3) ∧ Last (r:=r) k colour xs tail := by
  refine ⟨mapDistinct (wordsDistinct k) (walkUnique (spanPos fit)),
    by rw [endings,List.length_map,wordsLength],?_⟩
  intro tail
  constructor
  · intro mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    have len := wordsMem.mp h
    let a := List.replicate (z r-3-k) false
    have ha : a.length+k=z r-3 := by unfold a; rw [List.length_replicate]; omega
    have full : a++b ∈ words (z r-3) := wordsMem.mpr (by rw [List.length_append,len,ha])
    have hit : history (a++b) ∈ histories (z r-3) := List.mem_map_of_mem full
    obtain ⟨xs,leg,opt,e⟩ := occurs (r:=r) colour hit
    obtain ⟨p,f⟩ := breakWord (r:=r) (k:=k) (a:=a) (b:=b) ha
    rw [f] at e
    exact ⟨xs,leg,opt,widthEq fit len,p,e⟩
  rintro ⟨xs,legal,opt,len,p,e⟩
  obtain ⟨q,b,eq,mem,hb⟩ := endOfHistory fit (listed legal opt e)
  rw [List.append_inj_right' eq (len.trans hb.symm)]
  exact mem

theorem totalWidth (fit : k ≤ z r-3) :
    width r k + 2^(z r-1) = 2^z r - 2^(z r-k-1) - k := by
  have big := large r
  have eq : (List.replicate k true).length=k := List.length_replicate ..
  have e := (walkOpt (List.replicate k true) (span r k)).2.2
  have pos := spanPos fit
  have s : span r k+2=2^(z r-k-1) := by unfold span at *; omega
  rw [eq,s,←Nat.pow_add,show k+(z r-k-1)=z r-1 by omega] at e
  have pow : 2^z r = 2^(z r-1)*2 := by
    rw [←Nat.pow_succ,show (z r-1).succ=z r by omega]
  unfold width
  omega

#print axioms everyTail
#print axioms endCount
#print axioms totalWidth
end TreeThree.TwoCoord
