import TreeThree.TwoCoordSizes

/-! Counts between consecutive boundaries. A coordinate drop can be
recovered as long as the last two terms of its line are visible. -/
namespace TreeThree.TwoCoord
open TreeResearch OrdinaryQuadrant
open Phase (z)
open FriedmanOrderBridge (TREE)

variable {r k n t : Nat}

private theorem endLine (f : Nat → Cell) (m : Nat) :
    ∃ p, line f (m+1) = p ++ [f 0] := by
  induction m with
  | zero => exact ⟨[],rfl⟩
  | succ m ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨f (m+1)::p,by rw [line,h,List.cons_append]⟩

private theorem fullAppend (a b : List Bool) (t : Nat) :
    ∃ p, counts (a++b) :: walk t (a++b) =
      p ++ counts b :: walk (2^a.length*(t+2)-2) b := by
  induction a generalizing t with
  | nil => exact ⟨[],by simp⟩
  | cons c a ih =>
    obtain ⟨p,h⟩ := ih (2*t+2)
    obtain ⟨q,e⟩ := endLine (arm c (counts (a++b))) t
    have zero : arm c (counts (a++b)) 0=counts (a++b) := by cases c <;> simp [arm]
    rw [zero] at e
    refine ⟨counts (c::a++b) :: (q++p),?_⟩
    rw [List.cons_append,walk,e,List.append_assoc,List.singleton_append,h,
      List.length_cons,Nat.pow_succ,Nat.mul_assoc,show 2*(t+2)=2*t+2+2 by omega]
    simp only [List.cons_append,List.append_assoc]

def window (t n : Nat) (bs : List Bool) := (counts bs :: walk t bs).drop n

theorem breakWindow {a b : List Bool} (len : a.length + k = z r-3) (n : Nat) :
    ∃ p, history (a++b) = p ++ window (span r k) n b := by
  obtain ⟨p,e⟩ := fullAppend a b 2
  have big := large r
  have eq : 2^a.length*(2+2)-2 = span r k := by
    unfold span
    rw [show z r-k-1=a.length+2 by omega,Nat.pow_add]
  rw [eq] at e
  refine ⟨p ++ (counts b :: walk (span r k) b).take n,?_⟩
  rw [history,e,window,List.append_assoc,List.take_append_drop]

private theorem dropLine (f : Nat → Cell) (ys : List Cell) (n i : Nat) :
    (line f (i+n) ++ ys).drop n = line f i ++ ys := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show i+n.succ=i+n+1 by omega,line,List.cons_append,List.drop_succ_cons,ih]

theorem windowUnique {a b : List Bool} (pos : 0<t) (keep : n ≤ t)
    (e : window t n a = window t n b) : a=b := by
  cases n with
  | zero =>
    simp only [window,List.drop_zero] at e
    exact walkUnique pos (List.cons.inj e).2
  | succ n =>
    let i := t-(n+1)
    have eq : t+1=(i+2)+n := by unfold i; omega
    have step (c : Bool) (bs : List Bool) :
        window t (n+1) (c::bs) =
        line (arm c (counts bs)) (i+2) ++ walk (2*t+2) bs := by
      rw [window,List.drop_succ_cons,walk,eq,dropLine]
    have empty : window t (n+1) [] = [] := by simp [window,walk]
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons d b => simp [empty,step,line] at e
    | cons c a =>
      cases b with
      | nil => simp [empty,step,line] at e
      | cons d b =>
        rw [step,step] at e
        obtain ⟨hd,tl⟩ := List.append_inj e (by rw [lineLength,lineLength])
        have same : c=d := by
          cases c <;> cases d <;> simp [line,arm] at hd ⊢ <;> omega
        exact congrArg₂ List.cons same (walkUnique (by omega) tl)

noncomputable def windows (r k n : Nat) :=
  (words k).map (window (span r k) n)

def Terminal (m : Nat) (colour : Fin (r+3)) (tail : List Cell) :=
  tail.length = m ∧ ∃ xs p, TreeLegal 1 xs ∧ xs.length = TREE (r+3) ∧
    Ending (r:=r) colour xs (p++tail)

private theorem windowLength (fit : k ≤ z r-3) {bs : List Bool} (len : bs.length=k)
    (n : Nat) : (window (span r k) n bs).length = width r k+1-n := by
  rw [window,List.length_drop,List.length_cons,widthEq fit len]

/-- Delete n terms starting with the count vector before the first
visible line. When k is positive at least two line terms remain. -/
theorem windowCount (fit : k ≤ z r-3) (keep : n ≤ span r k)
    (colour : Fin (r+3)) :
    (windows r k n).Nodup ∧ (windows r k n).length=2^k ∧
    ∀ tail, tail ∈ windows r k n ↔
      Terminal (r:=r) (width r k+1-n) colour tail := by
  refine ⟨mapDistinct (wordsDistinct _) (windowUnique (spanPos fit) keep),
    by rw [windows,List.length_map,wordsLength],?_⟩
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
    obtain ⟨p,f⟩ := breakWindow (r:=r) (k:=k) (a:=a) (b:=b) ha n
    rw [f] at e
    exact ⟨windowLength fit len n,xs,p,leg,opt,e⟩
  rintro ⟨len,xs,p,legal,opt,e⟩
  obtain ⟨bs,h,eq⟩ := List.mem_map.mp (listed legal opt e)
  have size := wordsMem.mp h
  let a := bs.take (z r-3-k)
  let b := bs.drop (z r-3-k)
  have ha : a.length+k=z r-3 := by unfold a; rw [List.length_take]; omega
  have hb : b.length=k := by unfold b; rw [List.length_drop]; omega
  have split : a++b=bs := List.take_append_drop ..
  obtain ⟨q,cut⟩ := breakWindow (r:=r) (k:=k) (a:=a) (b:=b) ha n
  rw [split,eq] at cut
  exact List.mem_map.mpr ⟨b,wordsMem.mpr hb,
    (List.append_inj_right' cut (len.trans (windowLength fit hb n).symm)).symm⟩

theorem widthStep (fit : k+1 ≤ z r-3) :
    width r (k+1) = width r k + span r (k+1) + 1 := by
  have big := large r
  have h := spanPos fit
  have e : span r k = 2*span r (k+1)+2 := by
    unfold span at *
    rw [show z r-k-1=(z r-(k+1)-1)+1 by omega,Nat.pow_succ]
    omega
  let b := List.replicate k true
  have len : b.length=k := List.length_replicate ..
  have m := widthEq (r:=r) fit (bs:=true::b) (by rw [List.length_cons,len])
  rw [walk,List.length_append,lineLength,←e,widthEq (by omega) len] at m
  omega

/-- For a suffix that includes all final paths plus m preceding forks,
the number of possible shapes doubles at each of these thresholds. -/
theorem intervalCount (fit : k ≤ z r-3) {m : Nat}
    (lower : k=0 ∨ width r (k-1)+2 ≤ m) (upper : m ≤ width r k + 1)
    (colour : Fin (r+3)) :
    ∃ catalog : List (List Cell), catalog.Nodup ∧ catalog.length = 2^k ∧
      ∀ tail, tail ∈ catalog ↔ Terminal (r:=r) m colour tail := by
  have keep : width r k+1-m ≤ span r k := by
    cases k with
    | zero =>
      have := spanPos fit
      have e : width r 0 = 0 := by simp [width]
      omega
    | succ k =>
      have := widthStep fit
      rw [Nat.succ_sub_one] at lower
      omega
  obtain ⟨no,num,mem⟩ := windowCount fit keep colour
  rw [show width r k+1-(width r k+1-m)=m by omega] at mem
  exact ⟨_,no,num,mem⟩

/-- Including all final paths, suffixes of every length in the interval
from (N+1)/2+2 to 3(N+1)/4 have exactly two possible shape histories. -/
theorem twoEndings {length : Nat} (colour : Fin (r+3))
    (lo : (TREE (r+3)+1)/2+2 ≤ length)
    (hi : length ≤ 3*(TREE (r+3)+1)/4) :
    ∃ catalog : List (List Cell), catalog.Nodup ∧ catalog.length = 2 ∧
      ∀ tail, tail ∈ catalog ↔ Terminal (r:=r) (length-2^(z r-1)) colour tail := by
  obtain ⟨xs,ok,num⟩ := attained r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pow⟩ := Phase.last ok num
  have big := large r
  have a : 2^z r = 2^(z r-1)*2 := by
    rw [←Nat.pow_succ,show (z r-1).succ=z r by omega]
  have b : 2^(z r-1) = 2^(z r-2)*2 := by
    rw [←Nat.pow_succ,show (z r-2).succ=z r-1 by omega]
  have e : width r 0=0 := by simp [width]
  have f := widthStep (r:=r) (k:=0) (by omega)
  have spanEq : span r 1 = 2^(z r-2)-2 := by
    unfold span
    rw [show z r-1-1=z r-2 by omega]
  change width r 1 = width r 0 + span r 1 + 1 at f
  apply intervalCount (r:=r) (k:=1) (by omega) _ _ colour
  · exact Or.inr (by rw [Nat.sub_self,e]; omega)
  · omega

#print axioms twoEndings
#print axioms intervalCount
#print axioms windowCount
#print axioms widthStep
end TreeThree.TwoCoord
