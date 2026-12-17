import CombFrontier

namespace CombReplay
open CombFrontier

def tall : List Nat → Nat
  | [] => 0
  | x::xs => (if 2≤x then 1 else 0)+tall xs

theorem countBound {u v : List Nat} (h : greedy u v=true) : tall u ≤ tall v := by
  induction v generalizing u with
  | nil => cases u <;> simp_all [greedy,tall]
  | cons b v ih =>
    cases u with
    | nil => simp [tall]
    | cons a u =>
      simp only [greedy] at h
      split at h
      · have t := ih h
        simp only [tall]
        split <;> split <;> omega
      · have t := ih h
        simp only [tall] at t ⊢
        omega

def ones (n : Nat) (tail : List Nat) := List.replicate n 1 ++ tail

def suffix : List Nat → List Nat
  | [] => []
  | a::xs => 2 :: ones a (suffix xs)

def word (a : Nat) (xs : List Nat) := ones a (suffix xs)

theorem onesStep (a : Nat) (s : List Nat) : ones (a+1) s=1::ones a s := by
  simp [ones,List.replicate_succ]

theorem tallOnes (a : Nat) (s : List Nat) : tall (ones a s)=tall s := by
  induction a with
  | zero => rfl
  | succ a ih => rw [onesStep]; simpa [tall] using ih

theorem tallSuffix (s : List Nat) : tall (suffix s)=s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [suffix,tall,tallOnes,ih,Nat.add_comm]

theorem first {a b : Nat} {xs ys : List Nat} (len : xs.length=ys.length)
    (h : greedy (word a xs) (word b ys)=true) : a≤b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      cases ys with
      | nil =>
        simp [word,onesStep,ones,suffix,greedy] at h
      | cons t ts =>
        change greedy (ones (a+1) (suffix xs)) (2::ones t (suffix ts))=true at h
        rw [onesStep] at h
        simp only [greedy, Nat.reduceLeDiff, if_true] at h
        have bound := countBound h
        simp only [tallOnes,tallSuffix,List.length_cons] at bound len
        omega
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      unfold word at h
      rw [onesStep,onesStep] at h
      have h' : greedy (word a xs) (word b ys)=true := h
      exact Nat.succ_le_succ (ih h')

theorem eatOnes (b : Nat) (u v : List Nat) : greedy (2::u) (ones b (2::v))=greedy u v := by
  induction b with
  | zero => simp [ones,greedy]
  | succ b ih => rw [onesStep]; simpa [greedy] using ih

theorem strip {a b : Nat} (ab : a≤b) (u v : List Nat) :
    greedy (ones a (2::u)) (ones b (2::v))=greedy u v := by
  induction a generalizing b with
  | zero => exact eatOnes b u v
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [onesStep,onesStep]
      exact ih (by omega)

def fits : List Nat → List Nat → Prop
  | [],[] => True
  | x::xs,y::ys => x≤y ∧ fits xs ys
  | _,_ => False

theorem runsReflect {a b : Nat} {xs ys : List Nat} (len : xs.length=ys.length)
    (h : greedy (word a xs) (word b ys)=true) : a≤b ∧ fits xs ys := by
  have ab := first len h
  refine ⟨ab,?_⟩
  induction xs generalizing a b ys with
  | nil =>
    cases ys <;> simp_all [fits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      change greedy (ones a (2::word x xs)) (ones b (2::word y ys))=true at h
      rw [strip ab] at h
      have l : xs.length=ys.length := by simpa using len
      have xy := first l h
      exact ⟨xy,ih l h xy⟩

/-- The two antidiagonal tag positions distinguish even charts whose later
    coordinates are unbounded. The native word relation allows 1 to match 2. -/
theorem chartReflection {i j K : Nat} {xs ys : List Nat}
    (hi : i<K) (hj : j<K) (len : xs.length=ys.length)
    (emb : native (word i ((K-1-i)::xs)) (word j ((K-1-j)::ys))=true) :
    i=j ∧ fits xs ys := by
  rw [←greedy_exact] at emb
  obtain ⟨small,tag,rest⟩ := runsReflect (by simp [len]) emb
  exact ⟨by omega,rest⟩

theorem onesAlone {a b : Nat} (h : a≤b) : greedy (ones a []) (ones b [])=true := by
  induction a generalizing b with
  | zero => simpa [ones,greedy_exact] using empty (ones b [])
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [onesStep,onesStep]
      exact ih (by omega)

theorem runsGraft {a b : Nat} {xs ys : List Nat} (ab : a≤b) (fit : fits xs ys) :
    greedy (word a xs) (word b ys)=true := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil => exact onesAlone ab
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      change greedy (ones a (2::word x xs)) (ones b (2::word y ys))=true
      rw [strip ab]
      exact ih fit.1 fit.2

theorem cutInDiagonal {a v : Nat} {xs : List Nat}
    (size : a+xs.sum+2*xs.length+1≤v) :
    native (word a xs) (word v (List.replicate xs.length v))=true := by
  rw [←greedy_exact]
  apply runsGraft (by omega)
  have bound : xs.sum≤v := by omega
  clear size
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.sum_cons] at bound
    rw [List.length_cons,List.replicate_succ]
    exact ⟨by omega,ih (by omega)⟩

def cost (w : List Nat) := 1+w.sum

theorem onesSum (n : Nat) (s : List Nat) : (ones n s).sum=n+s.sum := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [onesStep,List.sum_cons,ih]
    omega

theorem wordCost (a : Nat) (xs : List Nat) :
    cost (word a xs)=1+a+xs.sum+2*xs.length := by
  have t (ys : List Nat) : (suffix ys).sum=ys.sum+2*ys.length := by
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [suffix,List.sum_cons,onesSum,ih,List.length_cons]; omega
  simp only [cost,word,onesSum,t]
  omega

theorem chartCost {i K : Nat} (hi : i<K) (xs : List Nat) :
    cost (word i ((K-1-i)::xs))=xs.sum+K+2*xs.length+2 := by
  rw [wordCost,List.sum_cons,List.length_cons]
  omega

def tower : Nat → Nat
  | 0 => 2
  | n+1 => 2^(tower n)

theorem powerFour (k : Nat) : ∃ a, 2^(k+2)=4*a := by
  exact ⟨2^k,by rw [Nat.pow_succ,Nat.pow_succ]; omega⟩

theorem towerBig (k : Nat) : 2≤tower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤tower k)

theorem towerMultiple (k : Nat) : ∃ a, 0<a ∧ tower (k+1)=4*a := by
  obtain ⟨a,eq⟩ := powerFour (tower k-2)
  have h := towerBig k
  rw [show tower k-2+2=tower k by omega] at eq
  exact ⟨a,by have := Nat.two_pow_pos (tower k); omega,eq⟩

theorem cycle (k : Nat) : 2^(4*(k+1))%10=6 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1+1)=4*(k+1)+4 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem lastDigit (k : Nat) : (4*tower (k+2)-1)%10=3 := by
  obtain ⟨a,pos,eq⟩ := towerMultiple k
  have h := cycle (a-1)
  rw [show a-1+1=a by omega,←eq] at h
  change (tower (k+2))%10=6 at h
  have p := towerBig (k+2)
  omega

#print axioms chartReflection
#print axioms cutInDiagonal
#print axioms chartCost
#print axioms lastDigit
end CombReplay
