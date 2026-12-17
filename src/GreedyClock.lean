import ControlledTriple

namespace GreedyClock
open ControlledTriple (Triple)
open CombReplay (tower)

/-- Greedy predecessor in the degree-(n+1) layer, in decreasing lexical
order of the three projected coordinates. -/
def step (n : Nat) : Triple → Option Triple
  | (a,b,c+1) => some (a,b,c)
  | (a,b+1,0) => some (a,b,n+1-a-b)
  | (a+1,0,0) => some (a,n+1-a,0)
  | (0,0,0) => none

inductive Run : Nat → Triple → List Triple → Prop
  | stop (n) : Run n (0,0,0) [(0,0,0)]
  | more {n x y xs} : step n x=some y → Run (n+1) y xs → Run n x (x::xs)

/-- The degree immediately after the last pivot. -/
def finish (n : Nat) (a b c : Nat) : Nat :=
  match a,b,c with
  | a,b,c+1 => finish (n+1) a b c
  | a,b+1,0 => finish (n+1) a b (n+1-a-b)
  | a+1,0,0 => finish (n+1) a (n+1-a) 0
  | 0,0,0 => n+1
termination_by (a,b,c)

theorem existsRun (n a b c : Nat) :
    ∃ xs, Run n (a,b,c) xs ∧ n+xs.length=finish n a b c := by
  cases c with
  | succ c =>
    obtain ⟨xs,run,clock⟩ := existsRun (n+1) a b c
    exact ⟨(a,b,c+1)::xs,.more (by cases a <;> cases b <;> rfl) run,by rw [finish,List.length_cons]; omega⟩
  | zero =>
    cases b with
    | succ b =>
      obtain ⟨xs,run,clock⟩ := existsRun (n+1) a b (n+1-a-b)
      exact ⟨(a,b+1,0)::xs,.more (by cases a <;> rfl) run,by rw [finish,List.length_cons]; omega⟩
    | zero =>
      cases a with
      | succ a =>
        obtain ⟨xs,run,clock⟩ := existsRun (n+1) a (n+1-a) 0
        exact ⟨(a+1,0,0)::xs,.more rfl run,by rw [finish,List.length_cons]; omega⟩
      | zero => exact ⟨_,.stop n,by rw [finish]; rfl⟩
termination_by (a,b,c)

theorem spendLast (n a b c : Nat) : finish n a b c=finish (n+c) a b 0 := by
  induction c generalizing n with
  | zero => rfl
  | succ c ih =>
    rw [finish,ih]; congr 1; omega

/-- When the last coordinate is zero, consuming b complete rows sends the
slack s to 2^b*(s+4)-4. -/
theorem spendRows (a b s : Nat) :
    finish (a+b+s) a b 0=finish (a+(2^b*(s+4)-4)) a 0 0 := by
  induction b generalizing s with
  | zero => simp
  | succ b ih =>
    rw [finish,spendLast]
    have go := ih (2*s+4)
    have left : a+(b+1)+s+1+(a+(b+1)+s+1-a-b)=a+b+(2*s+4) := by omega
    rw [left,go]
    congr 2
    rw [Nat.pow_succ,Nat.mul_assoc]
    have : 2*s+4+4=2*(s+4) := by omega
    rw [this]

/-- One full first-coordinate phase exponentiates the slack plus four. -/
theorem spendLayer (a s : Nat) :
    finish (a+1+s) (a+1) 0 0=finish (a+(2^(s+4)-4)) a 0 0 := by
  rw [finish]
  have arg : a+1+s+1-a=s+2 := by omega
  rw [arg]
  have clock : a+1+s+1=a+(s+2)+0 := by omega
  rw [clock,spendRows]; simp only [Nat.zero_add]
  have scale : 2^(s+2)*4=2^(s+4) := (Nat.pow_add 2 (s+2) 2).symm
  rw [scale]

theorem allLayers (a i s : Nat) (phase : s+4=tower (i+1)) :
    finish (a+s) a 0 0+3=tower (i+a+1) := by
  induction a generalizing i s with
  | zero => rw [finish]; simpa using phase
  | succ a ih =>
    rw [spendLayer]
    have large : 4≤2^(s+4) :=
      Nat.le_trans (by decide : 4≤2^4) (Nat.pow_le_pow_right (by decide) (by omega))
    have next : 2^(s+4)-4+4=tower ((i+1)+1) := by
      change 2^(s+4)-4+4=2^(tower (i+1)); rw [←phase]; omega
    simpa only [show i+(a+1)+1=(i+1)+a+1 by omega] using ih (i+1) _ next

theorem exactRun (d : Nat) :
    ∃ xs : List Triple, Run d (d,0,0) xs ∧ d+xs.length+3=tower (d+1) := by
  obtain ⟨xs,h,clock⟩ := existsRun d d 0 0
  refine ⟨xs,h,?_⟩
  have result := allLayers d 0 0 (by decide)
  simpa [clock] using result

#print axioms exactRun
end GreedyClock
