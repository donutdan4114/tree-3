import TreeThree.BandStack
import TreeThree.BandGrowth

/-! Legal histories supported on a family of trees. A fixed outer band
allows successive blocks whose short-arm counters strictly decrease. -/
namespace TreeThree.Band
open TreeResearch GoucherRuns NativeBranches FundingShapes
open Spine (Run)

def Play (A : Bi → Prop) (t n : Nat) : Prop :=
  ∃ xs, Run t xs ∧ n ≤ xs.length ∧ ∀ T ∈ xs, A T

def Heads (A : Bi → Prop) (d r m : Nat) (T : Bi) : Prop :=
  ∃ i S, i ≤ m ∧ Stack A d r S ∧ T = band d i S

variable {A B : Bi → Prop} {r d m n p t : Nat}

theorem Play.weaken (h : Play A t n) (f : ∀ {T}, A T → B T) (le : p ≤ n) : Play B t p := by
  obtain ⟨xs,ok,len,form⟩ := h
  exact ⟨xs,ok,le.trans len,fun _ ht => f (form _ ht)⟩

theorem Play.top (h : Play (Heads A d r m) t n) (le : p ≤ n) : Play (Top A d (r+1)) t p := by
  apply h.weaken _ le
  rintro T ⟨i,S,_,hs,rfl⟩
  exact ⟨i,S,hs,rfl⟩

private theorem wrap {xs : List Bi} (ok : Good A) (m : Nat)
    (hist : Run t xs) (form : ∀ T ∈ xs, Stack A d r T) :
    Run (t+(2*d+m+1)) (xs.map (band d m)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    have tail := ih hist.2.2 (fun T ht => form T (List.mem_cons_of_mem _ ht))
    refine ⟨?_,?_,?_⟩
    · change (band d m S).nodes.length ≤ _
      rw [size]
      exact Nat.add_le_add_right hist.1 _
    · intro U hu cmp
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
      exact hist.2.1 T ht (reflect ok (form S (by simp)) (form T (List.mem_cons_of_mem _ ht)) cmp).2
    · rwa [show t+1+(2*d+m+1)=t+(2*d+m+1)+1 by omega] at tail

theorem single (ok : Good A) (h : Play (Stack A d r) (t-(2*d+1)) n)
    (fit : 2*d+1 ≤ t) : Play (Heads A d r 0) t n := by
  obtain ⟨xs,hist,len,form⟩ := h
  have full := wrap ok 0 hist form
  rw [Nat.sub_add_cancel fit] at full
  refine ⟨_,full,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨0,S,Nat.le_refl _,form _ hs,rfl⟩

theorem push (ok : Good A) (fit : 2*d+m+2 ≤ t)
    (first : Play (Stack A d r) (t-(2*d+m+2)) n)
    (rest : Play (Heads A d r m) (t+n) p) : Play (Heads A d r (m+1)) t (n+p) := by
  obtain ⟨xs,hist,len,form⟩ := first
  obtain ⟨ys,good,long,after⟩ := rest
  have front := wrap ok (m+1) hist form
  rw [show t-(2*d+m+2)+(2*d+(m+1)+1)=t by omega] at front
  have full := DecimalExchange.join front (relax good (by rw [List.length_map]; omega)) (by
    intro S hs T ht cmp
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,Y,low,hy,rfl⟩ := after T ht
    have := (reflect ok (form X hx) hy cmp).1
    omega)
  refine ⟨_,full,by rw [List.length_append,List.length_map]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨X,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨_,X,Nat.le_refl _,form X hx,rfl⟩
  · obtain ⟨i,X,le,hx,rfl⟩ := after T h
    exact ⟨i,X,by omega,hx,rfl⟩

/-- The base is a single marked green vertex over a one-colour tree,
with either one or two short blue arms. -/
def Bottom (T : Bi) := ∃ b X, 0 < 0+b ∧ T = GoucherShape.body 0 b X

theorem bottomGood : Good Bottom := by
  constructor
  · rintro T ⟨b,X,pos,rfl⟩
    exact .bottom pos
  · rintro S T a m ⟨b,X,pos,rfl⟩ ⟨n,Y,_,rfl⟩
    exact avoidBody (.bottom pos)

theorem bottomPlay (x t : Nat) (fit : x+4 ≤ t) : Play Bottom t (2*weak x) := by
  obtain ⟨xs,ok,len,shape⟩ := Spine.base 0 x t fit
  rw [show 2*0+t=t by omega] at ok
  refine ⟨xs,ok,len,?_⟩
  intro T ht
  cases shape T ht with
  | bottom pos => exact ⟨_,_,pos,rfl⟩

end TreeThree.Band
