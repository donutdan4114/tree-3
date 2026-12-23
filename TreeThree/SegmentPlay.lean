import TreeThree.SegmentShape
import TreeThree.SegmentSchedule

/-! Lift legal runs through ordinary rows and boundaries.
The length stored in a play is a lower bound, so the extra turns
in the first run can always be kept when two runs are joined. -/
namespace TreeThree.Segment
open TreeResearch GoucherRuns NativeBranches
open Spine (Run row rowSize)
open FundingShapes (Bi)

def Play (r k t n : Nat) := ∃ xs, Run t xs ∧ n ≤ xs.length ∧ ∀ T ∈ xs, Form r k T
def Rows (r k m t n : Nat) := ∃ xs, Run t xs ∧ n ≤ xs.length ∧
  ∀ T ∈ xs, ∃ i S, i ≤ m ∧ Form r k S ∧ T = row i S

private theorem base (x t : Nat) (fit : x+4 ≤ t) : Play 0 0 t (2*weak x) := by
  obtain ⟨xs,ok,len,shape⟩ := Spine.base 0 x t fit
  rw [show 2*0+t=t by omega] at ok
  refine ⟨xs,ok,len,?_⟩
  intro T ht
  cases shape T ht with
  | bottom pos => exact .bottom pos

/-- A uniform wrapper of fixed cost preserves legality if it reflects
comparisons between members of the family. -/
private theorem wrap {r k t : Nat} {xs : List Bi} (f : Bi → Bi) (c : Nat)
    (size : ∀ T, (f T).nodes.length = T.nodes.length+c)
    (reflect : ∀ {S T}, Form r k S → Form r k T → Enters (f S) (f T) → Enters S T)
    (ok : Run t xs) (h : ∀ T ∈ xs, Form r k T) :
    Run (t+c) (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    have tail := ih ok.2.2 (fun T ht => h T (List.mem_cons_of_mem _ ht))
    refine ⟨?_,?_,?_⟩
    · change (f S).nodes.length ≤ _
      rw [size]
      exact Nat.add_le_add_right ok.1 _
    · intro U hu cmp
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
      exact ok.2.1 T ht (reflect (h S (by simp)) (h T (List.mem_cons_of_mem _ ht)) cmp)
    · rwa [show t+1+c=t+c+1 by omega] at tail

private theorem addRow {r k t : Nat} {xs : List Bi} (n : Nat)
    (ok : Run t xs) (h : ∀ T ∈ xs, Form r k T) :
    Run (t+n+1) (xs.map (row n)) := by
  rw [Nat.add_assoc]
  exact wrap (row n) (n+1) (fun T => by rw [rowSize,Nat.add_assoc])
    (fun hs ht cmp => (reflectRow hs ht cmp).2) ok h

private theorem single (r k t n : Nat) (h : Play r k t n) : Rows r k 0 (t+1) n := by
  obtain ⟨xs,ok,len,form⟩ := h
  refine ⟨_,addRow 0 ok form,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨0,S,Nat.le_refl _,form _ hs,rfl⟩

private theorem push (r k m t n p : Nat)
    (first : Play r k t n) (rest : Rows r k m (t+m+2+n) p) : Rows r k (m+1) (t+m+2) (n+p) := by
  obtain ⟨xs,ok,len,form⟩ := first
  obtain ⟨ys,good,long,after⟩ := rest
  have front := addRow (m+1) ok form
  have full := DecimalExchange.join front (relax good (by rw [List.length_map]; omega)) (by
    intro S hs T ht cmp
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,Y,low,hy,rfl⟩ := after T ht
    have := (reflectRow (form X hx) hy cmp).1
    omega)
  unfold Rows
  rw [show t+m+2=t+(m+1)+1 by omega]
  refine ⟨_,full,by rw [List.length_append,List.length_map]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨X,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨_,X,Nat.le_refl _,form X hx,rfl⟩
  · obtain ⟨i,X,le,hx,rfl⟩ := after T h
    exact ⟨i,X,by omega,hx,rfl⟩

private theorem forget (r k m t n : Nat) (h : Rows r k m t n) : Play r (k+1) t n := by
  obtain ⟨xs,ok,len,form⟩ := h
  refine ⟨_,ok,len,?_⟩
  intro T ht
  obtain ⟨i,X,_,hx,rfl⟩ := form T ht
  exact .step i hx

private theorem trim (r k t n p : Nat) (h : Play r k t n) (le : p ≤ n) : Play r k t p := by
  obtain ⟨xs,ok,len,form⟩ := h
  exact ⟨xs,ok,le.trans len,form⟩

private theorem tag (r k t n : Nat) (h : Play r k t n) : Play (r+1) 0 (t+3) n := by
  obtain ⟨xs,ok,len,form⟩ := h
  refine ⟨_,wrap «seal» 3 sealSize (fun a b => reflectSeal a b) ok form,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact .boundary (form _ hs)

/-- The two runs share a boundary. A drop in the number of rows
immediately under that boundary lets all deeper rows change freely. -/
private theorem doubleTag (r k t n p : Nat) (a : Play r (k+1) t n) (b : Play r k (t+n) p) :
    Play (r+1) 0 (t+3) (n+p) := by
  obtain ⟨xs,ok,len,form⟩ := a
  obtain ⟨ys,good,long,after⟩ := b
  have first := wrap «seal» 3 sealSize (fun a b => reflectSeal a b) ok form
  have second := wrap «seal» 3 sealSize (fun a b => reflectSeal a b) good after
  have full := DecimalExchange.join first (relax second (by rw [List.length_map]; omega)) (by
    intro S hs T ht cmp
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp ht
    have h := form X hx
    have g := after Y hy
    have := order h g (reflectSeal h g cmp)
    omega)
  refine ⟨_,full,by simp only [List.length_append,List.length_map]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨X,hx,rfl⟩ := List.mem_map.mp h
    exact .boundary (form X hx)
  · obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp h
    exact .boundary (after Y hy)

theorem realize (r k x t : Nat) (fit : 2*x+k+4*r+4 ≤ t) :
    Play r k t (2*G r k x) :=
  schedule Play Rows base single push forget trim tag doubleTag r k x t fit

#print axioms realize
end TreeThree.Segment
