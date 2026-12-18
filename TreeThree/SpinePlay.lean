import TreeThree.SpineShape
import TreeThree.SpineSchedule

/-! Realize the counter schedule by genuine trees. -/
namespace TreeThree.Spine
open TreeResearch GlobalExchange GoucherRuns GoucherShape GoucherReflect GoucherSize
open NativeBranches (real Enters)
open NativeAddresses (present)
open FundingShapes (Bi)

abbrev Run := Legal (α:=Bi) Enters (fun T => T.nodes.length)
def Play (k d t n : Nat) := ∃ xs, Run (2*k+t) xs ∧ n ≤ xs.length ∧ ∀ T ∈ xs, Shape k d T
def Rows (k d m t n : Nat) := ∃ xs, Run (2*k+t) xs ∧ n ≤ xs.length ∧
  ∀ T ∈ xs, ∃ i S, i ≤ m ∧ Shape k d S ∧ T = row i S

variable (k : Nat)

private noncomputable def loadTree (b : Nat) (T : Tree 1) := body k b (present T)

private theorem loadPlay {b s t : Nat} {xs : List (Tree 1)}
    (pos : 0 < b) (ok : TreeLegal s xs) (fit : 2*k+s+b+1 ≤ t) :
    Run t (xs.map (loadTree k b)) := by
  induction xs generalizing s t with
  | nil => trivial
  | cons X xs ih =>
    refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
    · change (loadTree k b X).nodes.length ≤ t
      rw [loadTree,bodySize,NativeAddresses.size]
      have := ok.1
      omega
    · intro T ht cmp
      obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp ht
      exact ok.2.1 Y hy (BinReplay.see ((bodyOrder (by omega) cmp).2.2 rfl rfl))

/-- At the bottom, use the very same optimal weak history twice.
The first copy has two short arms and the second has one. Both have k long arms. -/
theorem base (x t : Nat) (fit : x+4 ≤ t) : Play k 0 t (2*weak x) := by
  obtain ⟨xs,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change xs.length = weak x at len
  have first := loadPlay k (b:=2) (t:=2*k+t) (by decide) ok (by omega)
  have second := loadPlay k (b:=1) (t:=2*k+t+(xs.map (loadTree k 2)).length) (by decide) ok (by omega)
  have full := DecimalExchange.join first second (by
    intro S hs T ht cmp
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp ht
    have := (bodyOrder (by omega) cmp).2.1
    omega)
  refine ⟨_,full,by simp only [List.length_append,List.length_map]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨X,_,rfl⟩ := List.mem_map.mp h
    exact Shape.bottom (by omega)
  · obtain ⟨X,_,rfl⟩ := List.mem_map.mp h
    exact Shape.bottom (by omega)

private theorem addRow {d t : Nat} {xs : List Bi} (n : Nat)
    (ok : Run t xs) (h : ∀ T ∈ xs, Shape k d T) :
    Run (t+n+1) (xs.map (row n)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    have tail := ih ok.2.2 (fun T ht => h T (List.mem_cons_of_mem _ ht))
    refine ⟨?_,?_,?_⟩
    · change (row n S).nodes.length ≤ _
      rw [rowSize]
      have : S.nodes.length ≤ t := ok.1
      omega
    · intro U hu cmp
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
      exact ok.2.1 T ht (reflect (h S (by simp)) (h T (List.mem_cons_of_mem _ ht)) cmp).2
    · rw [show t+1+n+1=t+n+1+1 by omega] at tail
      exact tail

private theorem single (d t n : Nat) (h : Play k d t n) : Rows k d 0 (t+1) n := by
  obtain ⟨xs,ok,len,form⟩ := h
  refine ⟨_,addRow k 0 ok form,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨0,S,Nat.le_refl _,form _ hs,rfl⟩

private theorem push (d m t n p : Nat)
    (first : Play k d t n) (rest : Rows k d m (t+m+2+n) p) : Rows k d (m+1) (t+m+2) (n+p) := by
  obtain ⟨xs,ok,len,form⟩ := first
  obtain ⟨ys,good,long,after⟩ := rest
  have front := addRow k (m+1) ok form
  have full := DecimalExchange.join front (relax good (by rw [List.length_map]; omega)) (by
    intro S hs T ht cmp
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,Y,low,hy,rfl⟩ := after T ht
    have := (reflect (form X hx) hy cmp).1
    omega)
  unfold Rows
  rw [show 2*k+(t+m+2)=2*k+t+(m+1)+1 by omega]
  refine ⟨_,full,by rw [List.length_append,List.length_map]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨X,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨_,X,Nat.le_refl _,form X hx,rfl⟩
  · obtain ⟨i,X,le,hx,rfl⟩ := after T h
    exact ⟨i,X,by omega,hx,rfl⟩

private theorem forget (d m t n : Nat) (h : Rows k d m t n) : Play k (d+1) t n := by
  obtain ⟨xs,ok,len,form⟩ := h
  refine ⟨_,ok,len,?_⟩
  intro T ht
  obtain ⟨i,X,_,hx,rfl⟩ := form T ht
  exact .step i hx

private theorem trim (d t n p : Nat) (h : Play k d t n) (le : p ≤ n) : Play k d t p := by
  obtain ⟨xs,ok,len,form⟩ := h
  exact ⟨xs,ok,le.trans len,form⟩

theorem realize (d x t : Nat) (fit : 2*x+2*d+4 ≤ t) :
    Play k d t (2*D d x) :=
  schedule (Play k) (Rows k) (base k) (single k) (push k) (forget k) (trim k) d x t fit

#print axioms realize
end TreeThree.Spine
