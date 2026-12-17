import CompilerMarkers

/-! The complete d-ary marker has h levels of edges. All comparisons in this
file are the unrestricted native meet embeddings of its address realization. -/
namespace MarkerRank
open NativeBranches NativeComb CompilerMarkers

theorem sizeGraft (kids : Fin n → Mono) :
    (graft 0 kids).nodes.length=1+((List.finRange n).map (fun i => (kids i).nodes.length)).sum := by
  simp [graft,childAddresses,List.length_flatMap,List.map_map,Nat.add_comm,Function.comp_def]

theorem sizeZero (d : Nat) : (marker d 0).nodes.length=1 := rfl

theorem sizeSucc (d h : Nat) :
    (marker d (h+1)).nodes.length=1+d*(marker d h).nodes.length := by
  rw [marker,sizeGraft,List.map_const']
  simp [List.sum_replicate_nat]

theorem positive (S : Mono) : 0<S.nodes.length := List.length_pos_of_mem S.root

theorem sizeLower (d h : Nat) : d^h≤(marker d h).nodes.length := by
  induction h with
  | zero => exact Nat.le_refl 1
  | succ h ih =>
    rw [sizeSucc,Nat.pow_succ,Nat.mul_comm (d^h)]
    exact Nat.le_trans (Nat.mul_le_mul_left d ih) (by omega)

theorem sizeUpper {d : Nat} (arity : 2≤d) (h : Nat) :
    (marker d h).nodes.length+1≤2*d^h := by
  induction h with
  | zero => simp [sizeZero]
  | succ h ih =>
    have bound := Nat.mul_le_mul_left d ih
    rw [Nat.mul_add,Nat.mul_one] at bound
    rw [sizeSucc,Nat.pow_succ]
    rw [Nat.mul_left_comm d 2,Nat.mul_comm d (d^h)] at bound
    omega

theorem heightStrict {d : Nat} (arity : 0<d) (h : Nat) :
    (marker d h).nodes.length < (marker d (h+1)).nodes.length := by
  rw [sizeSucc]
  have le : 1*(marker d h).nodes.length≤d*(marker d h).nodes.length :=
    Nat.mul_le_mul_right _ arity
  simp only [Nat.one_mul] at le; omega

theorem nest {d : Nat} (arity : 0<d) {i j : Nat} (le : i≤j) :
    Enters (marker d i) (marker d j) := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le; exact ident _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; exact ident _
    · exact enterChild _ (fun _ : Fin d => marker d j) ⟨0,arity⟩ (ih (by omega))

theorem zeroMarker (i j : Nat) : Enters (marker 0 i) (marker 0 j) := by
  cases i <;> cases j <;> apply (constructorLaw ..).mpr <;>
    exact Or.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩

/-- Exact containment includes the degenerate zero-arity family. -/
theorem markerOrder (d i j : Nat) : Enters (marker d i) (marker d j) ↔ d=0 ∨ i≤j := by
  by_cases z : d=0
  · subst d; exact ⟨fun _ => Or.inl rfl,fun _ => zeroMarker i j⟩
  have ar : 0<d := by omega
  constructor
  · intro e; right; apply Nat.le_of_not_gt; intro bad
    have sub := embSize (nest ar (by omega : j+1≤i))
    have cap := embSize e
    have lt := heightStrict ar j; omega
  · rintro (bad|le)
    · contradiction
    · exact nest ar le

theorem nativeOrder (d i j : Nat) :
    Nonempty (TreeResearch.Embedding (real (marker d i)) (real (marker d j))) ↔ d=0 ∨ i≤j :=
  (NativeBranches.exact ..).symm.trans (markerOrder d i j)

theorem avoidUp {d i j : Nat} (dpos : 0<d) (le : i≤j) {S : Mono}
    (small : ¬Enters (marker d i) S) : ¬Enters (marker d j) S :=
  fun e => small (compose (nest dpos le) e)

theorem constructor (d h : Nat) (kids : Fin n → Mono) :
    Enters (marker d (h+1)) (graft 0 kids) ↔
    (∃ f : Fin d → Fin n, (∀ i j, f i=f j → i=j) ∧ ∀ i, Enters (marker d h) (kids (f i))) ∨
    (∃ j, Enters (marker d (h+1)) (kids j)) := by
  change Enters (graft 0 (fun _ : Fin d => marker d h)) (graft 0 kids) ↔ _
  rw [constructorLaw]; simp [marker]

def unary (S : Mono) := graft 0 (fun _ : Fin 1 => S)
def stem : Nat → Mono → Mono
  | 0,s => s
  | n+1,s => unary (stem n s)

theorem stemSize (n : Nat) (S : Mono) : (stem n S).nodes.length=n+S.nodes.length := by
  induction n with
  | zero => simp [stem]
  | succ n ih => simp [stem,unary,sizeGraft,List.finRange,List.ofFn_succ,ih]; omega

theorem intoStem (n : Nat) (S : Mono) : Enters S (stem n S) := by
  induction n with
  | zero => exact ident _
  | succ n ih => exact enterChild _ (fun _ : Fin 1 => stem n S) 0 ih

theorem throughStem {d : Nat} (ar : 2≤d) (h n : Nat) (S : Mono) :
    Enters (marker d (h+1)) (stem n S) ↔ Enters (marker d (h+1)) S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stem,unary,smallConstructor (hn:=by omega)]
    exact ⟨fun ⟨_,e⟩ => ih.mp e,fun e => ⟨0,ih.mpr e⟩⟩

theorem binaryRule (h : Nat) (A B : Mono) :
    Enters (marker 2 (h+1)) (pair A B) ↔
      (Enters (marker 2 h) A ∧ Enters (marker 2 h) B) ∨
      Enters (marker 2 (h+1)) A ∨ Enters (marker 2 (h+1)) B := by
  let m := marker 2 h
  have eq : marker 2 (h+1)=pair m m := by
    change graft 0 _=graft 0 _
    apply congrArg (graft 0)
    funext i; simp [pairKids,m]
  rw [eq,pairLaw]
  constructor
  · rintro (a|⟨b,a⟩|c); exact Or.inl a; exact Or.inl ⟨a,b⟩; exact Or.inr c
  · rintro (ab|c); exact Or.inl ab; exact Or.inr (Or.inr c)

/-- A binary list whose terminator is M_i and whose items avoid M_i
never contains M_(i+1), independently of its length. -/
theorem binaryList (h : Nat) (xs : List Mono) (heads : ∀ x∈xs, ¬Enters (marker 2 h) x) :
    Enters (marker 2 h) (listCode (marker 2 h) xs) ∧
    ¬Enters (marker 2 (h+1)) (listCode (marker 2 h) xs) := by
  refine ⟨containsBar _ _,?_⟩
  induction xs with
  | nil => intro e; have := (markerOrder 2 (h+1) h).mp e; omega
  | cons x xs ih =>
    intro e
    have n := heads x (by simp)
    rcases (binaryRule ..).mp e with ⟨bad,_⟩|bad|bad
    · exact n bad
    · exact avoidUp (by decide : 0<2) (by omega : h≤h+1) n bad
    · exact ih (fun a h => heads a (List.mem_cons_of_mem x h)) bad

#print axioms nativeOrder
#print axioms binaryList
end MarkerRank
