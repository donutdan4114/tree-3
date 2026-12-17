import MonomialShadow

/-! Compress a pair of exponents one fibre at a time. Replacing the j-th
exponent by its rank in that fibre leaves the total on the pair unchanged. -/
namespace CoordinateCompression
open Finset MonomialShadow
attribute [-instance] instDecidableEqFin

def key (i j : Fin k) (x : Exps k) : Exps k :=
  fun v => if v=i then x i+x j else if v=j then 0 else x v
def put (i j : Fin k) (x : Exps k) (t : ℕ) : Exps k :=
  fun v => if v=i then x i+x j-t else if v=j then t else x v

variable {i j : Fin k}

theorem key_put (h : i≠j) (x : Exps k) {t} (le : t≤x i+x j) :
    key i j (put i j x t)=key i j x := by
  funext v; by_cases vi : v=i <;> by_cases vj : v=j <;>
    simp [key,put,vi,vj,h,h.symm] <;> omega

theorem key_ext {x y : Exps k} (same : key i j x=key i j y) (slot : x j=y j) :
    x=y := by
  funext v
  by_cases vi : v=i
  · subst v; have eq := congrFun same i; simp [key,slot] at eq; exact eq
  by_cases vj : v=j
  · subst v; exact slot
  · simpa [key,vi,vj] using congrFun same v

noncomputable def slots (i j : Fin k) (F : Family k) (x : Exps k) : Finset ℕ := by
  classical exact (F.filter (fun z => key i j z=key i j x)).image (fun z => z j)

theorem mem_slots {F : Family k} {x : Exps k} {t : ℕ} :
    t∈slots i j F x ↔ ∃ z∈F, key i j z=key i j x ∧ z j=t := by
  classical
  simp only [slots,mem_image,mem_filter]
  constructor
  · rintro ⟨z,⟨hz,eq⟩,r⟩; exact ⟨z,hz,eq,r⟩
  · rintro ⟨z,hz,eq,r⟩; exact ⟨z,⟨hz,eq⟩,r⟩

theorem slots_congr (F : Family k) {x y : Exps k} (same : key i j x=key i j y) :
    slots i j F x=slots i j F y := by simp only [slots,same]

def rank (S : Finset ℕ) (t : ℕ) := (S.filter (·<t)).card

theorem rank_le (S : Finset ℕ) (t : ℕ) : rank S t≤t := by
  simpa using card_le_card (show S.filter (·<t) ⊆ range t from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)

theorem rank_strict {S : Finset ℕ} {a b : ℕ} (inS : a∈S) (lt : a<b) : rank S a<rank S b := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    (mem_filter.mp h).2.trans lt⟩,?_⟩
  intro eq
  have good : a∈S.filter (·<b) := mem_filter.mpr ⟨inS,lt⟩
  rw [←eq] at good; exact (Nat.lt_irrefl _) (mem_filter.mp good).2

private theorem rank_inj {S : Finset ℕ} : Set.InjOn (rank S) S := by
  intro a ha b hb eq
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact False.elim ((rank_strict ha ab).ne eq)
  · rfl
  · exact False.elim ((rank_strict hb ba).ne eq.symm)

theorem rank_lt {S : Finset ℕ} {a : ℕ} (ha : a∈S) : rank S a<S.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  intro eq; rw [←eq] at ha; exact (Nat.lt_irrefl _) (mem_filter.mp ha).2

private theorem ranks (S : Finset ℕ) : S.image (rank S)=range S.card := by
  apply eq_of_subset_of_card_le
  · rintro _ h; obtain ⟨a,ha,rfl⟩ := mem_image.mp h; exact mem_range.mpr (rank_lt ha)
  · rw [card_range,card_image_of_injOn rank_inj]

noncomputable def compressAt (i j : Fin k) (F : Family k) (x : Exps k) :=
  put i j x (rank (slots i j F x) (x j))

noncomputable def compress (i j : Fin k) (F : Family k) := F.image (compressAt i j F)

theorem afterKey (h : i≠j) (F : Family k) (x : Exps k) :
    key i j (compressAt i j F x)=key i j x :=
  key_put h _ (Nat.le_trans (rank_le ..) (by omega))

theorem afterSlot (h : i≠j) (F : Family k) (x : Exps k) :
    compressAt i j F x j=rank (slots i j F x) (x j) := by
  simp [compressAt,put,h.symm]

theorem card_compress (h : i≠j) (F : Family k) : (compress i j F).card=F.card := by
  apply card_image_of_injOn
  intro x hx y hy same
  have eq := (afterKey h F x).symm.trans ((congrArg (key i j) same).trans (afterKey h F y))
  apply key_ext eq
  have sx : x j∈slots i j F x := mem_slots.mpr ⟨x,hx,rfl,rfl⟩
  have sy : y j∈slots i j F y := mem_slots.mpr ⟨y,hy,rfl,rfl⟩
  have q := congrFun same j
  rw [afterSlot h,afterSlot h,slots_congr F eq] at q
  rw [slots_congr F eq] at sx
  exact rank_inj sx sy q

theorem in_compress (h : i≠j) {F : Family k} {x : Exps k} :
    x∈compress i j F ↔ x j<(slots i j F x).card := by
  classical
  constructor
  · intro mem; obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    rw [afterSlot h,slots_congr F (afterKey h F z)]
    exact rank_lt (mem_slots.mpr ⟨z,hz,rfl,rfl⟩)
  · intro lt
    let S := slots i j F x
    have rk : x j∈S.image (rank S) := by rw [ranks]; exact mem_range.mpr lt
    obtain ⟨a,ha,eq⟩ := mem_image.mp rk
    obtain ⟨z,hz,align,atj⟩ := mem_slots.mp ha
    refine mem_image.mpr ⟨z,hz,key_ext ((afterKey h F z).trans align) ?_⟩
    rw [afterSlot h,slots_congr F align,atj]; exact eq

private theorem bump_keys {x z : Exps k} (eq : key i j x=key i j z) (v : Fin k) :
    key i j (bump x v)=key i j (bump z v) := by
  funext l
  by_cases li : l=i
  · subst l; have tot := congrFun eq i; simp [key] at tot
    simp [key,bump]; omega
  by_cases lj : l=j
  · subst l; simp [key,li]
  · have orig := congrFun eq l; simp [key,li,lj] at orig
    simp [key,li,lj,bump,orig]

private theorem same_successor_key (h : i≠j) (x : Exps k) :
    key i j (bump x i)=key i j (bump x j) := by
  funext l; by_cases li : l=i <;> by_cases lj : l=j <;> simp [key,bump,li,lj,h,h.symm] <;> omega

private theorem old_fibre {F : Family k} (x : Exps k) (v : Fin k) (ne : j≠v) :
    slots i j F x ⊆ slots i j (upper F) (bump x v) := by
  intro a ha
  obtain ⟨z,hz,eq,atj⟩ := mem_slots.mp ha
  exact mem_slots.mpr ⟨bump z v,mem_upper.mpr ⟨z,hz,v,rfl⟩,bump_keys eq v,
    by simp [bump,ne,atj]⟩

private theorem grow_fibre (h : i≠j) {F : Family k} (x : Exps k)
    (nonempty : (slots i j F x).Nonempty) :
    (slots i j F x).card < (slots i j (upper F) (bump x j)).card := by
  let S := slots i j F x
  let m := S.max' nonempty
  have mm : m∈S := max'_mem _ nonempty
  obtain ⟨z,hz,eq,atj⟩ := mem_slots.mp mm
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · rw [←slots_congr (upper F) (same_successor_key h x)]
    exact old_fibre _ _ h.symm
  · intro same
    have outside : m+1∈slots i j (upper F) (bump x j) :=
      mem_slots.mpr ⟨bump z j,mem_upper.mpr ⟨z,hz,j,rfl⟩,bump_keys eq j,by simp [bump,atj]⟩
    rw [←same] at outside
    have cap : m+1≤m := le_max' _ _ outside
    omega

/-- The upper shadow of the compressed family is contained in the compression
of its actual upper shadow. In particular its cardinality cannot increase. -/
theorem upper_sub (h : i≠j) (F : Family k) :
    upper (compress i j F) ⊆ compress i j (upper F) := by
  intro y hy
  obtain ⟨x,hx,v,rfl⟩ := mem_upper.mp hy
  have bound := (in_compress h).mp hx
  apply (in_compress h).mpr
  by_cases eq : v=j
  · subst v
    have more := grow_fibre h x (Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) bound))
    simp [bump]; omega
  · have count := card_le_card (old_fibre (i:=i) x v (Ne.symm eq) (F:=F))
    simp [bump,Ne.symm eq]; omega

theorem upper_le (h : i≠j) (F : Family k) : (upper (compress i j F)).card≤(upper F).card := by
  simpa only [card_compress h] using card_le_card (upper_sub h F)

#print axioms upper_sub
#print axioms card_compress
end CoordinateCompression
