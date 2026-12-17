import TreeThree.Fixed

/-!
Adapted from Geir Barstein's CombReserve.lean and CombCompress.lean
(Apache 2.0). The reserve now uses an arbitrary fork threshold. To
handle an arbitrary number of long runs, the code stored in each such
run is at most twice the short-run quotient bound.
-/

namespace TreeThree.Funding
open TreeResearch CombLevels FinalLines
open GlobalExchange (peak peakSpec)
open FinalReserve (Alive smallerAlive)
open CombReserve (coordsInj ge clip clipForks clipSize clipEmb)
open CombChart (label mask pack packInj packSmall)
open CombCompress (diffDigit rems series put wordMap coordMap)

def Pool (r : Nat) (pre : List (Tree 1)) (X : Tree 1) :=
  TreeThree.Fixed.atLeast (r+1) X ∧ Alive pre X

private theorem sumLe {xs ys : List Nat} (h : CombReplay.fits xs ys) : xs.sum≤ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact Nat.add_le_add h.1 (ih h.2)

private theorem sumsEq {xs ys : List Nat} (h : CombReplay.fits xs ys) (e : ys.sum≤xs.sum) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [CombReplay.fits]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have xy := h.1; have tails := sumLe h.2
      simp only [List.sum_cons] at e
      exact List.cons.injEq .. |>.mpr ⟨by omega,ih h.2 (by omega)⟩

private theorem ordered {x y : Word} (ord : ge x y=true) (e : E (tree x) (tree y)) : x=y := by
  have f := forkMono e
  have desc := of_decide_eq_true ord
  have same : forks x=forks y := by omega
  have wb : weight y≤weight x := by omega
  apply coordsInj (sumsEq ((coordOrder same).mp e) ?_)
  dsimp [coords,weight] at *; omega

theorem count (r : Nat) (pre : List (Tree 1)) (j : Nat) (us : List Word) (uniq : us.Nodup)
    (fit : ∀ s∈us, weight s≤j) (allow : ∀ s∈us, r+1≤forks s ∧ Alive pre (tree s)) :
    us.length≤peak j (Pool r pre) := by
  let vs := us.mergeSort ge
  have perm : vs.Perm us := List.mergeSort_perm ..
  have sorted := List.sorted_mergeSort (le:=ge)
    (fun a b c x y => by simp [ge] at *; omega) (fun a b => by simp [ge]; omega) us
  have build {ts : List Word} (nd : ts.Nodup) (ord : ts.Pairwise (fun a b => ge a b=true))
      (small : ∀ x∈ts, weight x≤j) : TreeLegal j (ts.map tree) := by
    clear fit
    induction ts generalizing j with
    | nil => trivial
    | cons s ts ih =>
      obtain ⟨d,nd⟩ := List.pairwise_cons.mp nd
      obtain ⟨o,so⟩ := List.pairwise_cons.mp ord
      refine ⟨by rw [cost]; exact small s (by simp),?_,ih (j+1) nd so (fun z hz =>
        Nat.le_trans (small z (List.mem_cons_of_mem _ hz)) (by omega))⟩
      intro T ht e; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact d z hz (ordered (o z hz) e)
  have legal := build (perm.nodup_iff.mpr uniq) sorted (fun z hz => fit z (perm.mem_iff.mp hz))
  have bound := (peakSpec j (Pool r pre)).2 _ legal (by
    intro T ht; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have p := allow z (perm.mem_iff.mp hz); exact ⟨⟨z,canonical z,p.1⟩,p.2⟩)
  simpa only [List.length_map,perm.length_eq] using bound

/-- Fix the fork count of the oversized later survivor. Large j relative to the
first fork cap supplies enough pruneable unary positions without deleting a fork. -/
theorem sizeFund {r : Nat} {pre : List (Tree 1)} {s : Word} {u j : Nat} (width : forks s<u) (out : r+1≤forks s)
    (live : Alive pre (tree s)) (huge : j<weight s) : j-2*u≤peak j (Pool r pre) := by
  let n := j-2*u
  have fits (i : Nat) (hi : i<n) : i≤(coords s).sum := by
    dsimp [n] at hi; dsimp [coords,weight] at *; omega
  let zs := (List.range n).map (clip s)
  have nod : zs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt eq
    have lim : i<n := by simpa [zs] using hi
    have lim' : k<n := by simpa [zs] using hk
    change ((List.range n).map _)[i]=((List.range n).map _)[k] at eq
    simp only [List.getElem_map,List.getElem_range] at eq
    have h := congrArg weight eq; rw [clipSize (fits i lim),clipSize (fits k lim')] at h; omega
  have q := count r pre j zs nod (by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have lim := List.mem_range.mp hi
    rw [clipSize (fits i lim)]; dsimp [n] at lim; omega) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨clipForks s i ▸ out,smallerAlive live (clipEmb s i)⟩)
  simpa [zs,n] using q

/-- The code space for a 32-element batch per remainder vector fits
within a single quotient interval, even after rounding down. -/
theorem room {u j : Nat} (big : 4096 ≤ u) (late : 2^(u*u) < j) :
    32 * (8*u+2)^u ≤ j / (8*u) := by
  have lin := CombBudget.linear u big
  have cap := Nat.pow_le_pow_left (by omega : 8*u+2 ≤ 2^(u/16)) u
  rw [← Nat.pow_mul] at cap
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 32 cap)
    (by omega : 8*u ≤ 2^(u/16))
  have exp : 5 + u/16*u + u/16 ≤ u*u := by
    have gap := Nat.mul_le_mul_right u (by omega : u/16+1 ≤ u)
    rw [Nat.add_mul,Nat.one_mul] at gap
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*u)).mpr
  apply Nat.le_trans bound
  rw [show 32 = 2^5 by rfl, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) exp) (Nat.le_of_lt late)

def slot (u j : Nat) (s : Word) (i : Nat) :=
  j/(8*u) + 1 + 32*series u j s + i

def code (u j : Nat) (s : Word) (i : Nat) :=
  wordMap (put j (8*u) (slot u j s i)) s

theorem codeForks (u j : Nat) (s : Word) (i : Nat) : forks (code u j s i)=forks s := by simp [code,wordMap,forks]

private theorem remBound {u j : Nat} (big : 4096≤u) (s : Word) {a : Nat} (h : a∈rems j (8*u) s) : a+1<8*u+2 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  unfold diffDigit; split
  · omega
  · have := Nat.mod_lt x (by omega : 0<8*u); omega

theorem slotBound {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) (s : Word) (width : forks s<u)
    {i : Nat} (ii : i<32) : j/(8*u)<slot u j s i ∧ slot u j s i≤2*(j/(8*u)) := by
  have b := packSmall (rems j (8*u) s) (fun _ h => remBound big s h)
  have len : (rems j (8*u) s).length≤u := by simpa [rems,coords,forks] using width
  have exp := Nat.pow_le_pow_right (by omega : 0<8*u+2) len
  have space := room big late
  dsimp [slot,series]; omega

private theorem fitsMap (f : Nat → Nat) (h : ∀ n,f n≤n) (xs : List Nat) : CombReplay.fits (xs.map f) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h _,ih⟩

theorem codeEmb {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {s : Word} (width : forks s<u)
    {i : Nat} (ii : i<32) : E (tree (code u j s i)) (tree s) := by
  apply (coordOrder (s:=code u j s i) (t:=s) (codeForks ..)).mpr
  change CombReplay.fits ((coords s).map (put j (8*u) (slot u j s i))) (coords s)
  apply fitsMap
  intro x; unfold put; split
  · have sl := (slotBound big late s width ii).2
    have ub := Nat.mul_le_mul_right (j/(8*u)) (by omega : 2 ≤ 8*u)
    rw [Nat.mul_comm (8*u)] at ub
    have total := Nat.div_mul_le_self j (8*u)
    omega
  · exact Nat.div_le_self ..


private theorem digitRange {u j : Nat} (big : 4096 ≤ u) {x : Nat} (hx : x ≤ j) :
    x/(8*u) ≤ j/(8*u) :=
  (Nat.le_div_iff_mul_le (by omega : 0 < 8*u)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) hx)

private theorem sumPut {u j p : Nat} (big : 4096 ≤ u) (ps : j/(8*u) < p)
    (xs : List Nat) : (xs.map (put j (8*u) p)).sum ≤ xs.length*p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small : put j (8*u) p x ≤ p := by
      unfold put
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (digitRange big (by omega : x ≤ j)) (Nat.le_of_lt ps)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length p,Nat.add_comm _ p]
    exact Nat.add_le_add small ih

theorem codeSize {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {s : Word}
    (width : forks s<u) {i : Nat} (ii : i<32) : weight (code u j s i)≤j := by
  have sl := slotBound big late s width ii
  have len : (coords s).length ≤ u := width
  have total := Nat.le_trans (sumPut big sl.1 (coords s)) (Nat.mul_le_mul len sl.2)
  have lim := Nat.div_mul_le_self j (8*u)
  rw [show j/(8*u)*(8*u) = 4*(u*(2*(j/(8*u)))) by
    rw [show (8 : Nat) = 4*2 by rfl]; ac_rfl] at lim
  have clock := (CombBudget.compressionRoom big late).2
  have rule (v : Word) : weight v=1+(coords v).sum+2*forks v := by
    simp [weight,coords,Nat.add_assoc]
  rw [rule,codeForks,code,coordMap]
  omega

private theorem decode {u j p : Nat} (big : 4096≤u) (pb : j/(8*u)<p)
    (xs : List Nat) (ys : List Nat) (eq : xs.map (put j (8*u) p)=ys.map (put j (8*u) p))
    (digits : xs.map (diffDigit j (8*u))=ys.map (diffDigit j (8*u))) : mask j xs=mask j ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mask]
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq digits; simp only [mask,List.map_cons,List.cons.injEq]
      refine ⟨?_,ih ys eq.2 digits.2⟩
      have e := eq.1; have r := digits.1
      by_cases xh : j<x <;> by_cases yh : j<y
      · simp [xh,yh]
      · simp [put,xh,yh] at e; have := digitRange big (by omega : y≤j); omega
      · simp [put,xh,yh] at e; have := digitRange big (by omega : x≤j); omega
      · simp [put,xh,yh] at e; simp [diffDigit,xh,yh] at r
        have xx := Nat.mod_add_div x (8*u); have yy := Nat.mod_add_div y (8*u)
        rw [e,r] at xx; simp [xh,yh]; omega

theorem distinguish {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {s t : Word}
    (ws : forks s<u) (active : ∃ x∈coords s, j<x)
    {i k : Nat} (is_ : i<32) (it_ : k<32) (eq : code u j s i=code u j t k) :
    label j s=label j t ∧ i=k := by
  obtain ⟨x,hx,highX⟩ := active
  let p := slot u j s i
  let q := slot u j t k
  have ps := (slotBound big late s ws is_).1
  change j/(8*u)<p at ps
  have raw := congrArg coords eq
  change (coords s).map (put j (8*u) p)=(coords t).map (put j (8*u) q) at raw
  have mem : p∈(coords s).map (put j (8*u) p) := List.mem_map.mpr ⟨x,hx,by simp [put,highX]⟩
  rw [raw] at mem; obtain ⟨y,hy,r⟩ := List.mem_map.mp mem
  have equal : q=p := by
    by_cases large : j<y
    · simpa [put,large] using r
    · simp [put,large] at r; have := digitRange big (by omega : y≤j); omega
  rw [equal] at raw
  have value : j/(8*u)+1+32*series u j t+k=j/(8*u)+1+32*series u j s+i := equal
  have keys : series u j t=series u j s := by omega
  have remEq := packInj _ _ (fun _ h => remBound big t h) (fun _ h => remBound big s h) keys
  exact ⟨congrArg (pack (j+3)) (decode big ps _ _ raw remEq.symm),by omega⟩


/-- A distinct label with an active run contributes 32 distinct survivors.
There is no bound on the number of active runs apart from the width bound. -/
theorem fund {r u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j)
    {pre : List (Tree 1)} (ids : List Nat) (distinct : ids.Nodup)
    (pick : ∀ a∈ids, ∃ t : Word, r+1≤forks t ∧ forks t<u ∧ a=label j t ∧
      (∃ x∈coords t,j<x) ∧ Alive pre (tree t)) :
    32*ids.length ≤ peak j (Pool r pre) := by
  classical
  let f (a : Nat) := if h : a∈ids then (pick a h).choose else ⟨0,[]⟩
  have form {a : Nat} (h : a∈ids) : r+1≤forks (f a) ∧ forks (f a)<u ∧ a=label j (f a) ∧
      (∃ x∈coords (f a),j<x) ∧ FinalReserve.Alive pre (tree (f a)) := by
    simpa [f,h] using (pick a h).choose_spec
  let batch (a : Nat) := (List.range 32).map (code u j (f a))
  have ident {a b i k} (ha : a∈ids) (hb : b∈ids) (ia : i<32) (ib : k<32)
      (e : code u j (f a) i=code u j (f b) k) : a=b ∧ i=k := by
    obtain ⟨af,aw,al,ac,_⟩ := form ha; obtain ⟨bf,bw,bl,_,_⟩ := form hb
    obtain ⟨k,h⟩ := distinguish big late aw ac ia ib e; exact ⟨al.trans (k.trans bl.symm),h⟩
  have len (ls : List Nat) : (ls.flatMap batch).length=32*ls.length := by
    induction ls with
    | nil => rfl
    | cons a ls ih => simp [List.flatMap_cons,batch] at ih ⊢; rw [ih,Nat.mul_succ,Nat.add_comm]
  have nod (ls : List Nat) (distinct : ls.Nodup) (inc : ∀ a∈ls, a∈ids) : (ls.flatMap batch).Nodup := by
    induction ls with
    | nil => exact .nil
    | cons a ls ih =>
      obtain ⟨apart,nd⟩ := List.pairwise_cons.mp distinct
      have ha := inc a (by simp)
      apply List.pairwise_append.mpr
      refine ⟨?_,ih nd (fun z hz => inc z (List.mem_cons_of_mem _ hz)),?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i k hi hk lt e
        change ((List.range 32).map _)[i]=((List.range 32).map _)[k] at e
        have ib : i<32 := by simpa [batch] using hi
        have kb : k<32 := by simpa [batch] using hk
        simp only [List.getElem_map,List.getElem_range] at e
        exact Nat.ne_of_lt lt (ident ha ha ib kb e).2
      · intro v hv z hz eq
        obtain ⟨i,ib,hv⟩ := List.mem_map.mp hv
        obtain ⟨b,bh,bz⟩ := List.mem_flatMap.mp hz
        obtain ⟨k,kb,hz⟩ := List.mem_map.mp bz
        exact apart b bh (ident ha (inc b (List.mem_cons_of_mem _ bh))
          (List.mem_range.mp ib) (List.mem_range.mp kb) (hv.trans (eq.trans hz.symm))).1
  rw [←len ids]
  apply count r _ _ _ (nod ids distinct (fun _ h => h))
  · intro z hz; obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨_,w,_,_,_⟩ := form ha; exact codeSize big late w (List.mem_range.mp hi)
  · intro z hz; obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨out,w,_,_,alive⟩ := form ha
    exact ⟨by rw [codeForks]; exact out,FinalReserve.smallerAlive alive (codeEmb big late w (List.mem_range.mp hi))⟩

#print axioms sizeFund
#print axioms fund
end TreeThree.Funding
