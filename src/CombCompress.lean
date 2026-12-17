import CombReserve
namespace CombCompress
open TreeResearch CombLevels FinalLines CombChart CombLate

def diffDigit (j D x : Nat) := if j<x then 0 else x%D
def rems (j D : Nat) (s : Word) := (coords s).map (diffDigit j D)
def series (u j : Nat) (s : Word) := pack (8*u+2) (rems j (8*u) s)
def slot (u j : Nat) (s : Word) (i : Nat) := j/4+32*series u j s+i
def put (j D p x : Nat) := if j<x then p else x/D
def wordMap (f : Nat → Nat) (s : Word) : Word := ⟨f s.initial,s.runs.map f⟩
def code (u j : Nat) (s : Word) (i : Nat) := wordMap (put j (8*u) (slot u j s i)) s

theorem coordMap (f : Nat → Nat) (s : Word) : coords (wordMap f s)=(coords s).map f := rfl
theorem codeForks (u j : Nat) (s : Word) (i : Nat) : forks (code u j s i)=forks s := by simp [code,wordMap,forks]

private theorem remBound {u j : Nat} (big : 4096≤u) (s : Word) {a : Nat} (h : a∈rems j (8*u) s) : a+1<8*u+2 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  unfold diffDigit; split
  · omega
  · have := Nat.mod_lt x (by omega : 0<8*u); omega

theorem slotBound {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) (s : Word) (width : forks s<u)
    {i : Nat} (ii : i<32) : j/4≤slot u j s i ∧ slot u j s i≤j/3 := by
  have b := packSmall (rems j (8*u) s) (fun _ h => remBound big s h)
  have len : (rems j (8*u) s).length≤u := by simpa [rems,coords,forks] using width
  have exp := Nat.pow_le_pow_right (by omega : 0<8*u+2) len
  have room := (CombBudget.compressionRoom big late).1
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
  · have := (slotBound big late s width ii).2; omega
  · exact Nat.div_le_self ..

private theorem digitRange {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {x : Nat} (hx : x≤j) :
    x/(8*u)<j/4 := by
  have wide := (CombBudget.compressionRoom big late).2
  have h := Nat.mul_le_mul_left (x/(8*u)) (show 8≤8*u by omega)
  have prod := Nat.div_mul_le_self x (8*u)
  omega

private theorem sumPut {j D p : Nat} (xs : List Nat) :
    (xs.map (put j D p)).sum≤xs.length*(j/D)+(high j xs).length*p := by
  induction xs with
  | nil => simp [high]
  | cons x xs ih =>
    by_cases h : j<x
    · have lift := Nat.add_le_add_right ih p
      have enlarge := Nat.le_add_right (xs.length*(j/D)+(high j xs).length*p+p) (j/D)
      have out := Nat.le_trans lift enlarge
      simpa [put,high,h,Nat.succ_mul,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out
    · have le : x/D≤j/D := by
        cases D with
        | zero => simp
        | succ D => exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
      simp [put,high,h,Nat.succ_mul] at ih ⊢; omega

theorem codeSize {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {s : Word} (width : forks s<u)
    (thin : (high j (coords s)).length≤2) {i : Nat} (ii : i<32) : weight (code u j s i)≤j := by
  let p := slot u j s i
  have s1 := sumPut (j:=j) (D:=8*u) (p:=p) (coords s)
  have len : (coords s).length≤u := width
  have n1 := Nat.mul_le_mul_right (j/(8*u)) len
  have n2 := Nat.mul_le_mul_right p thin
  have n3 := Nat.div_mul_le_self j (8*u)
  rw [show j/(8*u)*(8*u)=8*(u*(j/(8*u))) by ac_rfl] at n3
  have clock := (CombBudget.compressionRoom big late).2
  have sl := (slotBound big late s width ii).2
  change p≤j/3 at sl
  have rule (v : Word) : weight v=1+(coords v).sum+2*forks v := by simp [weight,coords,Nat.add_assoc]
  rw [rule,codeForks,code,coordMap]
  change 1+(List.map (put j (8*u) p) (coords s)).sum+2*forks s≤j
  omega

private theorem decode {u j p : Nat} (big : 4096≤u) (late : 2^(u*u)<j) (pb : j/4≤p)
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
      · simp [put,xh,yh] at e; have := digitRange big late (by omega : y≤j); omega
      · simp [put,xh,yh] at e; have := digitRange big late (by omega : x≤j); omega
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
  change j/4≤p at ps
  have raw := congrArg coords eq
  change (coords s).map (put j (8*u) p)=(coords t).map (put j (8*u) q) at raw
  have mem : p∈(coords s).map (put j (8*u) p) := List.mem_map.mpr ⟨x,hx,by simp [put,highX]⟩
  rw [raw] at mem; obtain ⟨y,hy,r⟩ := List.mem_map.mp mem
  have equal : q=p := by
    by_cases large : j<y
    · simpa [put,large] using r
    · simp [put,large] at r; have := digitRange big late (by omega : y≤j); omega
  rw [equal] at raw
  have value : j/4+32*series u j t+k=j/4+32*series u j s+i := equal
  have keys : series u j t=series u j s := by omega
  have remEq := packInj _ _ (fun _ h => remBound big t h) (fun _ h => remBound big s h) keys
  exact ⟨congrArg (pack (j+3)) (decode big late ps _ _ raw remEq.symm),by omega⟩

/-- Each distinct external sheet of this history funds 32 distinct native
outsiders. Their two large runs store the same bounded code; both positions
can be recovered and every original fixed remainder is preserved. -/
theorem fund {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) {cut : Tree 1}
    {pre xs : List (Tree 1)} (h : TreeLegal j (cut::xs)) (small : TerminalAssembly.AtMostTwo cut)
    (allowed : StandardTree.Permit Full xs) (width : ∀ T∈xs, forks (view T)<u)
    (live : ∀ T∈xs, FinalReserve.Alive pre T) : 32*(used j xs).length≤GlobalExchange.peak j (CombReserve.Pool pre) := by
  classical
  let ids := used j xs
  obtain ⟨s,cs,low⟩ := smallFull small
  have pick (a : Nat) (ha : a∈ids) : ∃ t : Word, 3≤forks t ∧ forks t<u ∧ a=label j t ∧
      (∃ x∈coords t,j<x) ∧ (high j (coords t)).length≤2 ∧ FinalReserve.Alive pre (tree t) := by
    obtain ⟨T,ht,e⟩ := collection.mp ha
    obtain ⟨forks,eq,x,y,vs,large⟩ := occInfo e
    have m : x∈high j (coords (view T)) := by rw [large]; simp
    have large' := List.mem_filter.mp m
    have rep := viewRep (allowed T ht)
    exact ⟨_,forks,width _ ht,eq,⟨x,large'.1,of_decide_eq_true large'.2⟩,
      atMostTwoHigh cs rep low h.1 (h.2.1 T ht),FinalReserve.smallerAlive (live T ht) rep.2.2⟩
  let f (a : Nat) := if h : a∈ids then (pick a h).choose else ⟨0,[]⟩
  have form {a : Nat} (h : a∈ids) : 3≤forks (f a) ∧ forks (f a)<u ∧ a=label j (f a) ∧
      (∃ x∈coords (f a),j<x) ∧ (high j (coords (f a))).length≤2 ∧ FinalReserve.Alive pre (tree (f a)) := by
    simpa [f,h] using (pick a h).choose_spec
  let batch (a : Nat) := (List.range 32).map (code u j (f a))
  have ident {a b i k} (ha : a∈ids) (hb : b∈ids) (ia : i<32) (ib : k<32)
      (e : code u j (f a) i=code u j (f b) k) : a=b ∧ i=k := by
    obtain ⟨af,aw,al,ac,_,_⟩ := form ha; obtain ⟨bf,bw,bl,_,_,_⟩ := form hb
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
  apply CombReserve.count _ _ _ (nod ids (distinct _ _) (fun _ h => h))
  · intro z hz; obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨_,w,_,_,thin,_⟩ := form ha; exact codeSize big late w thin (List.mem_range.mp hi)
  · intro z hz; obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨out,w,_,_,_,alive⟩ := form ha
    exact ⟨by rw [codeForks]; exact out,FinalReserve.smallerAlive alive (codeEmb big late w (List.mem_range.mp hi))⟩

#print axioms fund
end CombCompress
