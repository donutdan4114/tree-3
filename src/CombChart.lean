import CombLevels
namespace CombChart
open TreeResearch FinalLines CombLevels
open TerminalAssembly (AtMostTwo)

def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | a::as => a+1+B*pack B as

theorem packInj {B : Nat} (xs ys : List Nat) (xb : ∀ d∈xs, d+1<B) (yb : ∀ d∈ys, d+1<B)
    (eq : pack B xs=pack B ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp [pack] at eq; omega
  | cons a xs ih =>
    cases ys with
    | nil => simp [pack] at eq
    | cons b ys =>
      have pos : 0<B := by have := xb a (by simp); omega
      have rem := congrArg (·%B) eq
      have quo := congrArg (·/B) eq
      simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (xb a (by simp)),
        Nat.mod_eq_of_lt (yb b (by simp))] at rem
      simp [pack,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (xb a (by simp)),Nat.div_eq_of_lt (yb b (by simp))] at quo
      exact List.cons.injEq .. |>.mpr ⟨by omega,ih ys (fun _ h => xb _ (List.mem_cons_of_mem _ h))
        (fun _ h => yb _ (List.mem_cons_of_mem _ h)) quo⟩

theorem packSmall {B : Nat} (xs : List Nat) (bounded : ∀ x∈xs,x+1<B) : pack B xs<B^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have head := bounded x (by simp)
    have lt := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have h := Nat.mul_le_mul_left B (show pack B xs+1≤B^xs.length from lt)
    simp only [List.length_cons,pack,Nat.pow_succ]
    rw [Nat.mul_succ] at h; rw [Nat.mul_comm (B^xs.length) B]; omega

def mask (j : Nat) (xs : List Nat) := xs.map (fun x => if j<x then 0 else x+1)
theorem maskSmall {j : Nat} {xs : List Nat} {d : Nat} (h : d∈mask j xs) : d≤j+1 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; split <;> omega

def Q (u j : Nat) := (j+3)^u
def label (j : Nat) (s : Word) := pack (j+3) (mask j (coords s))

theorem labelBound {u j : Nat} {s : Word} (h : forks s<u) : label j s<Q u j := by
  have lim := packSmall (B:=j+3) (mask j (coords s)) (fun _ hz => by have := maskSmall hz; omega)
  have len : (mask j (coords s)).length≤u := by simpa [mask,coords,forks] using h
  exact Nat.lt_of_lt_of_le lim (Nat.pow_le_pow_right (by omega) len)

theorem labelInj {s t : Word} {j : Nat} (eq : label j s=label j t) : mask j (coords s)=mask j (coords t) :=
  packInj _ _ (fun _ h => by have := maskSmall h; omega) (fun _ h => by have := maskSmall h; omega) eq

theorem maskReconstruct {j : Nat} {xs ys : List Nat}
    (same : mask j xs=mask j ys) (inc : CombReplay.fits (high j xs) (high j ys)) : CombReplay.fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mask,CombReplay.fits]
  | cons a xs ih =>
    cases ys with
    | nil => simp [mask] at same
    | cons b ys =>
      simp only [mask,List.map_cons,List.cons.injEq] at same
      by_cases ax : j<a <;> by_cases by_ : j<b
      · have h : a≤b ∧ CombReplay.fits (high j xs) (high j ys) := by simpa [high,ax,by_,CombReplay.fits] using inc
        exact ⟨h.1,ih same.2 h.2⟩
      · simp [ax,by_] at same
      · simp [ax,by_] at same
      · have h : CombReplay.fits (high j xs) (high j ys) := by simpa [high,ax,by_] using inc
        simp [ax,by_] at same
        exact ⟨by omega,ih same.2 h⟩

def tag (j : Nat) (s : Word) : NativeSheets.Tag :=
  match high j (coords s) with
  | a::b::_ => .sheet (label j s) a b
  | [a] => .line (label j s) a
  | [] => .line (label j s) 0

private theorem highShape {j : Nat} {xs ys : List Nat} (e : mask j xs=mask j ys) :
    (high j xs).length=(high j ys).length := by
  have eqn (vs : List Nat) : (high j vs).length=((mask j vs).filter (·==0)).length := by
    induction vs with
    | nil => simp [high,mask]
    | cons a bs ih =>
      by_cases h : j<a <;> simp [high,mask,h] at ih ⊢ <;> omega
  rw [eqn,eqn,e]

theorem tagOrder {j : Nat} {s t : Word} (thin : (high j (coords s)).length≤2)
    (thin' : (high j (coords t)).length≤2) (cmp : NativeSheets.below (tag j s) (tag j t)) : E (tree s) (tree t) := by
  have ls : label j s=label j t := by
    unfold tag at cmp; split at cmp <;> split at cmp <;> first | exact cmp.1 | contradiction
  have masks := labelInj ls
  have len := congrArg List.length masks
  simp [mask,coords] at len
  apply (coordOrder len).mpr (maskReconstruct masks ?_)
  have shape := highShape masks
  cases x : high j (coords s) with
  | nil =>
    have : high j (coords t)=[] := List.length_eq_zero_iff.mp (by simpa [x] using shape.symm)
    simp [x,this,CombReplay.fits]
  | cons a as_ =>
    cases y : high j (coords t) with
    | nil => simp [x,y] at shape
    | cons c cs =>
      cases as_ with
      | nil =>
        have z : cs=[] := by apply List.length_eq_zero_iff.mp; simpa [x,y] using shape.symm
        subst cs; simp only [tag,x,y,NativeSheets.below] at cmp
        simpa [x,y,CombReplay.fits] using cmp.2
      | cons b bs =>
        cases cs with
        | nil => simp [x,y] at shape
        | cons d ds =>
          have bz : bs=[] := by apply List.length_eq_zero_iff.mp; simpa [x] using thin
          have dz : ds=[] := by apply List.length_eq_zero_iff.mp; simpa [y] using thin'
          subst bs; subst ds
          simp only [tag,x,y,NativeSheets.below] at cmp
          simpa [CombReplay.fits] using cmp.2

theorem coordCost (s : Word) (x : Nat) (hx : x∈coords s) : x≤weight s := by
  have bound {n : Nat} {xs : List Nat} (h : n∈xs) : n≤xs.sum := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rcases List.mem_cons.mp h with rfl|gone
      · simp
      · have := ih gone; simp; omega
  have h := bound hx; simp [coords,weight] at *; omega

theorem tagCost (j : Nat) (s : Word) : NativeSheets.weight (tag j s)≤weight s := by
  have bound {x : Nat} (h : x∈high j (coords s)) : x≤weight s := coordCost s x (List.mem_filter.mp h).1
  unfold tag; split
  · rename_i a b tail eq
    exact Nat.max_le.mpr ⟨bound (by rw [eq]; simp),bound (by rw [eq]; simp)⟩
  · rename_i a eq; exact bound (x:=a) (by rw [eq]; simp)
  · exact Nat.zero_le _

theorem tagRoom {u j : Nat} {s : Word} (h : forks s<u) : NativeSheets.Within (Q u j) (Q u j) (tag j s) := by
  unfold tag; split <;> exact labelBound h

noncomputable def view (T : Tree 1) : Word := by
  classical exact if h : Full T then h.choose else ⟨0,[]⟩

theorem viewRep (h : Full T) : Represents T (view T) := by
  classical simpa [view,h] using h.choose_spec

theorem nativeEarly {u j : Nat} {xs : List (Tree 1)} {cut first : Tree 1}
    (big : 4096≤u) (clock : u≤j) (h : TreeLegal j (cut::xs))
    (small : AtMostTwo cut) (start : Full first) (fee : first.n≤u)
    (allowed : StandardTree.Permit Full xs) (unhit : ∀ x∈xs, ¬E first x) :
    j+1+xs.length≤CombReplay.tower (Q u j+Q u j+2) := by
  obtain ⟨s,cs,short⟩ := smallFull small
  have width (T) (ht : T∈xs) := firstCut (viewRep start) (viewRep (allowed T ht)) fee (unhit T ht)
  have thin (T) (ht : T∈xs) := atMostTwoHigh cs (viewRep (allowed T ht)) short h.1 (h.2.1 T ht)
  have room : j+3≤Q u j := by
    change j+3≤(j+3)^u
    have ov := Nat.pow_le_pow_right (by omega : 0<j+3) (by omega : 1≤u); simpa using ov
  have bound := NativeSheets.nativeHistory (fun T => tag j (view T)) h.2.2 (B:=Q u j) (a:=Q u j)
    (by omega) (by omega) (Nat.le_refl _) (l:=Q u j) (by omega)
    (by have := TowerResidues.grow (Q u j); omega)
    (fun _ ht => tagRoom (width _ ht)) (fun _ ht => by
      rw [(viewRep (allowed _ ht)).1]; exact tagCost ..)
    (fun x hx y hy cmp => comp (viewRep (allowed x hx)).2.1
      (comp (tagOrder (thin x hx) (thin y hy) cmp) (viewRep (allowed y hy)).2.2))
  exact bound

#print axioms nativeEarly
end CombChart
