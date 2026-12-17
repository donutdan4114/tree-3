import GlobalExchange
import SheetBudget
namespace NativeSheets
open TreeResearch

inductive Tag where
  | line (id rank : Nat)
  | sheet (id row col : Nat)
  deriving DecidableEq

def below : Tag → Tag → Prop
  | .line i r,.line j s => i=j ∧ r≤s
  | .sheet i r c,.sheet j s d => i=j ∧ r≤s ∧ c≤d
  | _,_ => False

def weight : Tag → Nat
  | .line _ r => r
  | .sheet _ r c => max r c

def Within (k l : Nat) : Tag → Prop
  | .line i _ => i<l
  | .sheet i _ _ => i<k

abbrev Play := Legal below weight
private theorem filteredLengths (f : α → Bool) (xs : List α) :
    (xs.filter f).length+(xs.filter (fun x => !(f x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.filter_cons,h] <;> omega

private theorem pairwiseBad {t : Nat} {xs : List Tag} (h : Play t xs) :
    xs.Pairwise (fun a b => ¬below a b) := by
  induction xs generalizing t with
  | nil => exact .nil
  | cons x xs ih => exact List.pairwise_cons.mpr ⟨h.2.1,ih h.2.2⟩

private def onLine (i : Nat) : Tag → Bool
  | .line j _ => decide (i=j)
  | _ => false

private theorem countLine {i n : Nat} {xs : List Tag} (bad : xs.Pairwise (fun a b => ¬below a b))
    (all : ∀ x∈xs, ∃ r, x=Tag.line i r ∧ r<n) : xs.length≤n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨r,rfl,small⟩ := all x (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp bad
    have short := ih tail (n:=r) (by
      intro z hz
      obtain ⟨s,rfl,_⟩ := all z (List.mem_cons_of_mem _ hz)
      have := first _ hz
      simp [below] at this
      exact ⟨s,rfl,this⟩)
    simp; omega

private def skipId (used i : Nat) := if i<used then i else i-1
private theorem skipInj {used i j : Nat} (a : i≠used) (b : j≠used) (e : skipId used i=skipId used j) :
    i=j := by unfold skipId at e; split at e <;> split at e <;> omega

private def shrinkLine (used : Nat) : Tag → Tag
  | .line i r => .line (skipId used i) r
  | s => s

private theorem transferOn {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {a : α → Nat} {b : β → Nat} {t : Nat} {xs : List α} (f : α → β) (h : Legal R a t xs)
    (ref : ∀ x∈xs, ∀ y∈xs, S (f x) (f y) → R x y) (fit : ∀ x∈xs, b (f x)≤a x) :
    Legal S b t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Nat.le_trans (fit _ (by simp)) h.1,?_,ih h.2.2 ?_ ?_⟩
    · intro z hz cmp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact h.2.1 y hy (ref x (by simp) y (List.mem_cons_of_mem _ hy) cmp)
    · intro a ha b hb; exact ref _ (List.mem_cons_of_mem x ha) _ (List.mem_cons_of_mem x hb)
    · intro a ha; exact fit _ (List.mem_cons_of_mem x ha)

theorem lineBound (l t : Nat) (xs : List Tag) (play : Play t xs)
    (cover : ∀ x∈xs, Within 0 l x) : t+xs.length+1≤(t+1)*2^l := by
  induction l generalizing t xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have h := cover x (by simp); cases x <;> simp [Within] at h
  | succ l ih =>
    cases xs with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    | cons x xs =>
      have head := cover x (by simp)
      cases x with
      | sheet => contradiction
      | line i r =>
        change i<l+1 at head
        let keep (a : Tag) := !(onLine i a)
        let ys := xs.filter keep
        let zs := xs.filter (fun x => !(keep x))
        have prop (x : Tag) (h : x∈ys) : ∃ j s, x=.line j s ∧ j≠i ∧ j<l+1 := by
          obtain ⟨hz,take⟩ := List.mem_filter.mp h
          have good := cover x (List.mem_cons_of_mem _ hz)
          cases x with
          | sheet => contradiction
          | line j s =>
            exact ⟨j,s,rfl,fun eq => by simp [keep,onLine,eq] at take,good⟩
        have num : zs.length≤r := countLine (i:=i)
          (List.Pairwise.filter _ (pairwiseBad play.2.2)) (by
            intro x hx
            obtain ⟨mem,use⟩ := List.mem_filter.mp hx
            have cut := play.2.1 x mem
            cases x with
            | sheet => simp [keep,onLine] at use
            | line j s =>
              have eq : i=j := by simpa [keep,onLine] using use
              subst j; exact ⟨_,rfl,by simpa [below] using cut⟩)
        let w := t+1+zs.length
        have part : Play w ys := DecimalExchange.insidePlay _ _ keep play.2.2
        have go := transferOn (S:=below) (b:=weight) (shrinkLine i) part (by
          intro x hx y hy
          obtain ⟨j,s,rfl,ji,_⟩ := prop x hx
          obtain ⟨k,z,rfl,ki,_⟩ := prop y hy
          rintro ⟨eq,le⟩; exact ⟨skipInj ji ki eq,le⟩) (by intro x _; cases x <;> exact Nat.le_refl _)
        have lower := ih w (ys.map (shrinkLine i)) go (by
          intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
          obtain ⟨j,s,rfl,ji,lim⟩ := prop a ha
          change skipId i j<l
          unfold skipId; split <;> omega)
        have len : ys.length+zs.length=xs.length := filteredLengths keep xs
        have cost : r≤t := play.1
        have tt : w+1≤(t+1)*2 := by dsimp [w]; omega
        have bound := Nat.mul_le_mul_right (2^l) tt
        simp only [List.length_map] at lower
        rw [Nat.pow_succ,←Nat.mul_assoc,show (t+1)*2^l*2=(t+1)*2*2^l by ac_rfl]
        dsimp [w] at lower bound
        simp only [List.length_cons]; omega

private def cut (l used a : Nat) : Tag → Tag
  | .line i r => .line i r
  | .sheet i r c =>
    if i=used then
      if r<a then .line (l+r) c else .line (l+a+c) r
    else .sheet (skipId used i) r c

private theorem cutCost (l used a : Nat) (x : Tag) : weight (cut l used a x)≤weight x := by
  cases x with
  | line => exact Nat.le_refl _
  | sheet j r c =>
    simp only [cut]; split
    · split
      · exact Nat.le_max_right ..
      · exact Nat.le_max_left ..
    · exact Nat.le_refl _

private theorem cutSpace {k l used a b : Nat} (idOk : used<k+1) (x : Tag)
    (space : Within (k+1) l x) (survives : ¬below (.sheet used a b) x) :
    Within k (l+a+b) (cut l used a x) := by
  cases x with
  | line j r => change j<l at space; change j<l+a+b; omega
  | sheet j r c =>
    change j<k+1 at space
    by_cases e : j=used
    · subst j; simp [below] at survives
      by_cases ra : r<a
      · simp [cut,ra,Within]; omega
      · have := survives (by omega); simp [cut,ra,Within]; omega
    · simp only [cut,if_neg e,Within,skipId]; split <;> omega

private theorem cutReflect {k l used a : Nat} (x y : Tag)
    (sx : Within (k+1) l x) (sy : Within (k+1) l y)
    (cmp : below (cut l used a x) (cut l used a y)) : below x y := by
  cases x with
  | line i r =>
    cases y with
    | line => exact cmp
    | sheet j s d =>
      change i<l at sx
      by_cases e : j=used <;> by_cases sa : s<a <;>
        simp [cut,below,e,sa] at cmp ⊢ <;> omega
  | sheet i r c =>
    cases y with
    | line j s =>
      change j<l at sy
      by_cases e : i=used <;> by_cases ra : r<a <;>
        simp [cut,below,e,ra] at cmp ⊢ <;> omega
    | sheet j s d =>
      by_cases ie : i=used <;> by_cases je : j=used
      · subst i; subst j
        by_cases ra : r<a <;> by_cases sa : s<a <;>
          simp [cut,below,ra,sa] at cmp ⊢ <;> omega
      · by_cases ra : r<a <;> simp [cut,below,ie,je,ra] at cmp
      · by_cases sa : s<a <;> simp [cut,below,ie,je,sa] at cmp
      · simp only [cut,if_neg ie,if_neg je,below] at cmp
        exact ⟨skipInj ie je cmp.1,cmp.2⟩

private theorem interval {B t l : Nat} (pos : 1≤t) (big : 128≤B)
    (slots : l≤2*B+2*B*(t+1)) : (t+1)*2^l ≤ 2^(8*B*t) := by
  have pow (i : Nat) : i+1≤2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have bt := Nat.mul_le_mul_left B pos
  have tb := Nat.mul_le_mul_right t (by omega : 1≤B)
  simp only [Nat.one_mul,Nat.mul_one] at bt tb
  have log : t+l≤8*B*t := by
    simp only [Nat.mul_succ,Nat.mul_assoc] at slots ⊢
    omega
  calc (t+1)*2^l ≤ 2^t*2^l := Nat.mul_le_mul_right _ (pow t)
       _ = 2^(t+l) := (Nat.pow_add ..).symm
       _ ≤ 2^(8*B*t) := Nat.pow_le_pow_right (by decide) log

private def firstSheet (xs : List Tag) :
    ∃ pre tail, xs=pre++tail ∧ (∀ x∈pre, ∃ i r,x=.line i r) ∧
    (tail=[] ∨ ∃ i r c rest, tail=.sheet i r c::rest) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons x xs ih =>
    cases x with
    | sheet i r c => exact ⟨[],_,rfl,by simp,Or.inr ⟨i,r,c,xs,rfl⟩⟩
    | line i r =>
      obtain ⟨pre,tail,rfl,h,kind⟩ := ih
      exact ⟨.line i r::pre,tail,rfl,by
        intro x hx; rcases List.mem_cons.mp hx with rfl|mem
        · exact ⟨i,r,rfl⟩
        · exact h x mem,kind⟩

private theorem monoIter (A n : Nat) {x y : Nat} (le : x≤y) :
    SheetBudget.iterateIntervals A n x≤SheetBudget.iterateIntervals A n y := by
  induction n generalizing x y with
  | zero => exact le
  | succ n ih => exact ih (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left A le))

theorem sheetBudget (k : Nat) {B t l used : Nat} {xs : List Tag}
    (big : 128≤B) (pos : 1≤t) (count : k+used≤B) (slots : l≤2*B+2*used*(t+1))
    (play : Play t xs) (cover : ∀ x∈xs, Within k l x) :
    t+xs.length≤SheetBudget.iterateIntervals (8*B) (k+1) t := by
  have sBound : l≤2*B+2*B*(t+1) := by
    have := Nat.mul_le_mul_right (t+1) (Nat.mul_le_mul_left 2 (by omega : used≤B)); omega
  induction k generalizing t l used xs with
  | zero =>
    have h := lineBound l t xs play cover
    have hi := interval pos big sBound
    change t+xs.length≤2^(8*B*t)
    omega
  | succ k ih =>
    obtain ⟨pre,tail,rfl,lines,kind⟩ := firstSheet xs
    obtain ⟨start,after,_⟩ := GlobalExchange.splitLegal play
    let v := t+pre.length
    have lin := lineBound l t pre start (by
      intro x hx
      obtain ⟨i,r,rfl⟩ := lines x hx
      exact cover _ (List.mem_append_left _ hx))
    have before : v+1≤2^(8*B*t) := Nat.le_trans lin (interval pos big sBound)
    have compare : ∀ z≤2^(8*B*t), SheetBudget.iterateIntervals (8*B) (k+1) z≤
        SheetBudget.iterateIntervals (8*B) (k+2) t := fun _ h => monoIter _ _ h
    rcases kind with rfl|⟨id,a,b,rest,rfl⟩
    · have fixed (n z : Nat) : z≤SheetBudget.iterateIntervals (8*B) n z := by
        induction n generalizing z with
        | zero => exact Nat.le_refl _
        | succ n sub =>
          apply Nat.le_trans _ (sub _)
          have power (j : Nat) : j≤2^j := by
            induction j with
            | zero => decide
            | succ j hj => rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
          apply Nat.le_trans _ (power _)
          have := Nat.mul_le_mul_right z (by omega : 1≤8*B)
          simpa using this
      simpa [v] using Nat.le_trans (fixed (k+1) v) (compare v (by omega))
    · have idBound : id<k+1 := cover (.sheet id a b) (List.mem_append_right _ (by simp))
      have fee : max a b≤v := after.1
      let mapped := rest.map (cut l id a)
      have room (z : Tag) (hz : z∈rest) := cover z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      have use : Play (v+1) mapped := transferOn _ after.2.2
        (fun x hx y hy => cutReflect x y (room x hx) (room y hy))
        (fun z _ => cutCost ..)
      have near : ∀ z∈mapped, Within k (l+a+b) z := by
        intro z hz; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        exact cutSpace idBound j (room j hj) (after.2.1 j hj)
      have newSlots : l+a+b≤2*B+2*(used+1)*((v+1)+1) := by
        have old := Nat.mul_le_mul_left (2*used) (show t+1≤v+1+1 by dsimp [v]; omega)
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
        omega
      have bound := ih (used:=used+1) (t:=v+1) (l:=l+a+b) (xs:=mapped)
             (by omega) (by omega) newSlots use near (by
               have d := Nat.mul_le_mul_right (v+1+1) (Nat.mul_le_mul_left 2 (by omega : used+1≤B))
               omega)
      have endb := Nat.le_trans bound (compare _ before)
      simpa [mapped,v,List.length_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using endb

/-- Derived from the given native bad history and its supplied cover. Giving a point
one rank-zero line suffices. Ranks and both sheet coordinates must fit native weight. -/
theorem nativeHistory {q B k l j a : Nat} {xs : List (Tree q)} (tag : Tree q → Tag)
    (h : TreeLegal (j+1) xs) (big : 128≤B) (clock : j+1≤B) (sheets : k≤B)
    (groups : l≤2*B) (tower : B≤CombReplay.tower a)
    (cover : ∀ x∈xs, Within k l (tag x))
    (rank : ∀ x∈xs, weight (tag x)≤x.n)
    (order : ∀ x∈xs, ∀ y∈xs, below (tag x) (tag y) → Nonempty (Embedding x y)) :
    j+1+xs.length≤CombReplay.tower (a+k+2) := by
  have hp := transferOn tag h order rank
  have y := sheetBudget k (used:=0) big (by omega) (by omega) (by simpa using groups) hp
    (by intro _ hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact cover _ hs)
  simpa using Nat.le_trans y (SheetBudget.charging big clock tower k)
#print axioms nativeHistory
end NativeSheets
