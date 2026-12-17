import CombEarly
namespace CombLate
open TreeResearch FinalLines CombLevels
open CombChart (label Q view viewRep)
open ControlledTriple (Triple below degree)
open NativeSheets (Tag)

def padded (s : Word) : Triple := (s.initial,s.runs[0]?.getD 0,s.runs[1]?.getD 0)

theorem padCut {s : Word} (low : forks s≤2) : E (tree s) (tree (double (padded s))) ∧ degree (padded s)≤weight s := by
  rcases s with ⟨a,rs⟩
  cases rs with
  | nil =>
    constructor
    · apply subRuns; apply NativeWQO.Sub.take (Nat.le_refl _); exact NativeWQO.nilSub _
    · simp [degree,padded,weight,forks] <;> omega
  | cons b bs =>
    cases bs with
    | nil =>
      constructor
      · apply subRuns; apply NativeWQO.Sub.take (Nat.le_refl _); apply NativeWQO.Sub.take (Nat.le_refl _)
        exact NativeWQO.nilSub _
      · simp [degree,padded,weight,forks]; omega
    | cons c cs =>
      cases cs with
      | cons => simp [forks] at low
      | nil =>
        constructor
        · exact ⟨NativeEndgame.idEmb _⟩
        · simp [degree,padded,weight,forks]; omega

def strips (p t : Triple) : Tag :=
  if t.1<p.1 then .sheet t.1 t.2.1 t.2.2
  else if t.2.1<p.2.1 then .sheet (p.1+t.2.1) t.1 t.2.2
  else .sheet (p.1+p.2.1+t.2.2) t.1 t.2.1

theorem stripSpec {p t : Triple} (avoid : ¬below p t) :
    ∃ i x y, strips p t=.sheet i x y ∧ i<degree p ∧ max x y≤degree t := by
  dsimp [below,OrdinaryQuadrant.below] at avoid
  unfold strips; (repeat' split) <;>
    refine ⟨_,_,_,rfl,?_,?_⟩ <;> simp [degree] <;> omega

theorem stripsOrder {p t v : Triple} (cmp : NativeSheets.below (strips p t) (strips p v)) : below t v := by
  simp only [strips] at cmp
  (repeat' split at cmp) <;> simp only [NativeSheets.below] at cmp <;> dsimp [below,OrdinaryQuadrant.below] <;> omega

inductive Zone | path (r : Nat) | fork (a b : Nat) | two (t : Triple) | big
def zone (s : Word) : Zone :=
  match s.runs with
  | [] => .path s.initial
  | [b] => .fork s.initial b
  | [b,c] => .two (s.initial,b,c)
  | _ => .big

theorem zones (s : Word) :
    match zone s with
    | .path a => s=single (.path a)
    | .fork a b => s=single (.fork a b)
    | .two t => s=double t
    | .big => 3≤forks s := by
  rcases s with ⟨a,rs⟩
  cases rs with
  | nil => rfl
  | cons b bs =>
    cases bs with
    | nil => rfl
    | cons c cs => cases cs with
      | nil => rfl
      | cons => simp [zone,forks]

def selected (j : Nat) (s : Word) : Option Nat :=
  match zone s, CombChart.tag j s with
  | .big,.sheet i _ _ => some i
  | _,_ => none

def collect [DecidableEq α] (f : β → Option α) : List β → List α
  | [] => []
  | x::xs =>
    let ls := collect f xs
    match f x with
    | none => ls
    | some a => if a∈ls then ls else a::ls

theorem collection [DecidableEq α] {f : β → Option α} {xs : List β} {i : α} :
    i∈collect f xs ↔ ∃ x∈xs, f x=some i := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    cases head : f x with
    | none =>
      rw [collect,head]; change i∈collect f xs ↔ _; rw [ih]; constructor
      · rintro ⟨y,hy,e⟩; exact ⟨y,List.mem_cons_of_mem _ hy,e⟩
      · rintro ⟨y,hy,e⟩; rcases List.mem_cons.mp hy with rfl|tail
        · rw [head] at e; contradiction
        · exact ⟨y,tail,e⟩
    | some a =>
      simp only [collect,head]
      by_cases contains : a∈collect f xs
      · rw [if_pos contains,ih]; constructor
        · rintro ⟨y,h,eq⟩; exact ⟨y,List.mem_cons_of_mem _ h,eq⟩
        · rintro ⟨y,hy,eq⟩; rcases List.mem_cons.mp hy with rfl|inT
          · rw [head] at eq; cases eq; exact ih.mp contains
          · exact ⟨y,inT,eq⟩
      · rw [if_neg contains,List.mem_cons,ih]; constructor
        · rintro (rfl|⟨y,m,eq⟩)
          · exact ⟨x,by simp,head⟩
          · exact ⟨y,List.mem_cons_of_mem _ m,eq⟩
        · rintro ⟨y,hy,eq⟩; rcases List.mem_cons.mp hy with rfl|inT
          · rw [head] at eq; exact Or.inl (Option.some.inj eq).symm
          · exact Or.inr ⟨y,inT,eq⟩

theorem distinct [DecidableEq α] (f : β → Option α) (xs : List β) : (collect f xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [collect]; split
    · exact ih
    · split <;> simp_all

theorem lengthCover [DecidableEq α] {ls : List α} (h : ls.Nodup) (all : List α) (inc : ∀ x∈ls, x∈all) : ls.length≤all.length := by
  induction ls generalizing all with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨distinct,tail⟩ := List.pairwise_cons.mp h
    have yes := inc x (by simp)
    have a := ih tail (all.erase x) (fun a ha => (List.mem_erase_of_ne (Ne.symm (distinct a ha))).mpr (inc a (List.mem_cons_of_mem _ ha)))
    rw [List.length_erase_of_mem yes] at a
    have := List.length_pos_of_mem yes; simp; omega

noncomputable def used (j : Nat) (xs : List (Tree 1)) := collect (fun T => selected j (view T)) xs

def lateTag (j : Nat) (p : Triple) (ids : List Nat) (s : Word) : Tag :=
  match zone s with
  | .path a => .line 0 a
  | .fork a b => .sheet j a b
  | .two t => strips p t
  | .big =>
    match CombChart.tag j s with
    | .sheet i a b => .sheet (j+1+ids.idxOf i) a b
    | .line i r => .line (1+i) r

structure Site (cut : Word) (j : Nat) (s : Word) : Prop where
  small : forks cut≤2
  cap : weight cut≤j
  survives : ¬E (tree cut) (tree s)

private theorem stripInfo {s t : Word} {j : Nat} (h : Site s j t) {v : Triple} (eq : zone t=.two v) :
    ∃ i x y, strips (padded s) v=.sheet i x y ∧ i<j ∧ max x y≤degree v := by
  have rep := zones t; rw [eq] at rep
  obtain ⟨pad,lim⟩ := padCut h.small
  have bad : ¬below (padded s) v := by
    intro e; apply h.survives; rw [rep]; exact comp pad ((TerminalAssembly.order ..).mpr e)
  obtain ⟨i,x,y,e,idb,rk⟩ := stripSpec bad
  exact ⟨i,x,y,e,by have := h.cap; omega,rk⟩

theorem occInfo {s : Word} {j i} (e : selected j s=some i) :
    3≤forks s ∧ i=label j s ∧ ∃ a b vs, high j (coords s)=a::b::vs := by
  cases z : zone s <;> simp only [selected,z] at e
  all_goals try {cases e}
  have hz := zones s; rw [z] at hz
  cases v : high j (coords s) with
  | nil => simp [CombChart.tag,v] at e
  | cons a as_ =>
    cases as_ with
    | nil => simp [CombChart.tag,v] at e
    | cons b bs =>
      simp [CombChart.tag,v] at e
      exact ⟨hz,e.symm,_,_,_,rfl⟩

theorem tagRoom {cut s : Word} {u j : Nat} (ids : List Nat) (site : Site cut j s) (width : forks s<u)
    (mem : ∀ i, selected j s=some i → i∈ids) :
    NativeSheets.Within (j+1+ids.length) (1+Q u j) (lateTag j (padded cut) ids s) := by
  unfold lateTag
  cases zz : zone s with
  | path => change 0<1+_; omega
  | fork => change j<j+1+_; omega
  | two t =>
    obtain ⟨i,_,_,eq,small,_⟩ := stripInfo site zz
    change NativeSheets.Within _ _ (strips _ _)
    rw [eq]; change i<_; omega
  | big =>
    cases eq : CombChart.tag j s with
    | sheet i a b =>
      have present := mem i (by simp [selected,zz,eq])
      have := List.idxOf_lt_length present
      change j+1+ids.idxOf i<j+1+ids.length; omega
    | line i r =>
      have b := CombChart.tagRoom (j:=j) width; rw [eq] at b
      change i<Q u j at b; change 1+i<1+Q u j; omega

theorem tagCost {cut s : Word} {j : Nat} (ids : List Nat) (h : Site cut j s) :
    NativeSheets.weight (lateTag j (padded cut) ids s)≤weight s := by
  have form := zones s
  cases z : zone s with
  | path a => rw [lateTag,z]; rw [z] at form; rw [form]; change a≤1+a+0+2*0; omega
  | fork a b =>
    rw [lateTag,z]; rw [z] at form; rw [form]
    simp [weight,single,forks,NativeSheets.weight]; omega
  | two t =>
    obtain ⟨i,a,b,eq,_,maxi⟩ := stripInfo h z
    simp only [lateTag,z,eq]; rw [z] at form; rw [form]
    dsimp [weight,forks,double,ControlledTriple.degree,NativeSheets.weight] at *; omega
  | big =>
    rw [lateTag,z]; have prev := CombChart.tagCost j s
    cases tt : CombChart.tag j s <;> simpa [tt,NativeSheets.weight] using prev

theorem tagOrder {cut s t : Word} {j : Nat} (ids : List Nat) (hs : Site cut j s) (ht : Site cut j t)
    (as_ : (high j (coords s)).length≤2) (at_ : (high j (coords t)).length≤2)
    (sMem : ∀ i, selected j s=some i → i∈ids) (tMem : ∀ i, selected j t=some i → i∈ids)
    (le : NativeSheets.below (lateTag j (padded cut) ids s) (lateTag j (padded cut) ids t)) : E (tree s) (tree t) := by
  have formS := zones s; have formT := zones t
  simp only [lateTag] at le
  cases a : zone s <;> cases b : zone t <;> simp only [a,b] at formS formT le
  all_goals try contradiction
  case path.path x y =>
    rw [formS,formT,singleNative,singleNative]; exact (NativeEndgame.order ..).mpr le.2
  case fork.fork x y v z =>
    rw [formS,formT,singleNative,singleNative]; exact (NativeEndgame.order ..).mpr le.2
  case two.two v z =>
    rw [formS,formT,doubleNative,doubleNative]; exact (TerminalAssembly.order ..).mpr (stripsOrder le)
  case big.big =>
    apply CombChart.tagOrder as_ at_
    cases x : CombChart.tag j s <;> cases y : CombChart.tag j t <;> simp only [x,y,NativeSheets.below] at le ⊢
    all_goals try contradiction
    · exact ⟨Nat.add_left_cancel le.1,le.2⟩
    · exact ⟨FinalCover.injIdx (sMem _ (by simp [selected,a,x])) (tMem _ (by simp [selected,b,y])) (Nat.add_left_cancel le.1),le.2⟩
  case path.two => obtain ⟨_,_,_,e,_,_⟩ := stripInfo ht b; simp only [e,NativeSheets.below] at le
  case two.path => obtain ⟨_,_,_,e,_,_⟩ := stripInfo hs a; simp only [e,NativeSheets.below] at le
  case fork.two => obtain ⟨_,_,_,e,sm,_⟩ := stripInfo ht b; simp only [e,NativeSheets.below] at le; have := le.1; omega
  case two.fork => obtain ⟨_,_,_,e,sm,_⟩ := stripInfo hs a; simp only [e,NativeSheets.below] at le; have := le.1; omega
  case path.big => cases e : CombChart.tag j t <;> simp [e,NativeSheets.below] at le <;> (have := le.1; omega)
  case big.path => cases e : CombChart.tag j s <;> simp [e,NativeSheets.below] at le
  case fork.big => cases e : CombChart.tag j t <;> simp only [e,NativeSheets.below] at le <;> first | contradiction | (have := le.1; omega)
  case big.fork => cases e : CombChart.tag j s <;> simp only [e,NativeSheets.below] at le <;> first | contradiction | (have := le.1; omega)
  case two.big =>
    obtain ⟨_,_,_,e,sm,_⟩ := stripInfo hs a
    cases z : CombChart.tag j t <;> simp only [z,e,NativeSheets.below] at le <;> first | contradiction | (have := le.1; omega)
  case big.two =>
    obtain ⟨_,_,_,e,sm,_⟩ := stripInfo ht b
    cases z : CombChart.tag j s <;> simp only [z,e,NativeSheets.below] at le <;> first | contradiction | (have := le.1; omega)

theorem nativeLate {u j : Nat} {xs : List (Tree 1)} {cut first : Tree 1}
    (big : 4096≤u) (clock : u≤j) (h : TreeLegal j (cut::xs))
    (small : TerminalAssembly.AtMostTwo cut) (start : Full first) (fee : first.n≤u)
    (allowed : StandardTree.Permit Full xs) (unhit : ∀ x∈xs, ¬E first x) :
    j+1+xs.length≤CombReplay.tower (j/4+(j+1+(used j xs).length)+2) := by
  obtain ⟨s,cs,low⟩ := smallFull small
  have width (T) (ht : T∈xs) := firstCut (viewRep start) (viewRep (allowed T ht)) fee (unhit T ht)
  have scene (T) (ht : T∈xs) : Site s j (view T) := ⟨low,cs.1 ▸ h.1,
    fun e => h.2.1 T ht (comp cs.2.1 (comp e (viewRep (allowed T ht)).2.2))⟩
  have thin (T) (ht : T∈xs) := atMostTwoHigh cs (viewRep (allowed T ht)) low h.1 (h.2.1 T ht)
  have chosen (T) (ht : T∈xs) (i) (e : selected j (view T)=some i) : i∈used j xs :=
    collection.mpr ⟨T,ht,e⟩
  have qty : (used j xs).length≤Q u j := by
    have cap := lengthCover (distinct (fun T => selected j (view T)) xs) (List.range (Q u j)) (by
      intro i hi; obtain ⟨T,ht,e⟩ := collection.mp hi
      exact List.mem_range.mpr ((occInfo e).2.1 ▸ CombChart.labelBound (width T ht)))
    simpa [used] using cap
  have room := CombBudget.baseQ (j:=j) (show 1≤u by omega)
  exact NativeSheets.nativeHistory (fun T => lateTag j (padded s) (used j xs) (view T)) h.2.2
    (B:=4*Q u j) (by omega) (by omega) (k:=j+1+(used j xs).length) (by omega) (l:=1+Q u j) (by omega)
    (CombBudget.lateBudget big clock)
    (fun T ht => tagRoom _ (scene T ht) (width T ht) (chosen T ht))
    (fun T ht => by rw [(viewRep (allowed T ht)).1]; exact tagCost _ (scene T ht))
    (fun x hx y hy cmp => comp (viewRep (allowed x hx)).2.1 (comp
      (tagOrder _ (scene x hx) (scene y hy) (thin x hx) (thin y hy) (chosen x hx) (chosen y hy) cmp)
      (viewRep (allowed y hy)).2.2))
#print axioms nativeLate
end CombLate
