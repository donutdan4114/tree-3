import FinalLines
import Exchange
import OneFork
namespace FinalCover
open TreeResearch FinalLines TerminalAssembly
open ControlledTriple (Triple)
open OneFork (Shape)

inductive Kind | inside (s : Shape) | outside (t : Triple) deriving DecidableEq
noncomputable def canon : Kind → Tree 1
  | .inside s => NativeEndgame.realize s
  | .outside t => two t

def mass : Kind → Nat
  | .inside s => OneFork.weight s
  | .outside t => 5+ControlledTriple.degree t

theorem canonCost (k : Kind) : (canon k).n=mass k := by
  cases k with
  | inside s => exact NativeEndgame.cost s
  | outside t => exact TerminalAssembly.cost t

noncomputable def kind (T : Tree 1) : Kind := by
  classical exact if hi : NativeEndgame.member T then .inside hi.choose
    else if ho : TwoForks T then .outside ho.choose else .inside (.path 0)

theorem represents (h : AtMostTwo T) : T.n=mass (kind T) ∧ E T (canon (kind T)) ∧ E (canon (kind T)) T := by
  classical
  by_cases hi : NativeEndgame.member T
  · simp only [kind,dif_pos hi]
    obtain ⟨size,a,b⟩ := hi.choose_spec
    exact ⟨size.trans (NativeEndgame.cost _),a,b⟩
  · obtain ho := h.resolve_right hi
    simp only [kind,dif_neg hi,dif_pos ho]
    obtain ⟨size,a,b⟩ := ho.choose_spec
    exact ⟨size.trans (TerminalAssembly.cost _),a,b⟩

theorem mapLegal {R : α → α → Prop} {S : β → β → Prop} {w : α → Nat} {v : β → Nat}
    {t : Nat} {xs : List α} (f : α → β) (h : Legal R w t xs)
    (ref : ∀ x∈xs, ∀ y∈xs, S (f x) (f y) → R x y) (fit : ∀ x∈xs, v (f x)≤w x) :
    Legal S v t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Nat.le_trans (fit _ (by simp)) h.1,?_,ih h.2.2 ?_ ?_⟩
    · intro z hz cmp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact h.2.1 y hy (ref x (by simp) y (List.mem_cons_of_mem _ hy) cmp)
    · intro a ha b hb; exact ref _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)
    · intro a ha; exact fit _ (List.mem_cons_of_mem _ ha)

abbrev Play := Legal (fun x y => E (canon x) (canon y)) mass

theorem nativePlay {xs : List (Tree 1)} {t : Nat} (play : TreeLegal t xs) (allowed : StandardTree.Permit AtMostTwo xs) :
    Play t (xs.map kind) := mapLegal kind play (fun x hx y hy h =>
      comp (represents (allowed x hx)).2.1 (comp h (represents (allowed y hy)).2.2))
    (fun x hx => Nat.le_of_eq (represents (allowed x hx)).1.symm)

inductive Token | point (p : Triple) | inside (id r : Nat) | outside (l : Line) (r : Nat)
  deriving DecidableEq

def rel : Token → Token → Prop
  | .point t,.point u => t=u
  | .inside i r,.inside k s => i=k ∧ r≤s
  | .outside l r,.outside k s => l=k ∧ r≤s
  | _,_ => False

def rank : Token → Nat
  | .point _ => 0
  | .inside _ r | .outside _ r => r

def token (s : Shape) (j : Nat) : Kind → Token
  | .inside z =>
    match inTag s z with
    | .line i r => .inside i r
    | .sheet .. => .inside 0 0
  | .outside t =>
    match locate j t with
    | .point u => .point u
    | .line l r => .outside l r

private theorem inLine (s v : Shape) : ∃ i r, inTag s v=.line i r := by
  cases v with
  | path a => exact ⟨_,_,rfl⟩
  | fork a b => simp only [inTag]; split <;> exact ⟨_,_,rfl⟩

def Available (s : Shape) (x : Kind) := ¬ E (canon (.inside s)) (canon x)

theorem narrow {s j t} (size : OneFork.weight s≤j) (survives : Available s (.outside t)) : Thin j t :=
  oneLarge ⟨rfl,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩
    ⟨rfl,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩ (by rw [NativeEndgame.cost]; exact size) survives

theorem tokenCost {s j x} (size : OneFork.weight s≤j) (h : Available s x) : rank (token s j x)≤mass x := by
  cases x with
  | inside v =>
    obtain ⟨i,r,eq⟩ := inLine s v
    have b := inCost s v
    simpa only [token,eq,rank,mass,NativeSheets.weight] using (eq ▸ b : NativeSheets.weight (.line i r)≤_)
  | outside t =>
    simp only [token]; split
    · exact Nat.zero_le _
    · rename_i l r eq; obtain ⟨tr,_,_,_⟩ := lineSpec eq (narrow size h)
      rw [←tr]; rcases l with ⟨ax,a,b⟩; cases ax <;> dsimp [rank,mass,ControlledTriple.degree,Line.point] <;> omega

theorem tokenOrder {s j x y} (size : OneFork.weight s≤j) (hx : Available s x) (hy : Available s y)
    (cmp : rel (token s j x) (token s j y)) : E (canon x) (canon y) := by
  cases x with
  | inside a =>
    obtain ⟨i,r,eq⟩ := inLine s a
    cases y with
    | inside b =>
      obtain ⟨k,v,oq⟩ := inLine s b
      apply (NativeEndgame.order ..).mpr
      apply inOrder s
      simpa only [eq,oq,NativeSheets.below,token,rel] using cmp
    | outside t =>
      simp only [token,eq] at cmp; split at cmp <;> contradiction
  | outside t =>
    cases y with
    | inside b =>
      obtain ⟨k,v,oq⟩ := inLine s b
      simp only [token,oq] at cmp; split at cmp <;> contradiction
    | outside u =>
      apply (TerminalAssembly.order ..).mpr
      simp only [token] at cmp
      cases ea : locate j t with
      | point a =>
        cases eb : locate j u with
        | point b =>
          simp only [ea,eb,rel] at cmp
          obtain ⟨ta,_⟩ := pointSpec ea; obtain ⟨ub,_⟩ := pointSpec eb
          rw [ta.symm.trans (cmp.trans ub)]; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
        | line => simp only [ea,eb,rel] at cmp
      | line l r =>
        cases eb : locate j u with
        | point => simp only [ea,eb,rel] at cmp
        | line k v =>
          simp only [ea,eb,rel] at cmp
          obtain ⟨tr,_⟩ := lineSpec ea (narrow size hx)
          obtain ⟨ur,_⟩ := lineSpec eb (narrow size hy)
          obtain ⟨lm,rv⟩ := cmp; subst k; rw [←tr,←ur]; exact along l rv

def pointBox (b : Nat) : List Triple :=
  (List.range b).flatMap fun x => (List.range b).flatMap fun y => (List.range b).map fun z => (x,y,z)

theorem pointBoxCount (b : Nat) : (pointBox b).length=b^3 := by
  have len {α β : Type} (xs : List α) (f : α → List β) (n : Nat) (h : ∀ x,(f x).length=n) :
      (xs.flatMap f).length=xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]
  unfold pointBox
  rw [len _ _ (b*b) (by intro _; rw [len _ _ b (by simp),List.length_range]),List.length_range]
  simp [Nat.pow_succ,Nat.mul_assoc]

theorem inUniverse {b : Nat} {t : Triple} (a : t.1<b) (c : t.2.1<b) (d : t.2.2<b) : t∈pointBox b :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr a,List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr c,List.mem_map.mpr ⟨_,List.mem_range.mpr d,rfl⟩⟩⟩

def used : List Token → List Line
  | [] => []
  | .outside l _ :: ts => if l∈used ts then used ts else l::used ts
  | _::ts => used ts

theorem usedSpec {ts : List Token} {l : Line} : l∈used ts ↔ ∃ r, Token.outside l r∈ts := by
  induction ts with
  | nil => simp [used]
  | cons x ts ih =>
    cases x with
    | outside k v =>
      simp only [used]; by_cases mem : k∈used ts
      · rw [if_pos mem,ih]; constructor
        · rintro ⟨r,hr⟩; exact ⟨r,List.mem_cons_of_mem _ hr⟩
        · rintro ⟨r,hr⟩; rcases List.mem_cons.mp hr with eq|tail
          · cases eq; exact ih.mp mem
          · exact ⟨r,tail⟩
      · rw [if_neg mem,List.mem_cons,ih]; constructor
        · rintro (rfl|⟨r,hr⟩)
          · exact ⟨v,by simp⟩
          · exact ⟨r,List.mem_cons_of_mem _ hr⟩
        · rintro ⟨r,hr⟩; rcases List.mem_cons.mp hr with eq|tail
          · exact Or.inl (by cases eq; rfl)
          · exact Or.inr ⟨r,tail⟩
    | inside => simp [used,ih]
    | point => simp [used,ih]

theorem usedNodup (ts : List Token) : (used ts).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | inside => exact ih
    | point => exact ih
    | outside l r => simp only [used]; split <;> simp_all

theorem injIdx {α : Type} [DecidableEq α] {ls : List α} {x y : α} (hx : x∈ls) (hy : y∈ls)
    (h : ls.idxOf x=ls.idxOf y) : x=y := by
  induction ls with
  | nil => contradiction
  | cons z ls ih =>
    simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq] at h
    by_cases a : z=x <;> by_cases b : z=y
    · exact a.symm.trans b
    · rw [if_pos a,if_neg b] at h; omega
    · rw [if_neg a,if_pos b] at h; omega
    · apply ih ((List.mem_cons.mp hx).resolve_left (Ne.symm a)) ((List.mem_cons.mp hy).resolve_left (Ne.symm b))
      rw [if_neg a,if_neg b] at h; omega

def namedLine (j : Nat) (ls : List Line) : Token → NativeSheets.Tag
  | .point _ => .line 0 0
  | .inside i r => .line i r
  | .outside l r => .line (j+1+ls.idxOf l) r

def isLine : Token → Bool
  | .point _ => false
  | _ => true

def room (j : Nat) (ls : List Line) : Token → Prop
  | .point t => t∈pointBox (j+1)
  | .inside i _ => i<j+1
  | .outside l _ => l∈ls

theorem tagRoom {s j v} {xs : List Token} (size : OneFork.weight s≤j) (avoid : Available s v)
    (mem : token s j v∈xs) : room j (used xs) (token s j v) := by
  cases v with
  | inside z =>
    obtain ⟨i,r,eq⟩ := inLine s z
    have h := inRange size avoid
    simpa only [token,eq,room] using (eq ▸ h : NativeSheets.Within 0 (j+1) (.line i r))
  | outside t =>
    simp only [token] at *; split at mem <;> rename_i eq
    · obtain ⟨rfl,a,b,c⟩ := pointSpec eq
      exact inUniverse (by omega) (by omega) (by omega)
    · exact usedSpec.mpr ⟨_,mem⟩

private theorem pointsBound {t : Nat} {xs : List Token} (ps : List Triple)
    (play : Legal rel rank t xs) (cover : ∀ p, Token.point p∈xs → p∈ps) :
    (xs.filter (fun x => !(isLine x))).length≤ps.length := by
  induction xs generalizing t ps with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | point p =>
      have tail := ih (ps.erase p) play.2.2 (by
        intro a ha
        have diff : a≠p := by rintro rfl; exact play.2.1 (.point a) ha rfl
        exact (List.mem_erase_of_ne diff).mpr (cover a (List.mem_cons_of_mem _ ha)))
      have present := cover p (by simp)
      have pos := List.length_pos_of_mem present
      rw [List.length_erase_of_mem present] at tail
      change (xs.filter (fun x => !(isLine x))).length+1≤ps.length; omega
    | inside _ _ => exact ih ps play.2.2 (fun a ha => cover a (List.mem_cons_of_mem _ ha))
    | outside _ _ => exact ih ps play.2.2 (fun a ha => cover a (List.mem_cons_of_mem _ ha))

theorem coverBound {t j : Nat} {xs : List Token} (play : Legal rel rank t xs)
    (space : ∀ x∈xs, room j (used xs) x) :
    t+xs.length+1≤(t+1+(j+1)^3)*2^(j+1+(used xs).length) := by
  let ls := used xs
  let ys := xs.filter isLine
  let ps := xs.filter (fun x => !(isLine x))
  have pointCount := pointsBound (pointBox (j+1)) play (fun p hp => space _ hp)
  rw [pointBoxCount] at pointCount
  have len := (List.filter_append_perm isLine xs).length_eq
  rw [List.length_append] at len
  change ys.length+ps.length=xs.length at len
  have partly : Legal rel rank (t+ps.length) ys := DecimalExchange.insidePlay rel rank isLine play
  have member {x} (h : x∈ys) := List.mem_filter.mp h
  have covered {x} (h : x∈ys) := space x (member h).1
  have named := mapLegal (namedLine j ls) partly (S:=NativeSheets.below) (v:=NativeSheets.weight) (by
    intro x hx y hy cmp
    have cx := covered hx; have cy := covered hy
    have ix := (member hx).2; have iy := (member hy).2
    cases x <;> cases y <;> simp only [isLine,Bool.false_eq_true] at ix iy <;> try contradiction
    all_goals simp only [namedLine,NativeSheets.below] at cmp
    all_goals simp only [room] at cx cy
    · exact cmp
    · obtain ⟨e,_⟩ := cmp; omega
    · obtain ⟨e,_⟩ := cmp; omega
    · exact ⟨injIdx (ls:=ls) cx cy (Nat.add_left_cancel cmp.1),cmp.2⟩) (by intro x _; cases x <;> exact Nat.le_refl _)
  have endTime := NativeSheets.lineBound (j+1+ls.length) _ _ named (by
    intro z mem; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have cx := covered hx; have ix := (member hx).2
    cases x with
    | point => contradiction
    | inside i r => change i<j+1+ls.length; change i<j+1 at cx; omega
    | outside l r => change j+1+ls.idxOf l<j+1+ls.length; have b := List.idxOf_lt_length (l:=ls) cx; omega)
  simp only [List.length_map] at endTime
  have grow := Nat.mul_le_mul_right (2^(j+1+ls.length)) (show t+ps.length+1≤t+1+(j+1)^3 by
    change ps.length≤_ at pointCount; omega)
  change t+xs.length+1≤(t+1+(j+1)^3)*2^(j+1+ls.length)
  omega

/-- The cover counts exactly those outside lines occurring in this native tail. -/
theorem nativeCover {cut : Tree 1} {s : Shape} {xs : List (Tree 1)} {j : Nat}
    (cutRep : NativeEndgame.Represents cut s) (play : TreeLegal j (cut::xs))
    (allowed : StandardTree.Permit AtMostTwo xs) :
    let ts := (xs.map kind).map (token s j)
    j+1+xs.length+1≤(j+2+(j+1)^3)*2^(j+1+(used ts).length) := by
  let ys := xs.map kind
  have size : OneFork.weight s≤j := by rw [←NativeEndgame.cost,←cutRep.1]; exact play.1
  have avail : ∀ x∈ys, Available s x := by
    intro k h; obtain ⟨T,hT,rfl⟩ := List.mem_map.mp h
    exact fun e => play.2.1 T hT (comp cutRep.2.1 (comp e (represents (allowed T hT)).2.2))
  have tokens := mapLegal (token s j) (nativePlay play.2.2 allowed)
    (fun x hx y hy h => tokenOrder size (avail x hx) (avail y hy) h)
    (fun x hx => tokenCost size (avail x hx))
  have bound := coverBound tokens (by
    intro x hx; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact tagRoom size (avail v hv) (List.mem_map_of_mem hv))
  simpa [ys] using bound

#print axioms nativeCover
end FinalCover
