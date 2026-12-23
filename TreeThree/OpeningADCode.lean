import TreeThree.OpeningADPayload

/-! Encode both types of A trees as collections of centres. A leading
centre forces the type. Once it has been assigned, every remaining
original branch must land at the same signature. -/
namespace TreeThree.OpeningAD
open StandardTree NativeChildren
open TreeResearch Small Opening OpeningMark

def dummy : Centre := ⟨0,1,[],by decide⟩
def flag : Centre := ⟨2,0,[],by decide⟩

noncomputable def whole (p : Point 2) : Centre := ⟨0,3,forest p,by decide⟩

noncomputable def child (p : Point 2) : Centre :=
  if p.tree.colour p.root = 0 then ⟨0,2,forest p,by decide⟩
  else ⟨1,0,forest p,by decide⟩

noncomputable def pieces (p : Point 2) :=
  (branches p).map (fun i => child (pointAt p i))

noncomputable def slots (p : Point 2) (d : Nat) : List Centre :=
  if p.tree.colour p.root = 0 then whole p :: List.replicate d dummy
  else flag :: (pieces p ++ List.replicate d dummy)

noncomputable def code (d : Nat) (T : Bi) := NativeBranches.real (frame (slots (original T) d))

theorem positiveSlots (p : Point 2) (d : Nat) : 0 < (slots p d).length := by
  unfold slots
  split <;> simp

def Minor (s : Centre) := s.a ≤ 1 ∧ s.k ≤ 2
def Typical (s : Centre) := s.k ≤ 2 ∨ (s.k = 3 ∧ s.a = 0)

theorem minorPieces {p : Point 2} {s : Centre} (h : s ∈ pieces p) :
    Minor s ∧ ¬Fits s dummy := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  unfold child
  split <;> simp [Minor,Centre.k,Fits,dummy]

theorem minorDummy {s : Centre} {d : Nat} (h : s ∈ List.replicate d dummy) :
    Minor s := by
  have eq : s = dummy := (List.mem_replicate.mp h).2
  subst s
  exact ⟨by decide,by decide⟩

theorem minorTail {p : Point 2} {s : Centre} {d : Nat}
    (h : s ∈ pieces p ++ List.replicate d dummy) : Minor s := by
  rcases List.mem_append.mp h with q|q
  · exact (minorPieces q).1
  exact minorDummy q

theorem typical {p : Point 2} {s : Centre} {d : Nat} (h : s ∈ slots p d) : Typical s := by
  unfold slots at h
  split at h
  · rcases List.mem_cons.mp h with rfl|u
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl (minorDummy u).2
  · rcases List.mem_cons.mp h with rfl|u
    · exact .inl (by decide)
    · exact .inl (minorTail u).2

private theorem forceHead {s t : Centre} {xs ys : List Centre}
    (big : s.a=2 ∨ s.k=3) (small : ∀ y ∈ ys, Minor y)
    (h : Matches Fits (s::xs) (t::ys)) : Fits s t ∧ Matches Fits xs ys := by
  obtain ⟨f,inj,hit⟩ := h
  let g : Fin (xs.length+1) → Fin (ys.length+1) := f
  have left : g 0 = 0 := by
    have first : Fits s ((t::ys).get (g 0)) := hit (0 : Fin (xs.length+1))
    generalize g 0 = i at *
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Fits s (ys.get i) at first
      have bound := small _ (ys.get_mem i)
      unfold Fits at first
      unfold Minor at bound
      omega
  have first : Fits s ((t::ys).get (g 0)) := hit (0 : Fin (xs.length+1))
  rw [left] at first
  have later (i : Fin xs.length) : g i.succ ≠ 0 := by
    intro eq
    have no : i.succ = 0 := inj _ _ (eq.trans left.symm)
    exact Fin.succ_ne_zero i no
  let k (i : Fin xs.length) := (g i.succ).pred (later i)
  have eq (i : Fin xs.length) : (k i).succ = g i.succ := Fin.succ_pred ..
  refine ⟨first,k,?_,?_⟩
  · intro i j same
    have a : g i.succ = g j.succ := (eq i).symm.trans (by rw [same,eq])
    have b : i.succ = j.succ := inj _ _ a
    exact Fin.succ_inj.mp b
  · intro i
    have a : Fits (xs.get i) ((t::ys).get (g i.succ)) := hit i.succ
    rw [← eq] at a
    exact a

private theorem trim {xs ys : List Centre} {m n : Nat}
    (safe : ∀ s ∈ xs, ¬ Fits s dummy)
    (h : Matches Fits (xs ++ List.replicate m dummy) (ys ++ List.replicate n dummy)) :
    Matches Fits xs ys := by
  obtain ⟨f,inj,hit⟩ := h
  let src (i : Fin xs.length) : Fin (xs ++ List.replicate m dummy).length :=
    ⟨i.val,by simp; omega⟩
  have into (i : Fin xs.length) :
      Fits (xs.get i) ((ys ++ List.replicate n dummy).get (f (src i))) := by
    have a := hit (src i)
    rw [List.get_eq_getElem,List.getElem_append_left (show (src i).val < xs.length from i.isLt)] at a
    exact a
  have small (i : Fin xs.length) : (f (src i)).val < ys.length := by
    by_contra no
    have a := into i
    rw [List.get_eq_getElem (l:=ys ++ _),List.getElem_append_right (Nat.le_of_not_lt no),
      List.getElem_replicate] at a
    exact safe _ (xs.get_mem i) a
  let dst (i : Fin xs.length) : Fin ys.length := ⟨_,small i⟩
  refine ⟨dst,?_,?_⟩
  · intro i j eq
    have val := congrArg Fin.val eq
    have a := congrArg Fin.val (inj _ _ (show f (src i) = f (src j) from Fin.ext val))
    exact Fin.ext a
  · intro i
    have a := into i
    rw [List.get_eq_getElem (l:=ys ++ _),List.getElem_append_left (small i)] at a
    exact a

private theorem childInfo {p r : Point 2} (cmp : Fits (child p) (child r)) :
    p.tree.colour p.root = r.tree.colour r.root ∧
    Matches NativeBranches.Enters (forest p) (forest r) := by
  rcases bit (p.tree.colour p.root) with l|l <;>
    rcases bit (r.tree.colour r.root) with k|k <;>
    simp [Fits,child,Centre.k,l,k] at cmp ⊢ <;> exact cmp

theorem reflection {S T : Bi} {m n : Nat} (hs : after hit A S) (ht : after hit A T)
    (e : Small.E (code m S) (code n T)) : Small.E S T := by
  have cmp := frameFits (positiveSlots (original S) m)
    (M:=slots (original T) n) ((NativeBranches.exact ..).mpr e)
  apply originalReflect
  unfold slots at cmp
  split at cmp <;> split at cmp
  · rename_i a b
    have h := (forceHead (Or.inr rfl) (fun _ u => minorDummy u) cmp).1
    exact forestReflect (singletonClean hs a) (singletonClean ht b)
      (a.trans b.symm) (h.2.2 rfl)
  · have h := (forceHead (Or.inr rfl) (fun _ u => minorTail u) cmp).1
    exact ((by decide : ¬3 ≤ 2) h.2.1).elim
  · have h := (forceHead (Or.inl rfl) (fun _ u => minorDummy u) cmp).1
    exact ((by decide : ¬2 ≤ 0) h.1).elim
  · rename_i a b
    have l := (bit _).resolve_left a
    have k := (bit _).resolve_left b
    have h := (forceHead (Or.inl rfl) (fun _ u => minorTail u) cmp).2
    have small := trim (fun _ u => (minorPieces u).2) h
    obtain ⟨g,inj,hit⟩ := matchBranches small
    exact glue (l.trans k.symm) g inj (fun i =>
      forestReflect (mixedClean hs l i) (mixedClean ht k (g i))
        (childInfo (hit i)).1 (childInfo (hit i)).2)

#print axioms reflection
def cost (s : Centre) := (centre s).nodes.length

theorem childSize (p : Point 2) : cost (child p) = mass p + 2 := by
  have base := forestSize p
  rw [cost,centreSize,child]
  split <;> dsimp only <;> omega

theorem piecesSize (p : Point 2) :
    1 + ((pieces p).map cost).sum = mass p + 2 * (branches p).length := by
  rw [pieces,List.map_map,NativeChildren.split p]
  simp only [Function.comp_def,childSize,List.sum_map_add,List.map_const',
    List.sum_replicate_nat]
  omega

theorem actual (p : Point 2) (d : Nat) :
    (frame (slots p d)).nodes.length =
      (if p.tree.colour p.root = 0 then mass p + 4 else mass p + 2*(branches p).length + 5)
        + 2*d := by
  have dummyCost : cost dummy = 2 := by rw [cost,centreSize]; rfl
  have flagCost : cost flag = 5 := by rw [cost,centreSize]; rfl
  have wholeCost : cost (whole p) = mass p + 3 := by
    have := forestSize p
    rw [cost,centreSize,whole]
    dsimp only
    omega
  rw [frameSize]
  change 1 + ((slots p d).map cost).sum = _
  unfold slots
  split <;> simp only [List.map_cons,List.map_append,List.map_replicate,List.sum_cons,
    List.sum_append,List.sum_replicate_nat,dummyCost,flagCost,wholeCost] <;>
    have := piecesSize p <;> omega

theorem budget (T : Bi) (d : Nat) (small : d ≤ 4) : (code d T).n ≤ 3*T.n+11 := by
  have bound := atMost (original T)
  have massEq : mass (original T) = T.n := full T
  have pos := T.nonempty
  change (frame (slots (original T) d)).nodes.length ≤ _
  rw [actual]
  split <;> omega

theorem decrease {T : Bi} {m n : Nat} (less : n < m) :
    ¬ E (code m T) (code n T) := by
  rintro ⟨e⟩
  have le := finiteInjection e.f (fun _ _ => e.inj)
  change (frame (slots (original T) m)).nodes.length ≤
    (frame (slots (original T) n)).nodes.length at le
  rw [actual,actual] at le
  omega

#print axioms budget
#print axioms decrease
end TreeThree.OpeningAD
