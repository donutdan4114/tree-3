import PairCode
import BinaryClassification

namespace PairAssignments
open NativeBranches NativeComb CompilerMarkers PairTags PairClassify PairContainers PairCode NativeChildren StandardTree

abbrev Mem (xs : List α) := {v // v∈xs}

noncomputable def pos (xs : List α) (v : Mem xs) := (List.get_of_mem v.property).choose
theorem val (xs : List α) (v : Mem xs) : xs.get (pos xs v)=v.val := (List.get_of_mem v.property).choose_spec
theorem posInj (xs : List α) {a b : Mem xs} (h : pos xs a=pos xs b) : a=b :=
  Subtype.ext ((val _ a).symm.trans ((congrArg xs.get h).trans (val _ b)))

structure Assign (xs : List α) (ys : List β) (R : α → β → Prop) where
  f : Mem xs → Mem ys
  inj : ∀ i j, f i=f j → i=j
  compare : ∀ i, R i.val (f i).val

theorem mapSub {R : γ → γ → Prop} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (nd : ys.Nodup) (s : NativeWQO.Sub R (xs.map f) (ys.map g)) :
    Nonempty (Assign xs ys (fun i j => R (f i) (g j))) := by
  obtain ⟨sel,inj,rel⟩ := BinaryClassification.subPositions s
  let i0 (a : Mem xs) : Fin (xs.map f).length := ⟨(pos xs a).val,by simp [Fin.isLt]⟩
  let target (a : Mem xs) : Fin ys.length := ⟨(sel (i0 a)).val,by simpa using (sel (i0 a)).isLt⟩
  let out (a : Mem xs) : Mem ys := ⟨ys.get (target a),ys.get_mem _⟩
  refine ⟨⟨out,?_,?_⟩⟩
  · intro a b eq
    have idx := getInj nd (congrArg Subtype.val eq)
    have sEq : sel (i0 a)=sel (i0 b) := Fin.ext (congrArg (fun k : Fin ys.length => k.val) idx)
    exact posInj xs (Fin.ext (congrArg (fun k : Fin (xs.map f).length => k.val) (inj _ _ sEq)))
  · intro a
    have h := rel (i0 a)
    change R (f a.val) (g (ys.get (target a)))
    rw [←val xs a]
    simpa only [i0,target,List.get_eq_getElem,List.getElem_map] using h

theorem findHead {R : α → α → Prop} {h : α} {xs ys : List α} (s : NativeWQO.Sub R (h::xs) ys) :
    ∃ y∈ys, R h y := by
  obtain ⟨f,_,ok⟩ := BinaryClassification.subPositions s
  let zero : Fin (h::xs).length := ⟨0,by simp⟩
  exact ⟨ys.get (f zero),ys.get_mem _,ok zero⟩

theorem header {R : α → α → Prop} {h k : α} {xs ys : List α}
    (s : NativeWQO.Sub R (h::xs) (k::ys)) (only : ∀ v∈ys, ¬R h v) : R h k ∧ NativeWQO.Sub R xs ys := by
  cases s with
  | take hit rest => exact ⟨hit,rest⟩
  | skip rest =>
    obtain ⟨v,hv,e⟩ := findHead rest; exact (only v hv e).elim

theorem padAssign {J : Nat} {xs : List α} {ys : List β} (fit : xs.length≤J) (nd : ys.Nodup)
    (F : α → Mono) (G : β → Mono) (bar : Mono)
    (miss : ∀ x∈xs, ¬Enters (F x) bar)
    (map : Fin J → Fin J) (inject : ∀ i j, map i=map j → i=j)
    (cmp : ∀ i, Enters (if h : i.val<xs.length then F (xs.get ⟨i.val,h⟩) else bar)
      (if h : (map i).val<ys.length then G (ys.get ⟨(map i).val,h⟩) else bar)) :
    Nonempty (Assign xs ys (fun x y => Enters (F x) (G y))) := by
  let ix (x : Mem xs) : Fin J := ⟨(pos xs x).val,Nat.lt_of_lt_of_le (pos xs x).isLt fit⟩
  have good (x : Mem xs) := cmp (ix x)
  have lhs (x : Mem xs) : (ix x).val<xs.length := (pos xs x).isLt
  have mapsTo (x : Mem xs) : Enters (F x.val)
      (if h : (map (ix x)).val<ys.length then G (ys.get ⟨(map (ix x)).val,h⟩) else bar) := by
    have h := good x; rw [dif_pos (lhs x)] at h
    rw [←val xs x]; exact h
  have inside (x : Mem xs) : (map (ix x)).val<ys.length := by
    apply Classical.byContradiction; intro no
    have h := mapsTo x; rw [dif_neg no] at h; exact miss x x.property h
  let iy (x : Mem xs) : Fin ys.length := ⟨(map (ix x)).val,inside x⟩
  let out (x : Mem xs) : Mem ys := ⟨ys.get (iy x),ys.get_mem _⟩
  refine ⟨⟨out,?_,?_⟩⟩
  · intro x y h
    have posEq := getInj nd (congrArg Subtype.val h)
    have mapEq : map (ix x)=map (ix y) := Fin.ext (congrArg (fun k : Fin ys.length => k.val) posEq)
    exact posInj xs (Fin.ext (congrArg (fun k : Fin J => k.val) (inject _ _ mapEq)))
  · intro x; have h := mapsTo x; rw [dif_pos (inside x)] at h; exact h

theorem relatedHeader {J : Nat} {P : Patterns} {s t : Point 2} (large : 1≤J) (fit : Fits J P)
    (topCmp : Enters (top J P s (recCode J P s)) (top J P t (recCode J P t))) :
    colour s=colour t ∧ Nonempty (Assign (classified P s) (classified P t)
      (fun i j => Enters (entry J P s (recCode J P s) i) (entry J P t (recCode J P t) j))) := by
  let z := recCode J P t
  have rank (j : Branch t) : Ranks (ar J) (level (atChild P t (miss P t j))) (z j) := ranks large _ _
  have lo := floor P
  have safeHeader := leafSmall J (level P-2) (by omega)
  have limit (u : Point 2) : (colour u).val<types J := by
    have := (colour u).isLt; unfold types; omega
  have heads : ∀ x∈labels J P t z, ¬Enters (marker (ar J) (level P-1)) x := by
    intro x hx
    rw [←(lowerLevel P).1]
    rcases List.mem_cons.mp hx with rfl|hit
    · exact itemAvoid (by unfold ar; omega) _ _ _ safeHeader
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
      exact itemAvoid (by unfold ar; omega) _ _ _ (classifiedSmall rank hj)
  have sub := itemsReflect _ _ _ heads topCmp
  obtain ⟨lab,lst⟩ := header sub (by
    intro v hv e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have eq := (itemReflect (limit s) (tagRange P t fit j) (classifiedSmall rank hj) e).1
    have sel := (inClassified P t j).mp hj
    cases c : miss P t j with
    | none => simp [c] at sel
    | some i =>
      simp only [tag,c,typeID] at eq
      have bound : 2≤2+(colour t).val*J+(index (Source P t) i).val := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
      rw [←eq] at bound
      exact (Nat.not_le_of_lt (colour s).isLt) bound)
  exact ⟨Fin.ext (itemReflect (limit s) (limit t) safeHeader lab).1,
    mapSub ((branchesNodup t).filter _) lst⟩

#print axioms relatedHeader
end PairAssignments
