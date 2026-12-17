import NativeChartExtraction
import OuterReserveObstruction

/-! Bounded-source clipping of inflated chart families. Each source child
uses one distinct target arm. In a large multiplicity block a fresh index
is chosen using that source child's own rank, even when an edge arm is
occupied by a leaf. -/
namespace OuterReserveSaturation
open StandardTree NativeChildren BinarySpine
open NativeCharts (Form)
open NativeComb (Mono leaf)
open NativeBranches (graft real)
open NativeGraft (comp)
open BinaryNative (top)

def Dom (v : Nat) (A B : Mono) :=
  ∀ p : TreePoint, mass p≤v → Below p (top (real A)) → Below p (top (real B))

theorem graftCases (p : TreePoint) (ks : Fin n → Mono) :
    Below p (top (real (graft 0 ks))) ↔
    (∃ g : Branch p → Fin n, (∀ i j, g i=g j → i=j) ∧
      ∀ i, Below (pointAt p i) (top (real (ks (g i))))) ∨
    ∃ i, Below p (top (real (ks i))) := by
  rw [nativeMatchOrDive]
  constructor
  · rintro (⟨_,g,inj,each⟩|⟨j,sub⟩)
    · refine Or.inl ⟨fun i => NativeGraft.unchild (g i),?_,?_⟩
      · intro i j eq; apply inj
        exact (NativeGraft.childUnchild _).symm.trans ((congrArg (NativeGraft.child 0 ks) eq).trans (NativeGraft.childUnchild _))
      · intro i
        have move := (NativeGraft.childMaps 0 ks (NativeGraft.unchild (g i))).2
        rw [NativeGraft.childUnchild] at move; exact comp (each i) move
    · refine Or.inr ⟨NativeGraft.unchild j,?_⟩
      have move := (NativeGraft.childMaps 0 ks (NativeGraft.unchild j)).2
      rw [NativeGraft.childUnchild] at move; exact comp sub move
  · rintro (⟨g,inj,each⟩|⟨i,sub⟩)
    · exact Or.inl ⟨Subsingleton.elim _ _,fun k => NativeGraft.child 0 ks (g k),
        fun _ _ eq => inj _ _ (NativeGraft.childInj _ _ eq),
        fun k => comp (each k) (NativeGraft.childMaps 0 ks (g k)).1⟩
    · exact Or.inr ⟨NativeGraft.child 0 ks i,comp sub (NativeGraft.childMaps 0 ks i).1⟩

theorem sameStem {A B : Mono} (dom : Dom v A B) (k : Nat) : Dom v (MarkerRank.stem k A) (MarkerRank.stem k B) := by
  induction k with
  | zero => exact dom
  | succ k ih =>
    intro p small hit
    apply (graftCases p (fun _ : Fin 1 => MarkerRank.stem k B)).mpr
    rcases (graftCases p (fun _ : Fin 1 => MarkerRank.stem k A)).mp hit with ⟨g,inj,each⟩|⟨j,h⟩
    · exact Or.inl ⟨g,inj,fun i => ih _ (Nat.le_trans (Nat.le_of_lt (smaller p i)) small) (each i)⟩
    · exact Or.inr ⟨j,ih p small h⟩

theorem trimStem (n v : Nat) (A : Mono) : Dom v (MarkerRank.stem n A) (MarkerRank.stem (min n v) A) := by
  induction n generalizing v with
  | zero => simp only [Nat.zero_min]; exact fun _ _ h => h
  | succ n ih =>
    by_cases room : n+1≤v
    · rw [Nat.min_eq_left room]; exact fun _ _ h => h
    rw [Nat.min_eq_right (by omega)]
    intro p small hit
    cases v with
    | zero => have := positive p; omega
    | succ v =>
      rcases (graftCases p (fun _ : Fin 1 => MarkerRank.stem n A)).mp hit with ⟨g,inj,each⟩|⟨_,h⟩
      · apply (graftCases p (fun _ : Fin 1 => MarkerRank.stem v A)).mpr
        refine Or.inl ⟨g,inj,?_⟩
        intro i
        have sh := ih v (pointAt p i) (by have := smaller p i; omega) (each i)
        rwa [Nat.min_eq_right (by omega : v≤n)] at sh
      · have sh := ih (v+1) p small h
        rwa [Nat.min_eq_right (by omega : v+1≤n)] at sh

def clamp (v m localIdx src : Nat) := if m≤v then localIdx else src

def remap (v l e old src : Nat) :=
  if old<l then clamp v l old src
  else if old<l+e then min l v + clamp v e (old-l) src
  else min l v + min e v + (old-l-e)

theorem clampBound {v m k s : Nat} (ok : k<m) (small : s<v) : clamp v m k s<min m v := by
  unfold clamp; split <;> omega

theorem remapBound {v l e k a n : Nat} (ok : k<l+e+n) (small : a<v) :
    remap v l e k a<min l v+min e v+n := by
  unfold remap; split
  · have := clampBound (by assumption : k<l) small; omega
  split
  · have := clampBound (by omega : k-l<e) small; omega
  · omega

theorem remapInj {v l e k j a b : Nat} (sa : a<v) (sb : b<v)
    (old : k=j → a=b) (eq : remap v l e k a=remap v l e j b) : a=b := by
  unfold remap clamp at eq
  repeat' split at eq
  all_goals first | omega | apply old; omega

theorem getArm (l e : Nat) (kids : List Mono) {i : Nat} (hi : i<(NativeCharts.arms l e kids).length) :
    (NativeCharts.arms l e kids)[i] =
      if i<l then leaf else if h' : i<l+e then SortedFans.edgeTree else
          kids[i-l-e]'(by simp [NativeCharts.arms] at hi; omega) := by
  unfold NativeCharts.arms
  split
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp; omega)]
    simp
  · split
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp [Nat.sub_sub]

def indexInto {ks ts : List Mono} (same : ks.length=ts.length)
    (l e v : Nat) (a : Fin (NativeCharts.arms l e ks).length) (b : Fin v) :
    Fin (NativeCharts.arms (min l v) (min e v) ts).length :=
  ⟨remap v l e a b,by
    have pa := a.isLt; simp only [NativeCharts.arms,List.length_append,List.length_replicate] at pa ⊢
    exact remapBound (by omega) b.isLt⟩

theorem armDom {ks ts : List Mono} (same : ks.length=ts.length)
    (each : ∀ i : Fin ks.length, Dom v (ks.get i) (ts.get (i.cast same)))
    (l e : Nat) (a : Fin (NativeCharts.arms l e ks).length) (b : Fin v) :
    Dom v ((NativeCharts.arms l e ks).get a)
      ((NativeCharts.arms (min l v) (min e v) ts).get (indexInto same l e v a b)) := by
  rw [List.get_eq_getElem,List.get_eq_getElem,getArm,getArm]
  simp only [indexInto,Fin.val_mk]
  by_cases leaf_ : a.val<l
  · have bound := clampBound leaf_ b.isLt
    have rm : remap v l e a b=clamp v l a b := by simp [remap,leaf_]
    simp only [if_pos leaf_,rm,if_pos bound]; exact fun _ _ hit => hit
  by_cases edge : a.val<l+e
  · have bound := clampBound (by omega : a.val-l<e) b.isLt
    have rm : remap v l e a b=min l v+clamp v e (a.val-l) b := by simp [remap,leaf_,edge]
    have lo : ¬remap v l e a b<min l v := by omega
    have hi : remap v l e a b<min l v+min e v := by omega
    simp only [if_neg leaf_,dif_pos edge,if_neg lo,dif_pos hi]; exact fun _ _ hit => hit
  · have ok := a.isLt; simp [NativeCharts.arms] at ok
    let i : Fin ks.length := ⟨a.val-l-e,by omega⟩
    have rm : remap v l e a b=min l v+min e v+(a.val-l-e) := by simp [remap,leaf_,edge]
    have lo : ¬remap v l e a b<min l v := by omega
    have hi : ¬remap v l e a b<min l v+min e v := by omega
    simp only [if_neg leaf_,dif_neg edge,if_neg lo,dif_neg hi]
    have cancel : remap v l e a b-min l v-min e v=a.val-l-e := by omega
    simpa [i,List.get_eq_getElem,cancel] using each i

theorem baseDom {ks ts : List Mono} (same : ks.length=ts.length)
    (each : ∀ i : Fin ks.length, Dom v (ks.get i) (ts.get (i.cast same))) (l e : Nat) :
    Dom v (NativeCharts.base l e ks) (NativeCharts.base (min l v) (min e v) ts) := by
  intro p size hit
  have pos := positive p
  have small := atMost p
  let rank (i : Branch p) : Fin v := ⟨(index p i).val,by have := (index p i).isLt; omega⟩
  apply (graftCases p (NativeCharts.arms (min l v) (min e v) ts).get).mpr
  rcases (graftCases p (NativeCharts.arms l e ks).get).mp hit with ⟨f,inj,below⟩|⟨t,below⟩
  · refine Or.inl ⟨fun i => indexInto same l e v (f i) (rank i),?_,?_⟩
    · intro i j eq
      have solve {i j : Branch p} (eq : (index p i).val=(index p j).val) : i=j :=
        (getIndex p i).symm.trans ((congrArg (branches p).get (Fin.ext eq)).trans (getIndex p j))
      apply solve
      apply remapInj (a:=(rank i).val) (b:=(rank j).val) (rank i).isLt (rank j).isLt _ (congrArg Fin.val eq)
      exact fun hx => congrArg (fun z : Branch p => (rank z).val) (inj _ _ (Fin.ext hx))
    · intro i; apply armDom same each l e _ _ _ _ (below i); have := smaller p i; omega
  · let zero : Fin v := ⟨0,by omega⟩
    exact Or.inr ⟨indexInto same l e v t zero,armDom same each l e _ _ _ size below⟩

def cap (v : Nat) : Form → Form
  | .node k l e kids => .node (min k v) (min l v) (min e v) (kids.map (cap v))

theorem saturation (v : Nat) (f : Form) : Dom v (NativeCharts.build f) (NativeCharts.build (cap v f)) := by
  match f with
  | .node k l e kids =>
    intro p small hit
    let original := kids.map NativeCharts.build
    let clipped := (kids.map (cap v)).map NativeCharts.build
    have same : original.length=clipped.length := by simp [original,clipped]
    have inside (i : Fin original.length) : Dom v (original.get i) (clipped.get (i.cast same)) := by
      let j : Fin kids.length := ⟨i.val,by simpa [original] using i.isLt⟩
      simpa [original,clipped,j,List.get_eq_getElem] using saturation v (kids.get j)
    simp only [NativeCharts.build] at hit
    simp only [cap,NativeCharts.build]
    have a := trimStem k v (NativeCharts.base l e original) p small hit
    exact sameStem (baseDom same inside l e) (min k v) p small a
termination_by sizeOf f
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.get_mem kids j)
  change sizeOf kids[j.val] < _ at h
  simp_wf; dsimp [j] at h; omega

theorem native {P : TreeResearch.Tree 1} {f : Form} {v : Nat} (small : P.n≤v)
    (enters : Nonempty (TreeResearch.Embedding P (real (NativeCharts.build f)))) :
    Nonempty (TreeResearch.Embedding P (real (NativeCharts.build (cap v f)))) :=
  BinaryNative.whole.mp (saturation v f (top P) (by rw [NativeChildren.full]; exact small) (BinaryNative.whole.mpr enters))

#print axioms saturation
#print axioms native
end OuterReserveSaturation
