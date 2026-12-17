import NativeBranches
import proofs.Basic
namespace NativeBranches

theorem meetSelf (u : Address) : meet u u=u := by
  induction u <;> simp_all

theorem meetComm (u v : Address) : meet u v=meet v u := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    cases v with
    | nil => simp
    | cons j v =>
      by_cases e : i=j
      · subst j; simp [ih]
      · simp [meet,e,Ne.symm e]

theorem meetAssoc (u v w : Address) : meet (meet u v) w=meet u (meet v w) := by
  induction u generalizing v w with
  | nil => simp
  | cons i a ih =>
    cases v with
    | nil => simp
    | cons j b =>
      cases w with
      | nil => simp
      | cons k c =>
        by_cases e : i=j <;> by_cases h : j=k
        · subst j; subst k; simp [ih]
        · subst j; simp [meet,h]
        · subst k; simp [meet,e]
        · simp [meet,e,h]

theorem meetPrefix {a b : Address} : meet a b=a ↔ a <+: b := by
  constructor
  · intro e
    obtain ⟨z,h⟩ := meet_left b a
    rw [meetComm b a,e] at h
    exact ⟨z,h⟩
  · rintro ⟨z,rfl⟩
    induction a <;> simp_all

def address (T : Tree q) (i : Fin T.nodes.length) := T.nodes.get i
theorem addressMem (T : Tree q) (i : Fin T.nodes.length) : address T i∈T.nodes := T.nodes.get_mem i

noncomputable def number (T : Tree q) (a : Address) (h : a∈T.nodes) := (List.get_of_mem h).choose
theorem numberSpec (T : Tree q) (a : Address) (h : a∈T.nodes) : address T (number T a h)=a :=
  (List.get_of_mem h).choose_spec

theorem addressInj (T : Tree q) {i j : Fin T.nodes.length} (e : address T i=address T j) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt T.distinct
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some e

private theorem meetMem (T : Tree q) (a b : Fin T.nodes.length) : meet (address T a) (address T b) ∈ T.nodes := by
  exact meetAt (T:=T) (p:=[]) (address T b) (addressMem T a)

noncomputable def real (T : Tree q) : TreeResearch.Tree q where
  n := T.nodes.length
  nonempty := List.length_pos_of_mem T.root
  colour i := T.colour (address T i)
  meet i j := number T (meet (address T i) (address T j)) (meetMem T i j)
  idem i := addressInj T (by rw [numberSpec,meetSelf])
  comm i j := addressInj T (by rw [numberSpec,numberSpec,meetComm])
  assoc i j k := addressInj T (by simp only [numberSpec,meetAssoc])
  ancestorsLinear := by
    intro x y z hx hy
    have px := congrArg (address T) hx
    have py := congrArg (address T) hy
    simp only [numberSpec,meetPrefix] at px py
    rcases List.prefix_or_prefix_of_prefix px py with xy|yx
    · left; apply addressInj T; rw [numberSpec]; exact meetPrefix.mpr xy
    · right; apply addressInj T; rw [numberSpec]; exact meetPrefix.mpr yx

theorem addressMeet (T : Tree q) (i j : Fin T.nodes.length) :
    address T ((real T).meet i j)=meet (address T i) (address T j) := numberSpec T _ (meetMem T i j)

/-- Exact equivalence on all presented trees; no traversal order enters either relation. -/
theorem exact (S T : Tree q) :
    Emb S T [] [] ↔ Nonempty (TreeResearch.Embedding (real S) (real T)) := by
  classical
  constructor
  · rintro ⟨e⟩
    let g (i : Fin S.nodes.length) := number T (e.f (address S i)) (e.valid (addressMem S i))
    have spec (i) : address T (g i)=e.f (address S i) := numberSpec ..
    refine ⟨⟨g,?_,?_,?_⟩⟩
    · intro i j h
      exact addressInj S (e.injective (addressMem S i) (addressMem S j) ((spec i).symm.trans ((congrArg (address T) h).trans (spec j))))
    · intro i; change T.colour (address T (g i))=S.colour (address S i)
      rw [spec]; exact e.label (addressMem S i)
    · intro i j; apply addressInj T
      rw [spec,addressMeet,addressMeet,spec,spec]
      exact e.infimum (addressMem S i) (addressMem S j)
  · rintro ⟨e⟩
    let f (a : Address) := if h : a∈S.nodes then address T (e.f (number S a h)) else []
    have eval {a : Address} (h : a∈S.nodes) : f a=address T (e.f (number S a h)) := by simp [f,h]
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro a ha; change a∈S.nodes at ha; change f a∈T.nodes; rw [eval ha]; exact addressMem T _
    · intro a b ha hb eq
      change a∈S.nodes at ha; change b∈S.nodes at hb
      rw [eval ha,eval hb] at eq
      exact (numberSpec S a ha).symm.trans ((congrArg (address S) (e.inj (addressInj T eq))).trans (numberSpec S b hb))
    · intro a ha
      change a∈S.nodes at ha
      change T.colour (f a)=S.colour a
      rw [eval ha]
      exact (e.label (number S a ha)).trans (congrArg S.colour (numberSpec S a ha))
    · intro a b ha hb
      change a∈S.nodes at ha; change b∈S.nodes at hb
      have hm : meet a b∈S.nodes := meetAt (p:=[]) b ha
      have src : number S (meet a b) hm=(real S).meet (number S a ha) (number S b hb) := by
        apply addressInj S; rw [addressMeet,numberSpec,numberSpec,numberSpec]
      rw [eval hm,src,e.infimum,addressMeet,eval ha,eval hb]
#print axioms exact
end NativeBranches
