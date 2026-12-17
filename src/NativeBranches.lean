import Std

/-! Addresses name children; comparisons never require their indices to be ordered.
The meet is the longest common prefix. A subtree is viewed relative to a stem. -/
namespace NativeBranches
abbrev Address := List Nat

def meet : Address → Address → Address
  | i::u,j::v => if i=j then i::meet u v else []
  | _,_ => []

@[simp] theorem meet_nil (u : Address) : meet u []=[] := by cases u <;> rfl
@[simp] theorem nil_meet (u : Address) : meet [] u=[] := by cases u <;> rfl
@[simp] theorem same (i : Nat) (u v : Address) :
    meet (i::u) (i::v)=i::meet u v := by simp [meet]

structure Tree (q : Nat) where
  nodes : List Address
  distinct : nodes.Nodup
  root : [] ∈ nodes
  prefixClosed : ∀ {p s}, p++s ∈ nodes → p ∈ nodes
  colour : Address → Fin q

def At (T : Tree q) (p u : Address) := p++u ∈ T.nodes

theorem first {T : Tree q} {p : Address} {i : Nat} {u : Address}
    (h : At T p (i::u)) : At T p [i] := by
  apply T.prefixClosed (s:=u)
  simpa [At,List.append_assoc] using h

theorem stem {T : Tree q} {p u : Address} {i : Nat} :
    At T (p++[i]) u ↔ At T p (i::u) := by simp [At,List.append_assoc]

theorem meet_left (a b : Address) : ∃ tail, meet a b ++ tail=a := by
  induction a generalizing b with
  | nil => exact ⟨[],by simp⟩
  | cons i u ih =>
    cases b with
    | nil => exact ⟨i::u,rfl⟩
    | cons j v =>
      by_cases eq : i=j
      · subst j
        obtain ⟨tail,h⟩ := ih v
        exact ⟨tail,by simp [h]⟩
      · exact ⟨i::u,by simp [meet,eq]⟩

theorem meetAt {T : Tree q} {p a : Address} (b : Address) (h : At T p a) :
    At T p (meet a b) := by
  obtain ⟨tail,ht⟩ := meet_left a b
  apply T.prefixClosed (s:=tail)
  simpa [List.append_assoc,ht,At] using h

structure MapAt (S T : Tree q) (p r : Address) where
  f : Address → Address
  valid : ∀ {u}, At S p u → At T r (f u)
  injective : ∀ {u v}, At S p u → At S p v → f u=f v → u=v
  label : ∀ {u}, At S p u → T.colour (r++f u)=S.colour (p++u)
  infimum : ∀ {u v}, At S p u → At S p v → f (meet u v)=meet (f u) (f v)

abbrev Emb (S T : Tree q) (p r : Address) := Nonempty (MapAt S T p r)
def Branch (S : Tree q) (p : Address) := {i : Nat // At S p [i]}
structure Match (S T : Tree q) (p r : Address) where
  label : S.colour p=T.colour r
  assign : Branch S p → Branch T r
  injective : ∀ i k, assign i=assign k → i=k
  maps : ∀ i, Emb S T (p++[i.val]) (r++[(assign i).val])

theorem hasHead {i : Nat} {s v : Address} (h : meet (i::s) v=i::s) :
    ∃ w, v=i::w := by
  cases v with
  | nil => simp at h
  | cons j w =>
    by_cases e : i=j
    · exact ⟨w,by rw [e]⟩
    · simp [meet,e] at h

def peel {S T : Tree q} {p r : Address} (e : MapAt S T p r)
    {i : Nat} (all : ∀ {u}, At S p u → ∃ w, e.f u=i::w) :
    MapAt S T p (r++[i]) where
  f u := (e.f u).tail
  valid := by
    intro u h
    obtain ⟨w,hw⟩ := all h
    apply stem.mpr
    simpa [hw] using e.valid h
  injective := by
    intro u v hu hv eq
    apply e.injective hu hv
    obtain ⟨a,ha⟩ := all hu
    obtain ⟨b,hb⟩ := all hv
    simpa [ha,hb] using eq
  label := by
    intro u h
    obtain ⟨a,ha⟩ := all h
    simpa [ha,List.append_assoc] using e.label h
  infimum := by
    intro u v hu hv
    obtain ⟨a,ha⟩ := all hu
    obtain ⟨b,hb⟩ := all hv
    simpa [ha,hb] using congrArg List.tail (e.infimum hu hv)

def downSource {S T : Tree q} {p r : Address} (e : MapAt S T p r) (i : Nat) :
    MapAt S T (p++[i]) r where
  f u := e.f (i::u)
  valid h := e.valid (stem.mp h)
  injective hu hv eq := List.cons.inj (e.injective (stem.mp hu) (stem.mp hv) eq) |>.2
  label h := by simpa [List.append_assoc] using e.label (stem.mp h)
  infimum hu hv := by simpa using e.infimum (stem.mp hu) (stem.mp hv)

def liftTarget {S T : Tree q} {p r : Address} {i : Nat} (e : MapAt S T p (r++[i])) :
    MapAt S T p r where
  f u := i::e.f u
  valid h := stem.mp (e.valid h)
  injective hu hv eq := e.injective hu hv (List.cons.inj eq).2
  label h := by simpa [List.append_assoc] using e.label h
  infimum hu hv := by simp [e.infimum hu hv]

private theorem rootMatch {S T : Tree q} {p r : Address} (e : MapAt S T p r)
    (hp : At S p []) (root : e.f []=[]) : Nonempty (Match S T p r) := by
  classical
  have branchImage (i : Branch S p) : ∃ j a, e.f [i.val]=j::a := by
    cases h : e.f [i.val] with
    | nil => have bad := e.injective i.property hp (h.trans root.symm); contradiction
    | cons j a => exact ⟨j,a,rfl⟩
  let j (i : Branch S p) := (branchImage i).choose
  have hj (i : Branch S p) := (branchImage i).choose_spec.choose_spec
  let asn (i : Branch S p) : Branch T r :=
    ⟨j i,first (hj i ▸ e.valid i.property)⟩
  refine ⟨⟨by simpa [root] using (e.label hp).symm,asn,?_,?_⟩⟩
  · intro i k eq
    apply Subtype.ext
    apply Classical.byContradiction
    intro different
    have h := e.infimum i.property k.property
    have equalHeads : j i=j k := congrArg Subtype.val eq
    rw [show meet [i.val] [k.val]=[] by simp [meet,different],root,hj i,hj k] at h
    change (branchImage i).choose=(branchImage k).choose at equalHeads
    have bad (a b : Nat) (u v : Address) (eq : a=b) : meet (a::u) (b::v) ≠ [] := by subst b; simp
    exact bad _ _ _ _ equalHeads h.symm
  · intro i
    refine ⟨peel (downSource e i.val) ?_⟩
    intro u hu
    have h := e.infimum i.property (stem.mp hu)
    rw [same,nil_meet,hj i] at h
    exact hasHead h.symm

private noncomputable def glue {S T : Tree q} {p r : Address} (m : Match S T p r) (hr : At T r []) :
    MapAt S T p r := by
  classical
  let fn : Address → Address
    | [] => []
    | i::u => if hi : At S p [i] then
        (m.assign ⟨i,hi⟩).val :: (Classical.choice (m.maps ⟨i,hi⟩)).f u else []
  have consEq (i : Nat) (u : Address) (hi : At S p [i]) :
      fn (i::u)=(m.assign ⟨i,hi⟩).val :: (Classical.choice (m.maps ⟨i,hi⟩)).f u := by simp [fn,hi]
  refine ⟨fn,?_,?_,?_,?_⟩
  · intro u hu
    cases u with
    | nil =>
      exact hr
    | cons i u =>
      rw [consEq i u (first hu)]
      exact stem.mp ((Classical.choice (m.maps ⟨i,first hu⟩)).valid (stem.mpr hu))
  · intro u v hu hv eq
    cases u with
    | nil => cases v with
             | nil => rfl
             | cons j v => rw [consEq j v (first hv)] at eq; contradiction
    | cons i u =>
      cases v with
      | nil => rw [consEq i u (first hu)] at eq; contradiction
      | cons j v =>
        rw [consEq i u (first hu),consEq j v (first hv)] at eq
        have sameIndex := m.injective ⟨i,first hu⟩ ⟨j,first hv⟩ (Subtype.ext (List.cons.inj eq).1)
        have ij : i=j := congrArg Subtype.val sameIndex
        subst j
        exact congrArg (i::·) ((Classical.choice (m.maps ⟨i,first hu⟩)).injective (stem.mpr hu) (stem.mpr hv) (List.cons.inj eq).2)
  · intro u hu
    cases u with
    | nil => simpa [fn] using m.label.symm
    | cons i u =>
      rw [consEq i u (first hu)]
      simpa [List.append_assoc] using (Classical.choice (m.maps ⟨i,first hu⟩)).label (stem.mpr hu)
  · intro u v hu hv
    cases u with
    | nil => simp [fn]
    | cons i u =>
      cases v with
      | nil => simp [fn]
      | cons j v =>
        rw [consEq i u (first hu),consEq j v (first hv)]
        by_cases ij : i=j
        · subst j
          simp only [same]
          rw [consEq i _ (first hu)]
          exact congrArg (_::·) ((Classical.choice (m.maps ⟨i,first hu⟩)).infimum (stem.mpr hu) (stem.mpr hv))
        · have different : (m.assign ⟨i,first hu⟩).val ≠ (m.assign ⟨j,first hv⟩).val := by
            intro he
            exact ij (congrArg Subtype.val (m.injective _ _ (Subtype.ext he)))
          simp [meet,ij,different,fn]

theorem rootsOrDive {S T : Tree q} {p r : Address} (hp : At S p []) (hr : At T r []) :
    Emb S T p r ↔ Nonempty (Match S T p r) ∨ ∃ j : Branch T r, Emb S T p (r++[j.val]) := by
  constructor
  · rintro ⟨e⟩
    cases eq : e.f [] with
    | nil => exact Or.inl (rootMatch e hp eq)
    | cons j a =>
      have firstHit := e.valid hp
      rw [eq] at firstHit
      refine Or.inr ⟨⟨j,first firstHit⟩,⟨peel e ?_⟩⟩
      intro u hu
      have h := e.infimum hp hu
      rw [nil_meet,eq] at h
      exact hasHead h.symm
  · intro alt
    rcases alt with matchCase | ⟨j,⟨e⟩⟩
    · exact ⟨glue (Classical.choice matchCase) hr⟩
    · exact ⟨liftTarget e⟩

#print axioms rootsOrDive
end NativeBranches
