import AddressRealization
import Kruskal
namespace NativeBranches

def childAddresses (kids : Fin d → Tree q) :=
  (List.finRange d).flatMap (fun i => (kids i).nodes.map (i.val::·))

private theorem inRange (i : Fin d) : i∈List.finRange d := by
  rw [List.finRange,List.mem_ofFn]; exact ⟨i,rfl⟩

private theorem inArms (kids : Fin d → Tree q) (a : Address) :
    a∈childAddresses kids ↔ ∃ i : Fin d, ∃ u∈(kids i).nodes, i.val::u=a := by
  simp [childAddresses,List.mem_flatMap,List.mem_map,inRange]

private theorem forestDistinct (kids : Fin d → Tree q) : (childAddresses kids).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.Pairwise.map (R:=fun a b : Address => a≠b) (i.val::·) (fun _ _ ne eq => ne (List.cons.inj eq).2) (kids i).distinct
  · have diff : (List.finRange d).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      have h := congrArg Fin.val eq
      simp [List.finRange] at h
      omega
    apply List.Pairwise.imp _ diff
    rintro i j ne _ hx _ hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Fin.ext (List.cons.inj eq).1)

def graft (c : Fin q) (kids : Fin d → Tree q) : Tree q where
  nodes := []::childAddresses kids
  distinct := List.nodup_cons.mpr ⟨by
    intro h; obtain ⟨_,_,_,eq⟩ := (inArms ..).mp h; contradiction,forestDistinct kids⟩
  root := by simp
  prefixClosed := by
    intro p s h
    cases p with
    | nil => simp
    | cons k p =>
      right
      have hs := (List.mem_cons.mp h).resolve_left (by simp)
      obtain ⟨i,u,hu,eq⟩ := (inArms ..).mp hs
      obtain ⟨ik,up⟩ := List.cons.inj eq
      apply (inArms ..).mpr
      exact ⟨i,p,(kids i).prefixClosed (up ▸ hu),by rw [ik]⟩
  colour
    | [] => c
    | j::u => if h : j<d then (kids ⟨j,h⟩).colour u else c

theorem atArm (c : Fin q) (kids : Fin d → Tree q) (i : Fin d) (u : Address) :
    At (graft c kids) [i.val] u ↔ At (kids i) [] u := by
  change i.val::u ∈ []::childAddresses kids ↔ u∈(kids i).nodes
  rw [List.mem_cons,inArms]
  constructor
  · rintro (h | ⟨j,v,mem,eq⟩)
    · contradiction
    · have ji := Fin.ext (List.cons.inj eq).1
      subst j; rwa [←(List.cons.inj eq).2]
  · intro h; exact Or.inr ⟨i,u,h,rfl⟩

def branchOf (c : Fin q) (ks : Fin d → Tree q) (i : Fin d) : Branch (graft c ks) [] :=
  ⟨i.val,(atArm c ks i []).mpr (ks i).root⟩

def indexOf {c : Fin q} {ks : Fin d → Tree q} (i : Branch (graft c ks) []) : Fin d :=
  ⟨i.val,by
    obtain ⟨k,_,_,eq⟩ := (inArms ..).mp ((List.mem_cons.mp i.property).resolve_left (by simp))
    have h := (List.cons.inj eq).1; exact h ▸ k.isLt⟩

theorem labelArm (c : Fin q) (ks : Fin d → Tree q) (i : Fin d) (u : Address) :
    (graft c ks).colour ([i.val]++u)=(ks i).colour u := by simp [graft,i.isLt]

structure SameView (S : Tree q) (p : Address) (T : Tree q) (r : Address) : Prop where
  region : ∀ u, At S p u ↔ At T r u
  colour : ∀ u, At S p u → S.colour (p++u)=T.colour (r++u)

theorem armView (c : Fin q) (ks : Fin d → Tree q) (i : Fin d) :
    SameView (graft c ks) [i.val] (ks i) [] :=
  ⟨atArm c ks i,fun u _ => labelArm c ks i u⟩

theorem identical (S : Tree q) (p : Address) : SameView S p S p := ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩
theorem flip (h : SameView S p T r) : SameView T r S p :=
  ⟨fun u => (h.region u).symm,fun u hu => (h.colour u ((h.region u).mpr hu)).symm⟩

theorem transport (s : SameView S p S' p') (t : SameView T r T' r')
    (emb : Emb S T p r) : Emb S' T' p' r' := by
  obtain ⟨e⟩ := emb
  refine ⟨⟨e.f,fun h => (t.region _).mp (e.valid ((s.region _).mpr h)),
    fun a b eq => e.injective ((s.region _).mpr a) ((s.region _).mpr b) eq,?_,
    fun a b => e.infimum ((s.region _).mpr a) ((s.region _).mpr b)⟩⟩
  intro u h
  have hu := (s.region _).mpr h
  exact (t.colour _ (e.valid hu)).symm.trans ((e.label hu).trans (s.colour _ hu))

abbrev Enters (s t : Tree q) := Emb s t [] []

/-- Semantic constructor law. The permutation-free assignment is an arbitrary
injection of source children into target children. -/
theorem constructorLaw (c t : Fin q) (a : Fin n → Tree q) (b : Fin m → Tree q) :
    Enters (graft c a) (graft t b) ↔
      (c=t ∧ ∃ f : Fin n → Fin m, (∀ i j, f i=f j → i=j) ∧ ∀ i, Enters (a i) (b (f i))) ∨
      ∃ j, Enters (graft c a) (b j) := by
  rw [Enters,rootsOrDive (S:=graft c a) (T:=graft t b) (p:=[]) (r:=[]) (graft c a).root (graft t b).root]
  constructor
  · intro result
    rcases result with matched | ⟨j,e⟩
    · obtain ⟨h⟩ := matched
      let f (i : Fin n) := indexOf (h.assign (branchOf c a i))
      refine Or.inl ⟨h.label,f,?_,?_⟩
      · intro i j eq
        have eq' := h.injective _ _ (Subtype.ext (congrArg Fin.val eq))
        exact Fin.ext (congrArg Subtype.val eq')
      · intro i; exact transport (armView c a i) (armView t b (f i)) (h.maps (branchOf c a i))
    · exact Or.inr ⟨indexOf j,transport (identical _ _) (armView t b (indexOf j)) e⟩
  · rintro (⟨eq,f,inj,ok⟩|⟨j,e⟩)
    · refine Or.inl ⟨⟨eq,fun i => branchOf t b (f (indexOf i)),?_,?_⟩⟩
      · intro i j he
        exact Subtype.ext (congrArg Fin.val (inj _ _ (Fin.ext (congrArg Subtype.val he))))
      · intro i; exact transport (flip (armView c a (indexOf i))) (flip (armView t b (f (indexOf i)))) (ok _)
    · exact Or.inr ⟨branchOf t b j,transport (identical _ _) (flip (armView t b j)) e⟩

/-- A high-arity marker can only dive through a constructor of smaller arity. -/
theorem forcedDive (c t : Fin q) (a : Fin n → Tree q) (b : Fin m → Tree q) (lt : m<n)
    (e : Enters (graft c a) (graft t b)) : ∃ j, Enters (graft c a) (b j) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,_⟩ | ok
  · let run (i : Nat) := if h : i<n then (f ⟨i,h⟩).val else 0
    obtain ⟨i,j,ij,jm,eq⟩ := MinimalBad.pigeon m run (fun i hi => by
      have h : i<n := by omega
      simp [run,h])
    have ib : i<n := by omega
    have jb : j<n := by omega
    simp [run,ib,jb] at eq
    have v := congrArg Fin.val (inj ⟨i,ib⟩ ⟨j,jb⟩ (Fin.ext eq))
    exact False.elim ((Nat.ne_of_lt ij) v)
  · exact ok
#print axioms constructorLaw
#print axioms forcedDive
end NativeBranches
