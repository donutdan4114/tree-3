import NativeMatching
import AddressRealization

namespace NativeAddresses
open StandardTree TreeResearch
open NativeBranches (Address)
abbrev Kids (T : Tree q) (r : V T) := Branch (Point.mk T r)

private theorem shorter (i : Kids T r) : T.n-depth T i.val<T.n-depth T r := by
  have lt : depth T r<depth T i.val := depthStrict i.property.1 i.property.2.1
  have ub : depth T i.val≤T.n := depthBound i.val
  omega

noncomputable def route (T : Tree q) (r x : V T) : Address := by
  classical
  exact if h : ∃ i : Kids T r, Anc T i.val x then h.choose.val.val::route T h.choose.val x else []
termination_by T.n-depth T r
decreasing_by exact shorter _

theorem atRoot (T : Tree q) (r : V T) : route T r r=[] := by
  rw [route]
  split
  · rename_i h
    obtain ⟨i,ir⟩ := h
    exact (i.property.2.1 (anti i.property.1 ir)).elim
  · rfl

theorem inBranch (i : Kids T r) (hx : Anc T i.val x) :
    route T r x=i.val.val::route T i.val x := by
  rw [route]
  split
  · rename_i h
    have eq : h.choose=i := Subtype.ext (uniqueBranch h.choose.property i.property h.choose_spec hx)
    rw [eq]
  · rename_i no; exact (no ⟨i,hx⟩).elim

private theorem casesAt {T : Tree q} {r x : V T} (h : Anc T r x) :
    x=r ∨ ∃ i : Kids T r, Anc T i.val x := by
  by_cases e : x=r
  · exact Or.inl e
  · obtain ⟨i,child,hx⟩ := branchExists h (Ne.symm e)
    exact Or.inr ⟨⟨i,child⟩,hx⟩

theorem injectAt {T : Tree q} (r x y : V T) (hx : Anc T r x) (hy : Anc T r y)
    (eq : route T r x=route T r y) : x=y := by
  rcases casesAt hx with rfl|⟨i,ix⟩
  · rcases casesAt hy with rfl|⟨j,jy⟩
    · rfl
    · rw [atRoot,inBranch j jy] at eq; contradiction
  · rcases casesAt hy with rfl|⟨j,jy⟩
    · rw [atRoot,inBranch i ix] at eq; contradiction
    · rw [inBranch i ix,inBranch j jy] at eq
      have h : i=j := Subtype.ext (Fin.ext (List.cons.inj eq).1)
      subst j
      exact injectAt i.val x y ix jy (List.cons.inj eq).2
termination_by T.n-depth T r
decreasing_by exact shorter _

theorem meetAt {T : Tree q} (r x y : V T) (hx : Anc T r x) (hy : Anc T r y) :
    route T r (T.meet x y)=NativeBranches.meet (route T r x) (route T r y) := by
  rcases casesAt hx with rfl|⟨i,ix⟩
  · rw [hy,atRoot,NativeBranches.nil_meet]
  · rcases casesAt hy with rfl|⟨j,jy⟩
    · rw [T.comm,hx,atRoot,NativeBranches.meet_nil]
    · rw [inBranch i ix,inBranch j jy]
      by_cases eq : i=j
      · subst j; rw [NativeBranches.same,inBranch i (glb ix jy),meetAt i.val x y ix jy]
      · have ne : i.val.val≠j.val.val := fun e => eq (Subtype.ext (Fin.ext e))
        rw [splitMeet i.property j.property ix jy (fun e => eq (Subtype.ext e)),atRoot]
        simp [NativeBranches.meet,ne]
termination_by T.n-depth T r
decreasing_by exact shorter _

theorem prefixes {T : Tree q} (r x : V T) (hx : Anc T r x) (p s : Address) (eq : p++s=route T r x) :
    ∃ y : V T, Anc T r y ∧ route T r y=p := by
  cases p with
  | nil => exact ⟨r,refl _,atRoot ..⟩
  | cons a p =>
    rcases casesAt hx with rfl|⟨i,ix⟩
    · rw [atRoot] at eq; contradiction
    · rw [inBranch i ix] at eq
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨y,iy,rep⟩ := prefixes i.val x ix p s tail
      exact ⟨y,trans i.property.1 iy,by rw [inBranch i iy,rep,head]⟩
termination_by T.n-depth T r
decreasing_by exact shorter _

noncomputable def root (T : Tree q) := (rootExists T).choose
theorem above (T : Tree q) (x : V T) : Anc T (root T) x := (rootExists T).choose_spec x
noncomputable def name (T : Tree q) (x : V T) := route T (root T) x
theorem nameInj {T : Tree q} {x y : V T} (h : name T x=name T y) : x=y :=
  injectAt _ _ _ (above ..) (above ..) h

noncomputable def lookup (T : Tree q) (a : Address) : V T := by
  classical exact if h : ∃ x, name T x=a then h.choose else root T

theorem lookupName (T : Tree q) (x : V T) : lookup T (name T x)=x := by
  classical
  have has : ∃ y, name T y=name T x := ⟨x,rfl⟩
  simp only [lookup,dif_pos has]
  exact nameInj has.choose_spec

noncomputable def present (T : Tree q) : NativeBranches.Tree q where
  nodes := (List.finRange T.n).map (name T)
  distinct := by
    apply List.pairwise_iff_getElem.mpr
    intro i j h k lt eq
    simp only [List.getElem_map,List.finRange,List.getElem_ofFn] at eq
    exact (Nat.ne_of_lt lt) (congrArg Fin.val (nameInj eq))
  root := List.mem_map.mpr ⟨root T,memAll _,atRoot ..⟩
  prefixClosed := by
    intro p s h
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    obtain ⟨y,_,yes⟩ := prefixes _ _ (above T x) p s eq.symm
    exact List.mem_map.mpr ⟨y,memAll _,yes⟩
  colour a := T.colour (lookup T a)

theorem size (T : Tree q) : (present T).nodes.length=T.n := by simp [present]

theorem named (T : Tree q) (x : V T) : name T x∈(present T).nodes :=
  List.mem_map.mpr ⟨x,memAll x,rfl⟩

theorem nameLookup (T : Tree q) {a : Address} (h : a∈(present T).nodes) : name T (lookup T a)=a := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rw [lookupName]

/-- Every native table is colour- and meet-isomorphic to its finite prefix
presentation. The children use vertex indices only as names. -/
theorem isomorphism (T : Tree q) :
    ∃ f : Embedding T (NativeBranches.real (present T)),
    ∃ g : Embedding (NativeBranches.real (present T)) T,
    (∀ x, g.f (f.f x)=x) ∧ ∀ y, f.f (g.f y)=y := by
  let P := present T
  let f (x : V T) := NativeBranches.number P (name T x) (named T x)
  let g (i : Fin P.nodes.length) := lookup T (NativeBranches.address P i)
  have fn (x) : NativeBranches.address P (f x)=name T x := NativeBranches.numberSpec ..
  have gn (i) : name T (g i)=NativeBranches.address P i := nameLookup T (NativeBranches.addressMem P i)
  have gf x : g (f x)=x := by dsimp [g]; rw [fn,lookupName]
  have fg y : f (g y)=y := NativeBranches.addressInj P ((fn _).trans (gn _))
  have fm x y : f (T.meet x y)=(NativeBranches.real P).meet (f x) (f y) := by
    apply NativeBranches.addressInj P
    rw [fn,NativeBranches.addressMeet,fn,fn]; exact meetAt _ _ _ (above ..) (above ..)
  refine ⟨⟨f,fun {x y} eq => (gf x).symm.trans ((congrArg g eq).trans (gf y)),?_,fm⟩,
    ⟨g,fun {i j} eq => (fg i).symm.trans ((congrArg f eq).trans (fg j)),fun _ => rfl,?_⟩,gf,fg⟩
  · intro x
    change T.colour (g (f x))=T.colour x
    rw [gf]
  · intro i j
    have h := fm (g i) (g j)
    rw [fg,fg] at h
    exact ((congrArg g h).symm.trans (gf _))

#print axioms isomorphism
end NativeAddresses
