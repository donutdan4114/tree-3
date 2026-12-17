import BinaryNative
/-! Child indices of an address graft correspond bijectively to the actual
immediate children in the realized meet table. Each arm is isomorphic to
the descendant region below its corresponding child, with unrestricted maps. -/
namespace NativeGraft
open StandardTree
open NativeBranches (Address address addressMem addressMeet addressInj number numberSpec real graft atArm)
open BinaryNative (top)

abbrev Tree := NativeBranches.Tree
theorem identity (p : Point q) : Below p p := ⟨⟨id,fun h => h,fun _ _ h => h,fun _ => rfl,fun _ _ => rfl⟩⟩
theorem comp {p r s : Point q} (a : Below p r) (b : Below r s) : Below p s := by
  obtain ⟨f⟩ := a; obtain ⟨g⟩ := b
  exact ⟨⟨g.f ∘ f.f,fun h => g.region (f.region h),fun hx hy eq => f.inj hx hy (g.inj (f.region hx) (f.region hy) eq),
    fun h => (g.colour (f.region h)).trans (f.colour h),
    fun hx hy => (congrArg g.f (f.inf hx hy)).trans (g.inf (f.region hx) (f.region hy))⟩⟩

theorem anc {T : Tree q} {a b : Fin T.nodes.length} :
    Anc (real T) a b ↔ address T a <+: address T b := by
  change (real T).meet a b=a ↔ _
  rw [←NativeBranches.meetPrefix]
  exact ⟨fun e => (addressMeet T a b).symm.trans (congrArg (address T) e),
    fun e => addressInj T ((addressMeet T a b).trans e)⟩

theorem rootAddress (T : Tree q) : address T (top (real T)).root=[] := by
  let named := number T [] T.root
  have h := anc.mp (NativeAddresses.above (real T) named)
  change address T (top (real T)).root <+: address T named at h
  rw [show address T named=[] from numberSpec ..] at h
  simpa using h

private theorem shortPrefix {s : Address} {x : Nat} (h : s <+: [x]) : s=[] ∨ s=[x] := by
  rcases h with ⟨u,eq⟩
  cases s with
  | nil => exact Or.inl rfl
  | cons a as =>
    have head := (List.cons.inj eq).1; have tail := (List.cons.inj eq).2
    have empty := List.append_eq_nil_iff.mp tail
    subst a; exact Or.inr (congrArg (x::·) empty.1)

noncomputable def child (c : Fin q) (kids : Fin n → Tree q) (i : Fin n) : Branch (top (real (graft c kids))) := by
  let G := graft c kids
  have mem : [i.val]∈G.nodes := (atArm c kids i []).mpr (kids i).root
  let x := number G [i.val] mem
  have name : address G x=[i.val] := numberSpec ..
  refine ⟨x,NativeAddresses.above _ _,?_,?_⟩
  · intro eq; have := congrArg (address G) eq; rw [rootAddress,name] at this; contradiction
  · intro j _ jx
    obtain sub := anc.mp jx; rw [name] at sub
    rcases shortPrefix sub with nil|one
    · exact Or.inl (addressInj G ((rootAddress G).trans nil.symm))
    · exact Or.inr (addressInj G (one.trans name.symm))

theorem childAddress (c : Fin q) (kids : Fin n → Tree q) (i : Fin n) :
    address (graft c kids) (child c kids i).val=[i.val] := numberSpec _ _ ((atArm c kids i []).mpr (kids i).root)

theorem childInj (c : Fin q) (ks : Fin n → Tree q) {i j : Fin n} (e : child c ks i=child c ks j) : i=j := by
  have v := congrArg (fun b : Branch (top (real (graft c ks))) => address (graft c ks) b.val) e
  simp only [childAddress] at v
  exact Fin.ext (List.cons.inj v).1

theorem childOnto (c : Fin q) (ks : Fin n → Tree q) (b : Branch (top (real (graft c ks)))) :
    ∃ i, child c ks i=b := by
  let G := graft c ks
  cases a : address G b.val with
  | nil => exact (b.property.2.1 (addressInj G ((rootAddress G).trans a.symm))).elim
  | cons k u =>
    have mem : NativeBranches.At G [] (k::u) := a ▸ addressMem G b.val
    let v : NativeBranches.Branch G [] := ⟨k,NativeBranches.first mem⟩
    let i : Fin n := NativeBranches.indexOf v
    have ha : Anc (real G) (child c ks i).val b.val := by
      apply anc.mpr; rw [childAddress,a]; exact ⟨u,rfl⟩
    exact ⟨i,Subtype.ext (uniqueBranch (child c ks i).property b.property ha (refl _))⟩

noncomputable def unchild {c : Fin q} {ks : Fin n → Tree q}
    (b : Branch (top (real (graft c ks)))) : Fin n := (childOnto c ks b).choose
theorem childUnchild {c : Fin q} {ks : Fin n → Tree q} (b : Branch (top (real (graft c ks)))) :
    child c ks (unchild b)=b := (childOnto c ks b).choose_spec
theorem unchildChild {c : Fin q} {ks : Fin n → Tree q} (i : Fin n) : unchild (child c ks i)=i :=
  childInj _ _ (childUnchild _)

private noncomputable def insert (c : Fin q) (ks : Fin n → Tree q) (i : Fin n) :
    TreeResearch.Embedding (real (ks i)) (real (graft c ks)) := by
  let T := ks i; let G := graft c ks
  let f (x : Fin T.nodes.length) := number G (i.val::address T x) ((atArm c ks i _).mpr (addressMem _ x))
  have name (x) : address G (f x)=i.val::address T x := numberSpec ..
  refine ⟨f,fun {x y} eq => addressInj T (List.cons.inj ((name x).symm.trans ((congrArg (address G) eq).trans (name y)))).2,?_,?_⟩
  · intro x; change G.colour (address G (f x))=T.colour (address T x)
    rw [name]; exact NativeBranches.labelArm c ks i _
  · intro x y; apply addressInj G; rw [name,addressMeet,addressMeet,name,name,NativeBranches.same]

private theorem insertAddress (c : Fin q) (ks : Fin n → Tree q) (i : Fin n) (x : Fin (ks i).nodes.length) :
    address (graft c ks) ((insert c ks i).f x)=i.val::address (ks i) x := numberSpec _ _ ((atArm c ks i _).mpr (addressMem _ x))

theorem childMaps (c : Fin q) (ks : Fin n → Tree q) (i : Fin n) :
    let dst := pointAt (top (real (graft c ks))) (child c ks i)
    Below (top (real (ks i))) dst ∧ Below dst (top (real (ks i))) := by
  classical
  let T := ks i; let G := graft c ks; let dst := pointAt (top (real G)) (child c ks i)
  let f := insert c ks i
  have range (x : Fin G.nodes.length) (hx : Anc (real G) dst.root x) : ∃ y, f.f y=x := by
    obtain ⟨tail,eq⟩ := anc.mp hx
    change address G (child c ks i).val++tail=address G x at eq; rw [childAddress] at eq
    have mem : NativeBranches.At G [i.val] tail := by change [i.val]++tail∈G.nodes; rw [eq]; exact addressMem G x
    have good : tail∈T.nodes := (atArm c ks i tail).mp mem
    refine ⟨number T tail good,addressInj G ?_⟩
    rw [insertAddress,numberSpec]; exact eq
  let g (x : Fin G.nodes.length) :=
    if h : Anc (real G) dst.root x then (range x h).choose else (top (real T)).root
  have section_ {x} (hx : Anc (real G) dst.root x) : f.f (g x)=x := by
    dsimp [g]; rw [dif_pos hx]; exact (range _ hx).choose_spec
  constructor
  · exact ⟨⟨f.f,fun {x} _ => anc.mpr (by
      change address (graft c ks) (child c ks i).val <+: address (graft c ks) ((insert c ks i).f x)
      rw [childAddress,insertAddress]; exact ⟨address T x,rfl⟩),fun _ _ eq => f.inj eq,
      fun _ => f.label _,fun _ _ => f.infimum _ _⟩⟩
  · refine ⟨⟨g,fun _ => NativeAddresses.above ..,fun hx hy eq => (section_ hx).symm.trans
      ((congrArg f.f eq).trans (section_ hy)),?_,?_⟩⟩
    · intro x hx; exact (f.label (g x)).symm.trans (congrArg (real G).colour (section_ hx))
    · intro x y hx hy; apply f.inj
      exact (section_ (glb hx hy)).trans ((f.infimum (g x) (g y)).trans (by rw [section_ hx,section_ hy])).symm

/-- Assemble a native higher-arity pattern out of arbitrary assignments into
distinct immediate native child subregions. -/
theorem assign {c : Fin q} {ks : Fin n → Tree q} {t : Point q} (lab : c=t.tree.colour t.root)
    (g : Fin n → Branch t) (inj : ∀ i j, g i=g j → i=j)
    (below : ∀ i, Below (top (real (ks i))) (pointAt t (g i))) : Below (top (real (graft c ks))) t := by
  apply glue (g:=fun b => g (unchild b))
  · change (graft c ks).colour (address (graft c ks) (top (real (graft c ks))).root)=_; rw [rootAddress]; exact lab
  · intro i j eq; have s := inj _ _ eq
    exact (childUnchild i).symm.trans ((congrArg (child c ks) s).trans (childUnchild j))
  · intro b; have src := (childMaps c ks (unchild b)).2; rw [childUnchild] at src
    exact comp src (below _)

#print axioms childMaps
#print axioms assign
end NativeGraft
