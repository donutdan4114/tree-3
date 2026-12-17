import FundingShapes
import OrdinaryQuadrant
import Exchange

namespace FundingPaths
open FundingShapes NativeBranches

private theorem nodeUnary (c : Fin 2) (T : Bi) (v : Address) :
    v∈(unary c T).nodes ↔ v=[] ∨ ∃ u∈T.nodes, v=0::u := by
  simp [unary,graft,childAddresses,List.finRange,List.ofFn_succ,List.mem_map,eq_comm]

private theorem colUnary (c : Fin 2) (T : Bi) (u : Address) :
    (unary c T).colour (0::u)=T.colour u := by
  exact labelArm c (fun _ : Fin 1 => T) 0 u

private def tailB : Nat → Bi
  | 0 => leaf B
  | y+1 => unary B (stem C y (leaf C))
private def path (x y : Nat) := stem C x (tailB y)
private theorem asPath (a b : Nat) : marked a b=path (a+1) b := by cases b <;> rfl

private theorem stemSize (c : Fin 2) (n : Nat) (T : Bi) :
    (stem c n T).nodes.length=n+T.nodes.length := by
  induction n with
  | zero => simp [FundingShapes.stem]
  | succ n ih =>
    simp [FundingShapes.stem,unary,graft,childAddresses,List.finRange,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm]; omega

private theorem tailSize (y : Nat) : (tailB y).nodes.length=1+y := by
  cases y with
  | zero => rfl
  | succ n =>
    change (stem B 1 (stem C n (leaf C))).nodes.length=_
    rw [stemSize,stemSize]; change 1+(n+1)=1+(n+1); rfl

theorem markedCost (a b : Nat) : (real (marked a b)).n = 2+a+b := by
  change (marked a b).nodes.length=_
  rw [asPath,path,stemSize,tailSize]; omega

private def HasB (T : Bi) := ∃ u∈T.nodes, T.colour u=B
private def AllC (T : Bi) := ∀ u∈T.nodes, T.colour u=C

private theorem carries {S T : Bi} (e : Enters S T) (h : HasB S) : HasB T := by
  obtain ⟨map⟩ := e; obtain ⟨u,hu,col⟩ := h
  exact ⟨map.f u,map.valid hu,(map.label hu).trans col⟩

private theorem incompatible {T : Bi} (pure : AllC T) (h : HasB T) : False := by
  obtain ⟨u,hu,col⟩ := h
  exact (by decide : C≠B) ((pure u hu).symm.trans col)

private theorem stemC_pure {T : Bi} (h : AllC T) (n : Nat) : AllC (stem C n T) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro u hu; rcases (nodeUnary ..).mp hu with rfl|⟨v,hv,rfl⟩
    · rfl
    · exact (colUnary ..).trans (ih v hv)

private theorem cLeaf : AllC (leaf C) := by
  intro u hu
  have eq : u=[] := by simpa [leaf,graft,childAddresses,List.finRange] using hu
  subst u; rfl

private theorem tailContains (y : Nat) : HasB (tailB y) := by
  refine ⟨[],(tailB y).root,?_⟩
  cases y <;> rfl

private theorem pathContains (x y : Nat) : HasB (path x y) := by
  induction x with
  | zero => exact tailContains _
  | succ x ih =>
    obtain ⟨u,hu,col⟩ := ih
    exact ⟨0::u,(nodeUnary ..).mpr (Or.inr ⟨u,hu,rfl⟩),(colUnary ..).trans col⟩

theorem markedContains (a b : Nat) : ∃ v, (real (marked a b)).colour v=B := by
  rw [asPath]
  obtain ⟨u,hu,col⟩ := pathContains (a+1) b
  exact ⟨number _ u hu,(congrArg (path (a+1) b).colour (numberSpec _ _ _)).trans col⟩

private theorem unaryCases {a b : Fin 2} {S T : Bi} (e : Enters (unary a S) (unary b T)) :
    (a=b ∧ Enters S T) ∨ Enters (unary a S) T := by
  rcases (constructorLaw ..).mp e with ⟨eq,_,_,m⟩|⟨_,d⟩
  · exact Or.inl ⟨eq,m 0⟩
  · exact Or.inr d

private theorem leafToUnary {a b : Fin 2} {T : Bi} (e : Enters (leaf a) (unary b T)) :
    a=b ∨ Enters (leaf a) T := by
  rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨_,d⟩
  · exact Or.inl eq
  · exact Or.inr d

private theorem tailIntoUnary (y : Nat) (T : Bi) (e : Enters (tailB y) (unary C T)) :
    Enters (tailB y) T := by
  cases y with
  | zero => exact (leafToUnary e).resolve_left (by decide)
  | succ n =>
    rcases unaryCases e with ⟨eq,_⟩ | d
    · exact False.elim ((by decide : B≠C) eq)
    · exact d

private theorem notUnderB (x y : Nat) {S : Bi} (h : AllC S) :
    ¬Enters (path (x+1) y) (unary B S) := by
  intro e
  rcases unaryCases e with ⟨eq,_⟩ | dive
  · exact (by decide : C≠B) eq
  · exact incompatible h (carries dive (pathContains (x+1) y))

private theorem notTail (x y z : Nat) : ¬Enters (path (x+1) y) (tailB z) := by
  cases z with
  | zero =>
    intro e
    obtain ⟨j,_⟩ := forcedDive C B (fun _ : Fin 1 => path x y) (m:=0) Fin.elim0 (by decide) e
    exact j.elim0
  | succ z => exact notUnderB _ _ (stemC_pure cLeaf _)

/-- Native embedding is injective on the finite vertex set. -/
theorem addressSize {S T : NativeBranches.Tree q} (e : Enters S T) :
    S.nodes.length≤T.nodes.length := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  apply Nat.le_of_not_gt; intro small
  let v (i : Nat) := if h : i<S.nodes.length then (f.f ⟨i,h⟩).val else 0
  obtain ⟨i,j,ij,jb,eq⟩ := MinimalBad.pigeon T.nodes.length v (fun i h => by
    have z : i<S.nodes.length := by omega
    simp only [v,dif_pos z]; exact (f.f ⟨i,z⟩).isLt)
  have u : i<S.nodes.length := by omega
  have w : j<S.nodes.length := by omega
  simp only [v,dif_pos u,dif_pos w] at eq
  exact (Nat.ne_of_lt ij) (congrArg Fin.val (f.inj (Fin.ext eq)))

private theorem reflectPath (x y z t : Nat) (e : Enters (path x y) (path z t)) :
    x≤z ∧ y≤t := by
  induction z generalizing x with
  | zero =>
    cases x with
    | zero =>
      have h := addressSize e
      change (tailB y).nodes.length≤(tailB t).nodes.length at h
      rw [tailSize,tailSize] at h; omega
    | succ x => exact (notTail x y t e).elim
  | succ z ih =>
    cases x with
    | zero =>
      obtain ⟨_,bound⟩ := ih 0 (tailIntoUnary y _ e)
      exact ⟨Nat.zero_le _,bound⟩
    | succ x =>
      rcases unaryCases e with ⟨_,match_⟩ | dive
      · have h := ih x match_
        exact ⟨Nat.succ_le_succ h.1,h.2⟩
      · have h := ih (x+1) dive
        exact ⟨Nat.le_trans h.1 (Nat.le_succ _),h.2⟩

theorem markedReflect (a b c d : Nat)
    (e : Nonempty (TreeResearch.Embedding (real (marked a b)) (real (marked c d)))) :
    a≤c ∧ b≤d := by
  rw [asPath,asPath] at e
  obtain ⟨a',b'⟩ := reflectPath _ _ _ _ ((NativeBranches.exact ..).mpr e)
  exact ⟨by omega,b'⟩

private theorem underUnary {S T : Bi} (c : Fin 2) (e : Enters S T) : Enters S (unary c T) := by
  apply (rootsOrDive (p:=[]) (r:=[]) S.root (unary c T).root).mpr
  let ks (_ : Fin 1) := T
  exact Or.inr ⟨branchOf c ks 0,transport (identical S []) (flip (armView c ks 0)) e⟩

private theorem alignUnary {S T : Bi} (c : Fin 2) (e : Enters S T) :
    Enters (unary c S) (unary c T) :=
  (constructorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ h => h,fun _ => e⟩)

private theorem alignStem {S T : Bi} (c : Fin 2) (e : Enters S T) {i j : Nat} (ij : i≤j) :
    Enters (FundingShapes.stem c i S) (FundingShapes.stem c j T) := by
  induction j generalizing i with
  | zero =>
    have eq : i=0 := by omega
    subst i; exact e
  | succ j ih =>
    cases i with
    | zero => exact underUnary c (ih (i:=0) (by omega))
    | succ i => exact alignUnary c (ih (i:=i) (by omega))

private theorem leafRoot (c : Fin 2) (ks : Fin d → Bi) : Enters (leaf c) (graft c ks) := by
  apply (constructorLaw ..).mpr
  exact Or.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩

private theorem alignTail {i j : Nat} (ij : i≤j) : Enters (tailB i) (tailB j) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact leafRoot B (d:=0) Fin.elim0
    | succ j => exact leafRoot B _
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact alignUnary B (alignStem C (leafRoot C (d:=0) Fin.elim0) (by omega))

/-- The marked path family realizes the entire ordinary quadrant order. -/
theorem markedOrder (a b c d : Nat) :
    Nonempty (TreeResearch.Embedding (real (marked a b)) (real (marked c d))) ↔ a≤c ∧ b≤d := by
  refine ⟨markedReflect a b c d,?_⟩
  rintro ⟨ac,bd⟩
  rw [asPath,asPath]
  exact (NativeBranches.exact ..).mp (alignStem C (alignTail bd) (Nat.succ_le_succ ac))

theorem markedVsWrap (a b : Nat) (T : NativeBranches.Tree 1) :
    ¬Nonempty (TreeResearch.Embedding (real (marked a b)) (real (wrap T))) := by
  intro e; rw [asPath] at e
  exact notUnderB _ _ (fun _ _ => rfl : AllC (pureC T)) ((NativeBranches.exact ..).mpr e)

theorem schedule : ∃ xs : List (TreeResearch.Tree 2), TreeResearch.TreeLegal 8 xs ∧ xs.length=247 ∧
    ∀ T∈xs, ∃ a b, T=real (marked a b) := by
  obtain ⟨⟨ys,ok,time⟩,_⟩ := OrdinaryQuadrant.exactClock 7
  let f (p : OrdinaryQuadrant.Cell) := real (marked p.1 p.2)
  have replay : TreeResearch.TreeLegal (7+1) (ys.map f) :=
    DecimalExchange.additiveReplay (c:=1)
      (fun p r e => markedReflect p.1 p.2 r.1 r.2 e)
      (by intro p; change (real (marked p.1 p.2)).n≤OrdinaryQuadrant.weight p+1
          rw [markedCost]; unfold OrdinaryQuadrant.weight; omega) ok
  have n : ys.length=247 := by change 7+ys.length+2=256 at time; omega
  refine ⟨ys.map f,replay,by simpa using n,?_⟩
  intro T ht; obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨p.1,p.2,rfl⟩

private def UniqueB (T : Bi) := ∀ u v, u∈T.nodes → v∈T.nodes →
  T.colour u=B → T.colour v=B → u=v

private def Linear (T : Bi) := ∀ u v, u∈T.nodes → v∈T.nodes →
  meet u v=u ∨ meet u v=v

private theorem leafOnly {c : Fin 2} {u : Address} (h : u∈(leaf c).nodes) : u=[] := by
  simpa [leaf,graft,childAddresses,List.finRange] using h

private theorem uniqueAtStem {T : Bi} (h : UniqueB T) (n : Nat) :
    UniqueB (FundingShapes.stem C n T) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro u v hu hv cu cv
    rcases (nodeUnary ..).mp hu with rfl|⟨i,hi,rfl⟩
    · exact ((by decide : C≠B) cu).elim
    rcases (nodeUnary ..).mp hv with rfl|⟨j,hj,rfl⟩
    · exact ((by decide : C≠B) cv).elim
    exact congrArg (0::·) (ih i j hi hj ((colUnary ..).symm.trans cu) ((colUnary ..).symm.trans cv))

theorem markedUniqueB (a b : Nat) : ∀ u v, u∈(marked a b).nodes → v∈(marked a b).nodes →
    (marked a b).colour u=B → (marked a b).colour v=B → u=v := by
  rw [asPath,path]
  apply uniqueAtStem
  cases b with
  | zero => intro u v hu hv _ _; exact (leafOnly hu).trans (leafOnly hv).symm
  | succ n =>
    let T := FundingShapes.stem C n (leaf C)
    have only {u} (hu : u∈(unary B T).nodes) (cu : (unary B T).colour u=B) : u=[] := by
      rcases (nodeUnary ..).mp hu with rfl|⟨v,hv,rfl⟩
      · rfl
      · have both := ((stemC_pure cLeaf n v hv).symm.trans ((colUnary ..).symm.trans cu))
        exact ((by decide : C≠B) both).elim
    intro u v hu hv cu cv; exact (only hu cu).trans (only hv cv).symm

private theorem linearLeaf (c : Fin 2) : Linear (leaf c) := by
  intro u v hu hv; obtain rfl := leafOnly hu; exact Or.inl rfl

private theorem linearUnary (c : Fin 2) {T : Bi} (h : Linear T) : Linear (unary c T) := by
  intro u v hu hv
  rcases (nodeUnary ..).mp hu with rfl|⟨a,ha,rfl⟩
  · exact Or.inl rfl
  rcases (nodeUnary ..).mp hv with rfl|⟨b,hb,rfl⟩
  · exact Or.inr rfl
  rcases h a b ha hb with eq|eq
  · exact Or.inl (by rw [same,eq])
  · exact Or.inr (by rw [same,eq])

private theorem linearStem (n : Nat) {T : Bi} (h : Linear T) : Linear (FundingShapes.stem C n T) := by
  induction n with
  | zero => exact h
  | succ n ih => exact linearUnary _ ih

theorem markedLinear (a b : Nat) : ∀ u v, u∈(marked a b).nodes → v∈(marked a b).nodes →
    meet u v=u ∨ meet u v=v := by
  rw [asPath,path]; apply linearStem
  cases b with
  | zero => exact linearLeaf _
  | succ n => exact linearUnary _ (linearStem n (linearLeaf _))

#print axioms markedOrder
#print axioms markedLinear
#print axioms markedUniqueB
#print axioms schedule
#print axioms markedVsWrap
end FundingPaths
