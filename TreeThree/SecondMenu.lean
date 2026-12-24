import TreeThree.SecondLiftTree

/-! A uniform list of at most four one-vertex extensions.
Build the list before either forbidden tree is specified. -/
noncomputable section
namespace TreeThree.SecondMenu
open TreeResearch RayShape SecondLift
open ProfileTrees (E)
variable {d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1}
variable {T A B U V W : Tree 1} {L : List (Tree 1)}

private def Two (L : List (Tree 1)) (A : Tree 1) :=
  ∃ U ∈ L, ∃ V ∈ L, ¬ E U V ∧ ¬ E A U ∧ ¬ E A V

private def Good (T : Tree 1) (L : List (Tree 1)) :=
  L.length ≤ 4 ∧ (∀ U ∈ L, Ext T U) ∧
  (∀ A : Tree 1, T.n < A.n → Two L A) ∧
  (∀ {e : Nat} (g : Fin e → Tree 1), (node g).n = T.n → ¬ E (node g) T → Two L (node g))

private theorem capture (u : Ext T U) (big : T.n < A.n) (hit : E A U) : E U A :=
  TrioNext.reverse hit (by have := ProfileTrees.mono hit; have := u.2; omega)

/-- A larger forbidden tree eliminates at most one of three distinct extensions. -/
private theorem three (u : Ext T U) (v : Ext T V) (_w : Ext T W)
    (uv : ¬ E U V) (uw : ¬ E U W) (vw : ¬ E V W)
    (A : Tree 1) (big : T.n < A.n) : Two [U,V,W] A := by
  by_cases a : E A U
  · have rev := capture u big a
    exact ⟨V,by simp,W,by simp,vw,fun h => uv (ProfileTrees.law.trans rev h),
      fun h => uw (ProfileTrees.law.trans rev h)⟩
  by_cases b : E A V
  · have rev := capture v big b
    exact ⟨U,by simp,W,by simp,uw,a,fun h => vw (ProfileTrees.law.trans rev h)⟩
  exact ⟨U,by simp,V,by simp,uv,a,b⟩

private theorem pick (valid : ∀ U ∈ L, Ext T U) (two : Two L A) (big : T.n < B.n) :
    ∃ U ∈ L, ¬ E A U ∧ ¬ E B U := by
  obtain ⟨U,m,V,n,uv,a,b⟩ := two
  by_cases h : E B U
  · exact ⟨V,n,b,fun k => uv (ProfileTrees.law.trans (capture (valid U m) big h) k)⟩
  exact ⟨U,m,a,h⟩

/-- Use a parent, a growth in a shortest child and an extra root leaf.
A new embedding into the leaf extension requires higher root degree.
A new embedding into the growth requires degree from two to d. -/
private theorem branching (many : 2 ≤ d) (big : 4 ≤ (node f).n) :
    ∃ L, Good (node f) L := by
  obtain ⟨h,b,small⟩ := shortGrowth many big
  have a := upExt (node f)
  have c := extraExt f
  have ab := degreeDistinct (by omega : 1 < d) (a.2.trans b.2.symm)
  have ac := degreeDistinct (by omega : 1 < d+1) (a.2.trans c.2.symm)
  have bc := degreeDistinct (by omega : d < d+1) (b.2.trans c.2.symm)
  refine ⟨[up (node f), node h, node (extra f)],by simp,?_,three a b c ab ac bc,?_⟩
  · intro U m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  intro e g eq miss
  have lift : E (node g) (node h) → 2 ≤ e ∧ e ≤ d :=
    shortDegree (by omega) (fun i => by rw [eq]; exact small i)
  by_cases m : 2 ≤ e
  · have avoid : ¬ E (node g) (up (node f)) := fun h => miss (branchDive m h)
    by_cases q : E (node g) (node (extra f))
    · have high := extraDegree miss q
      exact ⟨up (node f),by simp,node h,by simp,ab,avoid,fun p => (not_le_of_lt high) (lift p).2⟩
    exact ⟨up (node f),by simp,node (extra f),by simp,ac,avoid,q⟩
  exact ⟨node h,by simp,node (extra f),by simp,bc,fun p => m (lift p).1,fun p => by have := extraDegree miss p; omega⟩

/-- For a unary root, put a parent above each of three extensions of its
child, and also allow a second child at the original root. Two of the
three child extensions have no new common predecessor of the old size. -/
private theorem unary (big : 4 ≤ (up T).n) : ∃ L, Good (up T) L := by
  have lo : 3 ≤ T.n := by rw [upSize] at big; omega
  obtain ⟨U,V,u,v,eu,ev,uv,both⟩ := RayShape.separate lo
  have a : Ext T U := ⟨eu,u⟩
  have b : Ext T V := ⟨ev,v⟩
  obtain ⟨W,c,uw,vw⟩ := avoidBoth lo u v
  let f : Fin 1 → Tree 1 := fun _ => T
  have z : Ext (up T) (node (extra f)) := extraExt f
  let S := [up U,up V,up W]
  let L := node (extra f) :: S
  have pair {A : Tree 1} (h : Two S A) : Two L A := by
    obtain ⟨X,m,Y,n,p⟩ := h
    exact ⟨X,.tail _ m,Y,.tail _ n,p⟩
  refine ⟨L,by simp [L,S],?_,fun A h => pair (three a.above b.above c.above
      (fun k => uv (upCancel k)) (fun k => uw (upCancel k))
      (fun k => vw (upCancel k)) A h),?_⟩
  · intro X h
    simp [L,S] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact z
    · exact a.above
    · exact b.above
    exact c.above
  intro e g eq miss
  by_cases m : 2 ≤ e
  · obtain ⟨X,mx,Y,my,xy,x,y⟩ := three a b c uv uw vw (node g) (by rw [upSize] at eq; omega)
    have mem {Z : Tree 1} (h : Z ∈ [U,V,W]) : up Z ∈ S :=
      List.mem_map_of_mem (f:=up) h
    exact pair ⟨up X,mem mx,up Y,mem my,fun h => xy (upCancel h),
      fun h => x (branchDive m h),fun h => y (branchDive m h)⟩
  have pos := positive (show 2 ≤ (node g).n by omega)
  have size : e=1 := by omega
  subst e
  rw [degOne] at eq miss ⊢
  have old : ¬ E (g 0) T := fun h => miss (extend h)
  have len : (g 0).n = T.n := by rw [upSize,upSize] at eq; omega
  have no : ¬ E (up (g 0)) (node (extra f)) := by
    intro h
    have bad := extraDegree (f:=f) (g:=fun _ : Fin 1 => g 0) miss h
    omega
  have select {X : Tree 1} (x : Ext T X) (mem : up X ∈ S) (avoid : ¬ E (g 0) X) :
      Two L (up (g 0)) :=
    ⟨up X,.tail _ mem,_,.head _,degreeDistinct (by decide : 1 < 2) (x.above.2.trans z.2.symm),
      fun h => avoid (upCancel h),no⟩
  by_cases h : E (g 0) U
  · exact select b (by simp [S]) (fun k => old (both _ len h k))
  exact select a (by simp [S]) h

/-- The list depends only on T. It works simultaneously against every
pair of larger trees, and every unequal same-size tree paired with a
larger tree. -/
theorem menu (big : 4 ≤ T.n) :
    ∃ L : List (Tree 1), L.length ≤ 4 ∧ (∀ U ∈ L, E T U ∧ U.n = T.n+1) ∧
      (∀ A B : Tree 1, T.n < A.n → T.n < B.n → ∃ U ∈ L, ¬ E A U ∧ ¬ E B U) ∧
      (∀ A B : Tree 1, A.n = T.n → ¬ E A T → T.n < B.n → ∃ U ∈ L, ¬ E A U ∧ ¬ E B U) := by
  obtain ⟨d,f,l,r,sz⟩ := RayShape.split T
  have good : ∃ L, Good (node f) L := by
    by_cases many : 2 ≤ d
    · exact branching many (by omega)
    have pos := positive (show 2 ≤ (node f).n by omega)
    have size : d=1 := by omega
    subst d
    rw [degOne] at sz ⊢
    exact unary (by omega)
  obtain ⟨L,len,valid,large,same⟩ := good
  refine ⟨L,len,fun U m => (valid U m).change l sz,?_,?_⟩
  · intro A B a b
    exact pick valid (large A (by omega)) (by omega)
  intro A B eq no b
  obtain ⟨e,g,k,j,s⟩ := RayShape.split A
  have miss : ¬ E (node g) (node f) :=
    fun h => no (ProfileTrees.law.trans k (ProfileTrees.law.trans h r))
  obtain ⟨U,m,a,c⟩ := pick (B:=B) valid (same g (by omega) miss) (by omega)
  exact ⟨U,m,fun h => a (ProfileTrees.law.trans j h),c⟩

#print axioms menu
end TreeThree.SecondMenu
end
