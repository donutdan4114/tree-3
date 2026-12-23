import GlobalExchange
import NativeChildren

/-! An affordable cut is forced in *every* optimal play when each
insider can be extended by one vertex in its class. -/
namespace TreeThree.Phase
open TreeResearch StandardTree GlobalExchange

variable {q t : Nat} {A I : Tree q → Prop} {xs : List (Tree q)}

/-- A best play with the specified first turn and permitted class. -/
def Best (t : Nat) (A : Tree q → Prop) (xs : List (Tree q)) : Prop :=
  TreeLegal t xs ∧ Permit A xs ∧ xs.length = peak t A

/-- Each term of this class admits a one-vertex extension in the class. -/
def Extends (A : Tree q → Prop) : Prop :=
  ∀ x, A x → ∃ y, A y ∧ y.n = x.n + 1 ∧ Nonempty (Embedding x y)

/-- A possibly empty block spends its first budget in full if it starts. -/
def Spends (t : Nat) (xs : List (Tree q)) : Prop :=
  ∀ y ys, xs = y :: ys → y.n = t

theorem full (expand : Extends A) (opt : Best t A xs) : Spends t xs := by
  rintro y ys rfl
  obtain ⟨ok,perm,len⟩ := opt
  obtain ⟨z,az,hz,⟨f⟩⟩ := expand y (perm _ (.head _))
  have cap : y.n ≤ t := ok.1
  apply Classical.byContradiction; intro ne
  have more : TreeLegal t (z::y::ys) := by
    refine ⟨by change z.n ≤ t; omega,?_,relax ok (by omega)⟩
    intro w m
    rintro ⟨g⟩
    rcases List.mem_cons.mp m with rfl | m
    · have e : z.n ≤ w.n := NativeChildren.finiteInjection g.f (fun _ _ => g.inj)
      omega
    exact ok.2.1 _ m ⟨g.comp f⟩
  have impossible := (peakSpec t A).2 _ more (by
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact az
    exact perm _ m)
  rw [← len,List.length_cons] at impossible
  omega

/-- The first inside turn is fixed. The actual prefix and suffix are
separately optimal. If no insider is affordable the suffix may be empty. -/
theorem separate
    (ideal : ∀ x y : Tree q, Nonempty (Embedding x y) → I y → I x)
    (afford : Affordable t A I) (expand : Extends (Inside A I))
    (opt : Best t A xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside A I) pre ∧
      Best (t + peak t (Outside A I)) (Inside A I) tail ∧
      Spends (t + peak t (Outside A I)) tail := by
  classical
  obtain ⟨pre,tail,rfl,out,kind⟩ := GlobalExchange.splitAt I xs
  obtain ⟨play,perm,len⟩ := opt
  have cheap : ∀ x∈tail, ¬ I x → x.n ≤ t + pre.length := by
    intro x hx ni
    rcases kind with rfl|⟨y,rest,rfl,iy⟩
    · contradiction
    rcases List.mem_cons.mp hx with rfl|mem
    · exact (ni iy).elim
    exact afford pre y rest play perm len out iy x mem ni
  obtain ⟨prefixOk,after,cross⟩ := splitLegal play
  let test (x : Tree q) := decide (I x)
  let evacuated := tail.filter (fun x => !(test x))
  let kept := tail.filter test
  have sorted := DecimalExchange.moveOutsidersFirst
    (R:=fun x y : Tree q => Nonempty (Embedding x y)) (cost:=Tree.n) test
    (fun x y e h => by simpa [test] using ideal x y e (of_decide_eq_true h)) after
    (fun x hx neg => cheap x hx (by simpa [test] using neg))
  obtain ⟨evOk,keepOk,_⟩ := splitLegal (xs:=evacuated) (ys:=kept) sorted.1
  have outLegal : TreeLegal t (pre++evacuated) :=
    DecimalExchange.join prefixOk evOk (fun x hx y hy => cross x hx y (List.mem_filter.mp hy).1)
  have outBound := (peakSpec t (Outside A I)).2 _ outLegal (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact ⟨perm x (List.mem_append_left _ a),out x a⟩
    · have both := List.mem_filter.mp b
      exact ⟨perm x (List.mem_append_right _ both.1),by simpa [test] using both.2⟩)
  rw [List.length_append] at outBound
  have legalIn : TreeLegal (t + peak t (Outside A I)) kept := relax keepOk (by omega)
  have allowed : Permit (Inside A I) kept := by
    intro x hx
    have both := List.mem_filter.mp hx
    exact ⟨perm x (List.mem_append_right _ both.1),of_decide_eq_true both.2⟩
  have inBound := (peakSpec _ (Inside A I)).2 _ legalIn allowed
  have count : evacuated.length+kept.length=tail.length := by simpa using sorted.2
  rw [List.length_append,factor _ _ ideal afford] at len
  have insideOpt : Best (t+peak t (Outside A I)) (Inside A I) kept :=
    ⟨legalIn,allowed,by omega⟩
  have spent := full expand insideOpt
  have empty : evacuated = [] := by
    apply List.length_eq_zero_iff.mp
    rcases kind with rfl|⟨y,rest,rfl,iy⟩
    · rfl
    have eq : kept = y::rest.filter test := by simp [kept,test,iy]
    have used := spent y _ eq
    have prior : y.n ≤ t + pre.length := after.1
    omega
  have unchanged : kept = tail := by
    apply List.filter_eq_self.mpr
    intro x m
    apply Classical.byContradiction; intro no
    have e : x ∈ evacuated := List.mem_filter.mpr ⟨m,by simp [no]⟩
    rw [empty] at e
    contradiction
  rw [unchanged] at insideOpt spent
  refine ⟨pre,tail,rfl,⟨prefixOk,fun x m => ⟨perm x (List.mem_append_left _ m),out x m⟩,?_⟩,
    insideOpt,spent⟩
  have := insideOpt.2.2
  omega

/-- A permitted witness at the initial budget forces a nonempty block. -/
theorem starts (opt : Best t A xs) {x : Tree q} (p : A x) (h : x.n ≤ t) :
    ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil =>
    have ok : TreeLegal t [x] := ⟨h,by simp,trivial⟩
    have cap := (peakSpec t A).2 _ ok (by simpa [Permit] using p)
    rw [← opt.2.2] at cap
    contradiction
  | cons y ys => exact ⟨y,ys,rfl⟩

/-- A nonempty optimal block with its full-size first term. -/
def Block (t : Nat) (A : Tree q → Prop) (xs : List (Tree q)) : Prop :=
  Best t A xs ∧ ∃ y ys, xs = y :: ys ∧ y.n = t

theorem block (expand : Extends A) (opt : Best t A xs) {x : Tree q}
    (p : A x) (h : x.n ≤ t) : Block t A xs := by
  obtain ⟨y,ys,eq⟩ := starts opt p h
  exact ⟨opt,y,ys,eq,full expand opt y ys eq⟩

/-- The two best blocks with the permitted classes rewritten. -/
theorem cut {H L : Tree q → Prop}
    (ideal : ∀ x y : Tree q, Nonempty (Embedding x y) → I y → I x)
    (afford : Affordable t A I) (outside : Outside A I = H) (inside : Inside A I = L)
    (expand : Extends L) (opt : Best t A xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t H pre ∧ Best (t + peak t H) L tail := by
  subst H L
  obtain ⟨pre,tail,eq,h,k,_⟩ := separate ideal afford expand opt
  exact ⟨pre,tail,eq,h,k⟩

#print axioms separate
end TreeThree.Phase
