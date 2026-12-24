import TreeThree.JointBridge

/-! A forced cut for triples. Moving all affordable later high terms
ahead gives an equally long play. If any move changed sides at the
cut, the first low term can now grow, gaining an extra move. -/
namespace TreeThree.TrioCutOpt
open TreeResearch GlobalExchange
open QuadPhase (Trio Play Match cost)
open TrioNext (Opt)
variable {P H : Trio → Prop} {t : Nat} {xs : List Trio}

private theorem parts {pre tail : List Trio}
    (upward : ∀ {x y}, H x → Match x y → H y)
    (opt : Opt t P (pre++tail))
    (hi : ∀ x ∈ pre, H x) (lo : ∀ y ∈ tail, ¬ H y) :
    Opt t (fun x => P x ∧ H x) pre ∧
    Opt (t+pre.length) (fun x => P x ∧ ¬ H x) tail := by
  obtain ⟨a,b,_⟩ := splitLegal opt.1
  obtain ⟨u,v⟩ := List.forall_mem_append.mp opt.2.1
  refine ⟨⟨a,fun x m => ⟨u x m,hi x m⟩,?_⟩,⟨b,fun y m => ⟨v y m,lo y m⟩,?_⟩⟩
  · intro ys p h
    by_contra! more
    have play := DecimalExchange.join (ys:=tail) p (relax b (by omega))
      (fun x m y n e => lo y n (upward (h x m).2 e))
    have cap := opt.2.2 _ play (List.forall_mem_append.mpr ⟨fun x m => (h x m).1,v⟩)
    rw [List.length_append,List.length_append] at cap
    omega
  intro ys p h
  have play := DecimalExchange.join a p (fun x m y n e => (h y n).2 (upward (hi x m) e))
  have cap := opt.2.2 _ play (List.forall_mem_append.mpr ⟨u,fun y m => (h y m).1⟩)
  rw [List.length_append,List.length_append] at cap
  omega

private theorem full {x : Trio}
    (expand : ∀ x, P x → ∃ y, P y ∧ cost y = cost x + 1 ∧ Match x y)
    (opt : Opt t P (x::xs)) : cost x = t := by
  refine le_antisymm opt.1.1 ?_
  by_contra! cheap
  obtain ⟨y,h,size,e⟩ := expand x (opt.2.1 _ List.mem_cons_self)
  have play := insertExtension (le:=Match) (w:=cost) TrioNext.law.trans opt.1
    (show cost y ≤ t by omega) e (fun f => by have := TrioNext.mono f; omega)
  have cap := opt.2.2 _ play (List.forall_mem_cons.mpr ⟨h,opt.2.1⟩)
  rw [List.length_cons] at cap
  omega

theorem cut (upward : ∀ {x y}, H x → Match x y → H y)
    (expand : ∀ x, P x → ¬ H x → ∃ y, P y ∧ ¬ H y ∧ cost y = cost x + 1 ∧ Match x y)
    (opt : Opt t P xs)
    (afford : ∀ pre y rest, xs = pre++y::rest → (∀ x ∈ pre, H x) → ¬ H y →
      ∀ x ∈ rest, H x → cost x ≤ t+pre.length) :
    ∃ pre tail, xs = pre++tail ∧ Opt t (fun x => P x ∧ H x) pre ∧
      Opt (t+pre.length) (fun x => P x ∧ ¬ H x) tail := by
  classical
  obtain ⟨pre,tail,rfl,high,start⟩ := splitAt (fun x => ¬ H x) xs
  have hi : ∀ x ∈ pre, H x := fun x m => not_not.mp (high x m)
  refine ⟨pre,tail,rfl,parts upward opt hi ?_⟩
  rcases start with rfl|⟨y,rest,rfl,low⟩
  · simp
  obtain ⟨a,b,c⟩ := splitLegal opt.1
  let test (x : Trio) := decide (¬ H x)
  let out := (y::rest).filter (fun x => !(test x))
  let kept := (y::rest).filter test
  have outside (x) (m : x ∈ out) : x ∈ y::rest ∧ H x := by
    simpa [out,test] using m
  have inside (x) (m : x ∈ kept) : x ∈ y::rest ∧ ¬ H x := by
    simpa [kept,test] using m
  have sorted := DecimalExchange.moveOutsidersFirst (R:=Match) (cost:=cost) test
    (fun x z e h => by
      simp only [test,decide_eq_true_eq] at h ⊢
      exact fun u => h (upward u e)) b (by
        intro x m h
        have u : H x := by simpa [test] using h
        rcases List.mem_cons.mp m with rfl|m
        · exact (low u).elim
        exact afford pre y rest rfl hi low x m u)
  have still (x) (m : x ∈ out++kept) : x ∈ y::rest :=
    (List.mem_append.mp m).elim (fun h => (outside x h).1) (fun h => (inside x h).1)
  have eq : (out++kept).length = (y::rest).length := sorted.2
  have perm : Opt t P ((pre++out)++kept) := by
    rw [List.append_assoc]
    refine ⟨DecimalExchange.join a sorted.1 (fun x m z n => c x m z (still z n)),?_,?_⟩
    · intro x m
      apply opt.2.1
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (still x))
    intro ys p h
    rw [List.length_append,eq,←List.length_append]
    exact opt.2.2 ys p h
  have small := (parts upward perm
    (List.forall_mem_append.mpr ⟨hi,fun x m => (outside x m).2⟩) (fun x m => (inside x m).2)).2
  have first : kept = y::rest.filter test := by simp [kept,test,low]
  rw [first] at small
  have price := full (by
    intro x h
    obtain ⟨z,u,v,p,e⟩ := expand x h.1 h.2
    exact ⟨z,⟨u,v⟩,p,e⟩) small
  rw [List.length_append] at price
  have before : cost y ≤ t+pre.length := b.1
  have empty : out = [] := List.length_eq_zero_iff.mp (by omega)
  intro x m h
  have hit : x ∈ out := List.mem_filter.mpr ⟨m,by simp [test,h]⟩
  rw [empty] at hit
  contradiction

#print axioms cut
end TreeThree.TrioCutOpt
