import TreeThree.Plant
import TreeThree.Oriented

/-! In every optimum the last pure colour starts exactly at W.
The exchange in GlobalExchange.affordableHistory preserves the first
pure tree. Optimality forces this tree to use the full new budget. -/
namespace TreeThree.Blocks
open TreeResearch StandardTree GlobalExchange MultiOrder

variable {q t r : Nat}

private theorem affordable (c : Fin q) (pre : List (Tree q)) (y : Tree q) (rest : List (Tree q))
    (play : TreeLegal t (pre++y::rest)) (out : ∀ x∈pre, ¬ Only c x) (hy : Only c y)
    (cheap : ∀ x∈y::rest, ¬ Only c x → x.n≤t+pre.length)
    (opt : (pre++y::rest).length = peak t (fun T => ¬Only c T) +
      peak (t+peak t (fun T => ¬Only c T)) (fun _ : Tree 1 => True)) :
    y.n = t+peak t (fun T => ¬Only c T) := by
  let I := Only c
  let A (_ : Tree q) := True
  let tail := y::rest
  have perm : Permit A (pre++tail) := fun _ _ => trivial
  have closed := ideal c
  rw [← outside c,← purePeak c] at opt
  classical
  let o := peak t (Outside A I)
  let v := peak (t+o) (Inside A I)
  change (pre++tail).length = o+v at opt
  obtain ⟨prefixOk,after,cross⟩ := splitLegal play
  let test (x : Tree q) := decide (I x)
  let evacuated := tail.filter (fun x => !(test x))
  let kept := tail.filter test
  have fits : ∀ x∈tail, test x=false → x.n≤t+pre.length :=
    fun x hx neg => cheap x hx (by simpa [test] using neg)
  have sorted := DecimalExchange.moveOutsidersFirst
    (R:=fun x y : Tree q => Nonempty (Embedding x y)) (cost:=Tree.n) test
    (fun x y e h => by simpa [test] using closed x y e (of_decide_eq_true h)) after fits
  obtain ⟨evOk,keepOk,_⟩ := splitLegal (xs:=evacuated) (ys:=kept) sorted.1
  have outLegal : TreeLegal t (pre++evacuated) :=
    DecimalExchange.join prefixOk evOk (fun x hx y hy => cross x hx y (List.mem_filter.mp hy).1)
  have bound : (pre++evacuated).length≤o := (peakSpec t (Outside A I)).2 _ outLegal (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact ⟨perm x (List.mem_append_left _ a),out x a⟩
    · have both := List.mem_filter.mp b
      exact ⟨perm x (List.mem_append_right _ both.1),by simpa [test] using both.2⟩)
  have legalIn : TreeLegal (t+o) kept := relax keepOk (by simp at bound; omega)
  have keptPure : Permit I kept := by
    intro x hx
    have both := List.mem_filter.mp hx
    exact of_decide_eq_true both.2
  have boundIn : kept.length≤v := (peakSpec _ (Inside A I)).2 _ legalIn
    (fun x m => ⟨trivial,keptPure x m⟩)
  have len : evacuated.length+kept.length=tail.length := by simpa using sorted.2
  have eq : kept.length = v := by
    simp only [List.length_append] at opt bound
    omega
  have split : kept = y::(rest.filter test) := by simp [kept,tail,test,I,hy]
  rw [split] at eq legalIn keptPure
  have len' : (y::rest.filter test).length = peak (t+o) (fun _ : Tree 1 => True) := by
    rw [eq]
    exact purePeak c _
  rw [← outside c]
  exact Plant.full legalIn keptPure len'

theorem boundary {pre : List (Tree (r+2))} {y : Tree (r+2)} {rest : List (Tree (r+2))}
    (play : TreeLegal 2 (pre++y::rest)) (allowed : Permit (fun T => ¬Only (designated r) T) pre)
    (pures : ∀ k, k≠designated r → ∃ p∈pre, Only k p) (pureY : Only (designated r) y)
    (opt : 2+(pre++y::rest).length=W r+peak (W r) (fun _ : Tree 1 => True)) :
    2+pre.length = W r ∧ y.n = W r ∧ Permit (Only (designated r)) (y::rest) := by
  classical
  obtain ⟨prior,post,cross⟩ := splitLegal play
  have late : ¬2*(2+pre.length)≤W r := fun d => Nat.ne_of_lt (Oriented.early play pures pureY d) opt
  have cheap : ∀ x∈y::rest, ¬ Only (designated r) x → x.n≤2+pre.length := by
    intro x h m
    exact Nat.le_of_not_gt (fun b => late (MultiGlobal.doubling _ prior allowed m
      (fun a k => cross a k x h) (Nat.le_of_lt b)))
  have size : y.n = W r := by
    apply affordable _ pre y rest play allowed pureY cheap
    unfold W at opt
    omega
  have cap := (peakSpec 2 (fun T => ¬Only (designated r) T)).2 pre prior allowed
  have lo : 2+pre.length ≤ W r := Nat.add_le_add_left cap _
  have hi : y.n ≤ 2+pre.length := post.1
  refine ⟨by omega,size,?_⟩
  intro x h
  apply Classical.byContradiction
  intro outsideX
  have one : TreeLegal (2+pre.length) [x] := ⟨cheap x h outsideX,by simp,trivial⟩
  have longer := DecimalExchange.join prior one (by
    intro a b z k
    obtain rfl := List.mem_singleton.mp k
    exact cross a b z h)
  have bad := (peakSpec 2 (fun T => ¬Only (designated r) T)).2 _ longer (by
    intro z m
    rcases List.mem_append.mp m with a|a
    · exact allowed z a
    obtain rfl := List.mem_singleton.mp a
    exact outsideX)
  simp only [List.length_append,List.length_cons,List.length_nil] at bad
  unfold W at size
  omega

theorem all {xs : List (Tree (r+2))} (ok : TreeLegal 2 xs)
    (opt : 1 + xs.length = TREE (r+3)) :
    ∃ a pre y rest, xs.map (paint a (designated r)) = pre++y::rest ∧
    TreeLegal 2 pre ∧ Permit (fun T => ¬Only (designated r) T) pre ∧
    2+pre.length = W r ∧ y.n = W r ∧ TreeLegal (W r) (y::rest) ∧
    Permit (Only (designated r)) (y::rest) ∧
    (y::rest).length = peak (W r) (fun _ : Tree 1 => True) := by
  have eq := MultiGlobal.global r
  obtain ⟨a,ys,painted,legal,len,kind⟩ := Oriented.orient (designated r) xs ok
  have top : 2+ys.length = W r+peak (W r) (fun _ : Tree 1 => True) := by omega
  rcases kind with marked|⟨pre,y,rest,rfl,allowed,pures,pureY⟩
  · have lo : 0 < W r := by unfold W; omega
    have pos := Plant.positive (W r) lo
    have b := (peakSpec 2 (fun T => ¬Only (designated r) T)).2 _ legal marked
    unfold W at top pos
    omega
  obtain ⟨clock,size,inside⟩ := boundary legal allowed pures pureY top
  obtain ⟨first,last,_⟩ := splitLegal legal
  rw [clock] at last
  refine ⟨a,pre,y,rest,painted,first,allowed,clock,size,last,inside,?_⟩
  rw [List.length_append] at top
  omega

#print axioms boundary
#print axioms all
end TreeThree.Blocks
