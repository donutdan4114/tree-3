import TreeThree.WeakPathsBase

/-! Count paths and nonpaths separately from the turn of the first path.
At this turn we can extend the earlier nonpath play by any set of distinct
affordable labels whose trees enter later terms. Two separate such sets
suffice for the three sharp cases. -/
namespace TreeThree.WeakPaths
open TreeResearch GlobalExchange
open NativeBranches (Enters constructorLaw)
open NativeComb (Mono leaf compose ident)
open CompilerMarkers (pair pairKids pairLaw sizePair embSize)
open MarkerRank (stem unary intoStem)
open GreenStem (Run path branch code pathSize codeSize)
open Sorted (Triple ordered below cost Play)


variable {a b c d e f : Nat} {X Y : Mono}

theorem pathMono (h : a ≤ b) : Enters (path a) (path b) := by
  induction h with
  | refl => exact ident _
  | step _ ih => exact compose ih (intoStem 1 _)

structure Chart (P : Mono → Prop) where
  body : Triple → Mono
  valid : Triple → Prop
  rel : Triple → Triple → Prop
  less : ∀ {x y}, rel x y → below x y
  mono : ∀ {x y}, valid x → valid y → rel x y → Enters (body x) (body y)
  repr : ∀ {X}, P X → ∃ x, valid x ∧ 3+cost x ≤ X.nodes.length ∧ Same (body x) X

variable {P : Mono → Prop} (C : Chart P)

def Chart.Play (d : Nat) (xs : List Triple) :=
  Legal C.rel cost d xs ∧ ∀ x ∈ xs, C.valid x

/-- A partner plus one bit recovers the original tree up to isomorphism. -/
def Chart.Covers (d : Nat) :=
  ∃ recover : Bool → Triple → Mono, ∀ X, P X → ¬ Enters (path (d+2)) X →
    ∃ i x, C.valid x ∧ cost x ≤ d ∧ Enters (C.body x) X ∧ Same (recover i x) X

private theorem prefixPlay {xs : List Mono} (ok : Run (3+d) xs) (all : ∀ X ∈ xs, P X) :
    ∃ us, C.Play d us ∧ us.length = xs.length ∧
      ∀ x ∈ us, ∃ X ∈ xs, Same (C.body x) X := by
  induction xs generalizing d with
  | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,by simp⟩
  | cons X xs ih =>
    obtain ⟨x,v,le,s⟩ := C.repr (all X (.head _))
    obtain ⟨us,g,n,rep⟩ := ih (d:=d+1) ok.2.2 (fun _ m => all _ (.tail _ m))
    refine ⟨x::us,⟨⟨Nat.le_of_add_le_add_left (le.trans ok.1),?_,g.1⟩,?_⟩,by simp [n],?_⟩
    · intro y m r
      obtain ⟨Y,h,t⟩ := rep y m
      exact ok.2.1 _ h (compose s.2 (compose (C.mono v (g.2 y m) r) t.1))
    · intro y m
      rcases List.mem_cons.mp m with rfl|h
      · exact v
      exact g.2 y h
    intro y m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,.head _,s⟩
    obtain ⟨Y,k,t⟩ := rep y h
    exact ⟨Y,.tail _ k,t⟩

private theorem sortedLegal {us : List Triple} (nd : us.Nodup)
    (le : ∀ u ∈ us, cost u ≤ d)
    (order : us.Pairwise (fun x y => cost y ≤ cost x)) :
    Legal C.rel cost d us := by
  induction us generalizing d with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,g⟩ := List.pairwise_cons.mp order
    refine ⟨le x (.head _),?_,ih nd (fun _ m => Nat.le.step (le _ (.tail _ m))) g⟩
    intro y m r
    have cmp := C.less r
    have upper := hi y m
    unfold below at cmp
    unfold cost at upper
    have eq : x = y := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    exact no (eq.symm ▸ m)

/-- Extend a prefix by the whole set of affordable witnesses, in decreasing cost. -/
theorem extend {pre tail : List Mono} {us : List Triple} {Q : Nat}
    (bound : ∀ ws, C.Play d ws → d+ws.length+1 ≤ Q)
    (ok : Run (3+d) (pre++tail)) (all : ∀ X ∈ pre, P X)
    (nd : us.Nodup)
    (rep : ∀ u ∈ us, C.valid u ∧ cost u ≤ d+pre.length ∧
      ∃ X ∈ tail, Enters (C.body u) X) :
    d+pre.length+us.length+1 ≤ Q := by
  obtain ⟨front,_,cross⟩ := splitLegal ok
  obtain ⟨ps,play,len,pick⟩ := prefixPlay C front all
  let rank := fun x y : Triple => decide (cost y ≤ cost x)
  let vs := us.mergeSort rank
  have perm : vs.Perm us := List.mergeSort_perm us rank
  have sorted : vs.Pairwise (fun x y => cost y ≤ cost x) := by
    have h := List.sorted_mergeSort (le:=rank)
      (by intro a b c; simp [rank]; omega) (by intro a b; simp [rank]; omega) us
    exact h.imp fun r => of_decide_eq_true r
  have later : Legal C.rel cost (d+ps.length) vs :=
    sortedLegal C (perm.symm.nodup nd)
      (fun x m => by rw [len]; exact (rep _ (perm.mem_iff.mp m)).2.1) sorted
  have big : C.Play d (ps++vs) := by
    refine ⟨DecimalExchange.join play.1 later ?_,?_⟩
    · intro x m y n r
      obtain ⟨X,h,s⟩ := pick x m
      obtain ⟨v,_,Y,k,t⟩ := rep y (perm.mem_iff.mp n)
      exact cross X h Y k (compose s.2 (compose (C.mono (play.2 _ m) v r) t))
    intro x m
    rcases List.mem_append.mp m with a|b
    · exact play.2 x a
    exact (rep x (perm.mem_iff.mp b)).1
  have := bound _ big
  rw [List.length_append,len,perm.length_eq] at this
  omega

private def Ticket (h : Nat) (recover : Bool → Triple → Mono) (xs : List Mono) (i : Bool)
    (u : Triple) :=
  C.valid u ∧ cost u ≤ h ∧ ∃ X ∈ xs, Enters (C.body u) X ∧ Same (recover i u) X

private theorem collect {h k : Nat} {xs : List Mono} (recover : Bool → Triple → Mono)
    (ok : Run k xs)
    (all : ∀ X ∈ xs, (∃ a < 3+h, Same (path a) X) ∨
      ∃ i u, C.valid u ∧ cost u ≤ h ∧ Enters (C.body u) X ∧ Same (recover i u) X) :
    ∃ as us vs, xs.length = (as : List Nat).length + (us : List Triple).length +
        (vs : List Triple).length ∧
      as.Nodup ∧ us.Nodup ∧ vs.Nodup ∧
      (∀ a ∈ as, a < 3+h ∧ ∃ X ∈ xs, Same (path a) X) ∧
      (∀ u ∈ us, Ticket C h recover xs false u) ∧ (∀ v ∈ vs, Ticket C h recover xs true v) := by
  induction xs generalizing k with
  | nil => exact ⟨[],[],[],rfl,.nil,.nil,.nil,by simp,by simp,by simp⟩
  | cons X xs ih =>
    obtain ⟨as,us,vs,len,ad,ud,vd,pa,pu,pv⟩ := ih ok.2.2 (fun _ m => all _ (.tail _ m))
    have fresh {Z} (a : Same Z X) : ¬ ∃ Y ∈ xs, Same Z Y := by
      rintro ⟨Y,m,b⟩
      exact ok.2.1 _ m (compose a.2 b.1)
    have keep (a) (m : a ∈ as) : a < 3+h ∧ ∃ Y ∈ X::xs, Same (path a) Y := by
      obtain ⟨le,Y,q,b⟩ := pa a m
      exact ⟨le,Y,.tail _ q,b⟩
    have carry {i u} (hit : Ticket C h recover xs i u) : Ticket C h recover (X::xs) i u := by
      obtain ⟨v,le,Y,q,b⟩ := hit
      exact ⟨v,le,Y,.tail _ q,b⟩
    have keepU (u) (m : u ∈ us) := carry (pu u m)
    have keepV (v) (m : v ∈ vs) := carry (pv v m)
    rcases all X (.head _) with ⟨a,le,b⟩|⟨i,u,v,le,e,b⟩
    · refine ⟨a::as,us,vs,by simp only [List.length_cons]; omega,
        List.nodup_cons.mpr ⟨fun m => fresh b (pa a m).2,ad⟩,ud,vd,?_,keepU,keepV⟩
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨le,_,.head _,b⟩
      exact keep t m
    have absent (a : Ticket C h recover xs i u) : False := by
      obtain ⟨_,_,Y,m,_,t⟩ := a
      exact fresh b ⟨Y,m,t⟩
    have new : Ticket C h recover (X::xs) i u := ⟨v,le,X,.head _,e,b⟩
    cases i
    · refine ⟨as,u::us,vs,by simp only [List.length_cons]; omega,ad,
        List.nodup_cons.mpr ⟨fun m => absent (pu _ m),ud⟩,vd,keep,?_,keepV⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact new
      exact keepU y m
    refine ⟨as,us,u::vs,by simp only [List.length_cons]; omega,ad,ud,
      List.nodup_cons.mpr ⟨fun m => absent (pv _ m),vd⟩,keep,keepU,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact new
    exact keepV y m

/-- If every normalized first-path allowance admits the two sets of
affordable partners, the ordinary endpoint at most doubles. -/
theorem paired {xs : List Mono} {Q : Nat}
    (bound : ∀ us, C.Play d us → d+us.length+1 ≤ Q)
    (cover : ∀ h, d ≤ h → C.Covers h)
    (ok : Run (3+d) xs) (all : ∀ X ∈ xs, Path X ∨ P X) :
    3+d+xs.length ≤ 2*(Q+2) := by
  obtain ⟨pre,tail,rfl,none,first⟩ := GlobalExchange.splitAt Path xs
  have good (X) (m : X ∈ pre) : P X :=
    (all X (List.mem_append_left _ m)).resolve_left (none X m)
  rcases first with rfl|⟨Y,ys,rfl,k,s⟩
  · rw [List.append_nil] at ok ⊢
    obtain ⟨us,p,l,_⟩ := prefixPlay C ok good
    have := bound _ p
    omega
  let h := d+pre.length
  have later : Run (3+h) (Y::ys) := by
    unfold h
    rw [←Nat.add_assoc]
    exact (splitLegal ok).2.1
  have le : k < 3+h := by
    have fit := (embSize s.1).trans later.1
    rw [pathSize] at fit
    omega
  obtain ⟨recov,hit⟩ := cover h (Nat.le_add_right d _)
  have test (X) (m : X ∈ Y::ys) : (∃ a < 3+h, Same (path a) X) ∨
      ∃ i u, C.valid u ∧ cost u ≤ h ∧ Enters (C.body u) X ∧ Same (recov i u) X := by
    rcases List.mem_cons.mp m with rfl|mem
    · exact .inl ⟨k,le,s⟩
    have no : ¬ Enters (path (h+2)) X :=
      fun e => later.2.1 X mem (compose s.2 (compose (pathMono (by omega)) e))
    rcases all X (List.mem_append_right _ (.tail _ mem)) with ⟨a,t⟩|hP
    · exact .inl ⟨a,by
        by_contra bad
        exact no (compose (pathMono (by omega)) t.1),t⟩
    exact .inr (hit X hP no)
  obtain ⟨as,us,vs,len,ad,ud,vd,pa,pu,pv⟩ := collect C recov later test
  have pathBound : as.length ≤ 3+h := by
    have sub : as ⊆ List.range (3+h) := fun _ m => List.mem_range.mpr (pa _ m).1
    simpa using (ad.subperm sub).length_le
  have each {us : List Triple} {i : Bool} (nd : us.Nodup)
      (a : ∀ u ∈ us, Ticket C h recov (Y::ys) i u) : h+us.length+1 ≤ Q := by
    apply extend C bound ok good nd
    intro u m
    obtain ⟨v,le,X,k,e,_⟩ := a _ m
    exact ⟨v,le,X,k,e⟩
  have l := each ud pu
  have r := each vd pv
  rw [List.length_append,len]
  unfold h at *
  omega

#print axioms paired
end TreeThree.WeakPaths
