import TreeThree.RayCode

/-! An ordered correspondence between the original three-colour history
and an optimal play in the first residual triple game. A single choice of
colours and fixed frame works throughout the block. -/
noncomputable section
namespace TreeThree.StarBridge

open TreeResearch GlobalExchange FundingShapes EJ
open NativeBranches (real)
open ProfileTrees (E)
open QuadPhase (Trio Play Match cost place erase code root)
open TrioMore (LargeTriple Three triple)
open TreeThree.Trio (initial)
open FriedmanOrderBridge (TREE)
open MultiOrder (mono flat paint)
open OpeningEquivalence (includeTree)
open Shift (Payload)

variable {w : Bi} {t : Nat} {d : Fin 3} {a : Fin 2}
  {x y : Trio} {xs : List Trio} {ys : List Small.Bi} {moves : List (Tree 3)}

abbrev Same {q : Nat} (X Y : Tree q) := E X Y ∧ E Y X

def restore (d : Fin 3) (a : Fin 2) (U : Small.Bi) : Tree 3 :=
  includeTree d (paint a 1 U)

private theorem restorePaint (d : Fin 3) (a : Fin 2) (U : Small.Bi) :
    restore d a (paint a 1 U) = includeTree d U := by
  have eq : (fun i => MultiOrder.swap a 1 (MultiOrder.swap a 1 (U.colour i))) =
      U.colour := funext (fun _ => MultiOrder.swapSwap ..)
  change includeTree d (OpeningEquivalence.labels U
    (fun i => MultiOrder.swap a 1 (MultiOrder.swap a 1 (U.colour i)))) = _
  rw [eq]
  rfl

private theorem restoreOrder (d : Fin 3) (a : Fin 2) (U V : Small.Bi) :
    E (restore d a U) (restore d a V) ↔ E U V := by
  apply (OpeningEquivalence.includeOrder _ _ _).trans
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.f,e.inj,fun i => MultiOrder.swapInj (e.label i),e.infimum⟩⟩
  rintro ⟨e⟩
  exact ⟨⟨e.f,e.inj,fun i => congrArg (MultiOrder.swap a 1) (e.label i),e.infimum⟩⟩

/-- Include the three unlabelled arms in the fixed frame and undo the
two-colour normalization of the optimal history. -/
def image (d : Fin 3) (a : Fin 2) (w : Bi) (x : Trio) : Tree 3 :=
  restore d a (code w x)

theorem imageSize (d : Fin 3) (a : Fin 2) (s : Payload w) (x : Trio) :
    (image d a w x).n = 5 + cost x := by
  change (root w (place x)).nodes.length = _
  rw [QuadPhase.rootSize s,QuadPhase.placeSize]

private theorem codeOrder (s : Payload w) : E (code w x) (code w y) ↔ Match x y := by
  refine ⟨fun e => QuadPhase.placeOrder (QuadPhase.matchRoot s (QuadPhase.placePlain y) e),?_⟩
  rintro ⟨p,inj,h⟩
  apply (NativeBranches.exact ..).mp
  apply MixedOrder.frameEnter
  refine ⟨p,inj,?_⟩
  intro i
  obtain ⟨_,u,_⟩ := NativeAddresses.isomorphism (mono (1 : Fin 2) (x i))
  obtain ⟨v,_⟩ := NativeAddresses.isomorphism (mono (1 : Fin 2) (y (p i)))
  obtain ⟨e⟩ := (MultiOrder.monoOrder (1 : Fin 2) _ _).mpr (h i)
  exact (NativeBranches.exact ..).mpr ⟨v.comp (e.comp u)⟩

theorem imageOrder (d : Fin 3) (a : Fin 2) (s : Payload w) :
    E (image d a w x) (image d a w y) ↔ Match x y :=
  (restoreOrder d a _ _).trans (codeOrder s)

private theorem placeErase {f : Fin 3 → Bi} (p : QuadPhase.Plain f) (i : Fin 3) :
    Same (real (place (erase f) i)) (real (f i)) := by
  have eq : mono (1 : Fin 2) (erase f i) = real (f i) := by
    have lab : (fun _ : Fin (real (f i)).n => (1 : Fin 2)) =
        (real (f i)).colour := funext (fun j => (QuadPhase.plainOnly (p i) j).symm)
    change OpeningEquivalence.labels (real (f i)) (fun _ => (1 : Fin 2)) = _
    rw [lab]
    rfl
  rw [place,eq]
  obtain ⟨u,v,_⟩ := NativeAddresses.isomorphism (real (f i))
  exact ⟨⟨v⟩,⟨u⟩⟩

private theorem recode {f : Fin 3 → Bi} {U : Small.Bi}
    (p : QuadPhase.Plain f) (e : MarkedNext.SameTree (root w f) U) :
    Same (code w (erase f)) U := by
  constructor
  · apply ProfileTrees.law.trans _ e.1
    exact (NativeBranches.exact ..).mp (MixedOrder.frameEnter
      ⟨id,Function.injective_id,fun i => (NativeBranches.exact ..).mpr (placeErase p i).1⟩ _)
  apply ProfileTrees.law.trans e.2
  exact (NativeBranches.exact ..).mp (MixedOrder.frameEnter
    ⟨id,Function.injective_id,fun i => (NativeBranches.exact ..).mpr (placeErase p i).2⟩ _)

private theorem member {ys : List Small.Bi}
    (links : List.Forall₂ (fun u v => Same (code w u) v) xs ys) (m : x ∈ xs) :
    ∃ T ∈ ys, Same (code w x) T := by
  induction links with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,h⟩
    obtain ⟨T,l,k⟩ := ih m
    exact ⟨T,.tail _ l,k⟩

private theorem unpack (s : Payload w) (ok : TreeLegal (t+5) ys)
    (all : ∀ T ∈ ys, LargeTriple w T) :
    ∃ xs, Play t xs ∧ (∀ x ∈ xs, Three x) ∧ xs.length = ys.length ∧
      List.Forall₂ (fun x U => Same (code w x) U) xs ys := by
  induction ys generalizing t with
  | nil => exact ⟨[],trivial,by simp,rfl,.nil⟩
  | cons T ys ih =>
    obtain ⟨f,p,b,e⟩ := (TrioMore.largeTripleIff s).mp (all T (.head _))
    obtain ⟨xs,leg,h,len,links⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    have tag := recode p e
    refine ⟨erase f :: xs,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨b,h⟩,
      by simp only [List.length_cons,len],.cons tag links⟩
    · have fit : (root w f).nodes.length ≤ t+5 := e.size.le.trans ok.1
      rw [QuadPhase.rootSize s] at fit
      rw [QuadPhase.eraseSize]
      omega
    intro x m hit
    obtain ⟨U,l,k⟩ := member links m
    exact ok.2.1 U l (ProfileTrees.law.trans tag.2
      (ProfileTrees.law.trans ((codeOrder s).mpr hit) k.1))

private theorem recolour (d : Fin 3) (a : Fin 2)
    (h : List.Forall₂ (fun x U => Same (code w x) U) xs ys) :
    List.Forall₂ (fun x T => Same (image d a w x) T) xs (ys.map (restore d a)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨(restoreOrder d a _ _).mpr h.1,(restoreOrder d a _ _).mpr h.2⟩ ih

private theorem transfer (d : Fin 3) (a : Fin 2)
    {us : List Small.Bi} (eq : ys.map (paint a 1) = us) :
    ys.map (includeTree d) = us.map (restore d a) := by
  subst us
  rw [List.map_map]
  exact List.map_congr_left (fun U _ => (restorePaint d a U).symm)

private theorem positive : 0 < triple initial := by
  let z : Trio := fun _ => RayShape.bush 2
  have legal : Play initial [z] := by
    refine ⟨?_,by simp,trivial⟩
    simp [z,cost,initial]
  exact (TrioMore.tripleSpec initial).2 [z] legal (by simp [Three,z])

/-- The upper-case history splits at the first residual triple.
All subsequent triples in this block occur at their corresponding
positions under the same map, up to mutual embedding. -/
theorem block (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ z xs, Play initial (z::xs) ∧ (∀ v ∈ z::xs, Three v) ∧
      (z::xs).length = triple initial ∧
      ∃ (d : Fin 3) (a : Fin 2) (w : Bi), Payload w ∧
      ∃ (pre : List (Tree 3)) (T : Tree 3) (row post : List (Tree 3)),
        moves = pre ++ ((T::row) ++ post) ∧ pre.length = 844424930131971 ∧
        List.Forall₂ (fun x U => Same (image d a w x) U) (z::xs) (T::row) ∧
        moves[844424930131971]? = some T ∧ Same (image d a w z) T := by
  obtain ⟨first,d,ys,a,front,tail,last,p,Y,w,mv,_,_,u,r,_,sz,layout,_,_⟩ :=
    Eleven.optimal legal opt
  obtain ⟨L,M,qs,ts,rest,_,rfl,_,_,_,_,_,_,_,num,_,best,_⟩ := layout
  rw [WeakExact.value] at num best
  obtain ⟨one,two,three,rfl,x,_,_,_,_,_⟩ :=
    TreeThree.Trio.stages (t:=initial) r.payload (by decide) best
  obtain ⟨band,after,rfl,b,_⟩ := TrioMore.cutThick r.payload
    (by decide : 31 ≤ initial+5) x.1
  obtain ⟨zs,leg,all,len,ln⟩ := unpack (t:=initial) r.payload b.1 b.2.1
  have n := len.trans (b.2.2.trans (TrioMore.tripleEq r.payload initial))
  have links := recolour d a ln
  let pre := first :: (front ++ L :: M :: qs).map (restore d a)
  let post := (after ++ two ++ three ++ rest ++ last.map (mono 1)).map (restore d a)
  have split : moves = pre ++ (band.map (restore d a) ++ post) := by
    rw [mv,transfer d a u]
    simp only [pre,post,List.map_cons,List.map_append,List.cons_append,List.append_assoc]
  have size : pre.length = 844424930131971 := by
    simp only [pre,List.length_cons,List.length_map,List.length_append,sz,num]
  generalize band.map (restore d a) = row at split links
  cases links with
  | nil => exact (Nat.ne_of_gt positive n.symm).elim
  | @cons z T xs ts e tail =>
    refine ⟨z,xs,leg,all,n,d,a,w,r.payload,pre,T,ts,post,split,size,.cons e tail,?_,e⟩
    rw [split,List.getElem?_append_right (by omega),size,Nat.sub_self]
    rfl


theorem actual (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ z xs, Play initial (z::xs) ∧ (∀ v ∈ z::xs, Three v) ∧
      (z::xs).length = triple initial ∧
      ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T : Tree 3), Payload w ∧
        moves[844424930131971]? = some T ∧ Same (image d a w z) T := by
  obtain ⟨z,xs,leg,all,n,d,a,w,s,_,T,_,_,_,_,_,pos,e⟩ := block legal opt
  exact ⟨z,xs,leg,all,n,d,a,w,T,s,pos,e⟩

theorem imageShape (d : Fin 3) (a : Fin 2) (s : Payload w) :
    Same (image d a w x) (image d a w y) ↔ TrioNext.shape x = TrioNext.shape y := by
  rw [TrioNext.shapeEq,Same,imageOrder d a s,imageOrder d a s]

/-- Any theorem identifying the first shape of all optimal Three plays
therefore identifies turn 844424930131972 in every original optimum. -/
theorem forced (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3)
    (must : ∀ z xs, Play initial (z::xs) → (∀ v ∈ z::xs, Three v) →
      (z::xs).length = triple initial → TrioNext.shape z = TrioNext.shape x) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T : Tree 3), Payload w ∧
        moves[844424930131971]? = some T ∧ Same (image d a w x) T := by
  obtain ⟨z,xs,leg,all,n,d,a,w,T,s,pos,e⟩ := actual legal opt
  have h := (imageShape d a s).mpr (must z xs leg all n)
  exact ⟨d,a,w,T,s,pos,ProfileTrees.law.trans h.2 e.1,ProfileTrees.law.trans e.2 h.1⟩

#print axioms imageSize
#print axioms imageOrder
#print axioms block
#print axioms actual
#print axioms imageShape
#print axioms forced
end TreeThree.StarBridge
end
