import TreeThree.FanTags

/-! A binary list of fixed length, with positions labelled by a padded fork.
The two lengths on either side of its fork sum to a constant. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf ident compose leafAt)
open NativeBranches (graft real Enters forcedDive)
open CompilerMarkers (pair pairKids pairLaw enterChild embSize sizePair
  listCode listReflect containsBar)
open MarkerRank (stem stemSize intoStem)
variable {d j : Nat} {A B C X Y : Mono} {f g : Fin d → Fin d × Mono}

def Wide (T : Mono) : Prop := ∃ n ≥ 4, ∃ kids : Fin n → Mono, T = graft 0 kids

private def ticket (d : Nat) (A : Mono) (i : Fin d) :=
  stem i.val (pair (stem (2*d-i.val) A) leaf)

private def entry (d : Nat) (A : Mono) (u : Fin d × Mono) :=
  pair (ticket d A u.1) u.2

def header (d : Nat) (A B : Mono) (f : Fin d → Fin d × Mono) : Mono :=
  listCode B (List.ofFn (fun i => entry d A (f i)))

private theorem ticketSize (A : Mono) (i : Fin d) :
    (ticket d A i).nodes.length = 2*d + A.nodes.length + 2 := by
  rw [ticket,stemSize,sizePair,stemSize,show leaf.nodes.length = 1 by rfl]
  omega

private theorem ticketIn (A : Mono) (i : Fin d) : Enters A (ticket d A i) :=
  compose (enterChild A (pairKids (stem (2*d-i.val) A) leaf) 0 (intoStem _ _))
    (intoStem _ _)

private theorem ticketOrder {i k : Fin d}
    (cmp : Enters (ticket d A i) (ticket d A k)) : k.val ≤ i.val := by
  have below := compose (intoStem i.val (pair (stem (2*d-i.val) A) leaf)) cmp
  have fit := embSize (BinaryFunding.peel k.val _ _ _ below)
  rw [sizePair,sizePair,stemSize,stemSize] at fit
  omega

private theorem ticketEq {i k : Fin d}
    (cmp : Enters (ticket d A i) (ticket d A k)) : i=k := by
  have e : Enters (ticket d A k) (ticket d A i) :=
    (NativeBranches.exact ..).mpr (TrioNext.reverse ((NativeBranches.exact ..).mp cmp)
      ((ticketSize A i).trans (ticketSize A k).symm))
  exact Fin.ext (Nat.le_antisymm (ticketOrder e) (ticketOrder cmp))

private theorem entryReflect {u v : Fin d × Mono}
    (safe : ¬ Enters A v.2) (cmp : Enters (entry d A u) (entry d A v)) :
    u.1 = v.1 ∧ Enters u.2 v.2 := by
  rcases (pairLaw ..).mp cmp with ⟨e,p⟩|⟨e,_⟩|e|e
  · exact ⟨ticketEq e,p⟩
  · exact (safe (compose (ticketIn A u.1) e)).elim
  · have := embSize e
    rw [sizePair,ticketSize,ticketSize] at this
    omega
  · exact (safe (compose (enterChild A (pairKids _ u.2) 0 (ticketIn A u.1)) e)).elim

private theorem widePair (w : Wide B) (x : ¬ Enters B X) (y : ¬ Enters B Y) :
    ¬ Enters B (pair X Y) := by
  obtain ⟨n,hn,kids,rfl⟩ := w
  intro e
  obtain ⟨i,h⟩ := forcedDive _ _ kids (pairKids X Y) (by omega) e
  unfold pairKids at h
  split at h
  · exact x h
  exact y h

private theorem wideStem (w : Wide B) (x : ¬ Enters B X) (n : Nat) :
    ¬ Enters B (stem n X) := by
  obtain ⟨m,hm,kids,rfl⟩ := w
  induction n with
  | zero => exact x
  | succ n ih =>
    intro e
    obtain ⟨_,h⟩ := forcedDive _ _ kids _ (by omega : 1 < m) e
    exact ih h

private theorem entryMiss (wb : Wide B) (ab : Enters A B) (ba : ¬ Enters B A)
    {u : Fin d × Mono} (safe : ¬ Enters A u.2) : ¬ Enters B (entry d A u) := by
  have no : ¬ Enters B leaf := fun e => ba (compose e (leafAt _))
  exact widePair wb (wideStem wb (widePair wb (wideStem wb ba _) no) _)
    (fun e => safe (compose ab e))

private theorem listMiss (w : Wide C) (cb : ¬ Enters C B) {xs : List Mono}
    (all : ∀ x ∈ xs, ¬ Enters C x) : ¬ Enters C (listCode B xs) := by
  induction xs with
  | nil => exact cb
  | cons x xs ih =>
    exact widePair w (all x (.head _)) (ih (fun z m => all z (.tail _ m)))

private theorem listLow (hd : 5 ≤ d) (lb : Low d j B) {xs : List Mono}
    (all : ∀ x ∈ xs, Low d j x) : Low d j (listCode B xs) := by
  induction xs with
  | nil => exact lb
  | cons x xs ih =>
    exact Low.pair hd (all x (.head _)) (ih (fun z m => all z (.tail _ m)))

theorem headerLow (hd : 7 ≤ d) (la : Low d j A) (lb : Low d j B)
    (lf : ∀ i, Low d j (f i).2) : Low d j (header d A B f) := by
  have big : 5 ≤ d := by omega
  apply listLow big lb
  intro x m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact Low.pair big (Low.stem big (Low.pair big (Low.stem big la _)
    (Low.small big BinaryBudget.binaryLeaf)) _) (lf i)

theorem headerRank (hd : 7 ≤ d) (wb : Wide B) (wc : Wide C)
    (ab : Enters A B) (ba : ¬ Enters B A) (bc : Enters B C) (cb : ¬ Enters C B)
    (hf : ∀ i, ¬ Enters A (f i).2) :
    Enters B (header d A B f) ∧ ¬ Enters C (header d A B f) ∧
      B.nodes.length < (header d A B f).nodes.length := by
  refine ⟨containsBar _ _, listMiss wc cb ?_,?_⟩
  · intro x m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact fun e => entryMiss wb ab ba (hf i) (compose bc e)
  · unfold header
    generalize he : List.ofFn (fun i => entry d A (f i)) = xs
    have len : xs.length = d := by rw [←he,List.length_ofFn]
    cases xs with
    | nil => rw [List.length_nil] at len; omega
    | cons x xs =>
      have le := embSize (containsBar B xs)
      rw [listCode,sizePair]
      omega

private theorem aligned {xs ys : List Mono} (s : NativeWQO.Sub Enters xs ys) :
    xs.length ≤ ys.length ∧ (xs.length = ys.length → List.Forall₂ Enters xs ys) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => .nil⟩
  | skip _ ih =>
    rw [List.length_cons]
    exact ⟨by omega,fun h => by omega⟩
  | take e _ ih =>
    rw [List.length_cons,List.length_cons]
    exact ⟨by omega,fun h => .cons e (ih.2 (by omega))⟩

theorem headerReflect (wb : Wide B) (ab : Enters A B) (ba : ¬ Enters B A)
    (hg : ∀ i, ¬ Enters A (g i).2) (e : Enters (header d A B f) (header d A B g)) :
    ∀ i, (f i).1 = (g i).1 ∧ Enters (f i).2 (g i).2 := by
  have s := listReflect B _ _ (fun z m => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact entryMiss wb ab ba (hg i)) e
  have eq := (aligned s).2 (by simp)
  intro i
  have h := (List.forall₂_iff_get.mp eq).2 i.val (by simp) (by simp)
  simp only [List.get_eq_getElem,List.getElem_ofFn,Fin.eta] at h
  exact entryReflect (hg i) h

private theorem listPrice (B : Mono) (xs : List Mono) :
    (listCode B xs).nodes.length =
      B.nodes.length + (xs.map (fun s => 1+s.nodes.length)).sum := by
  induction xs with
  | nil => simp [listCode]
  | cons x xs ih =>
    rw [listCode,sizePair,ih,List.map_cons,List.sum_cons]
    omega

theorem headerExact (d : Nat) (A B : Mono) (f : Fin d → Fin d × Mono) :
    (header d A B f).nodes.length =
      (∑ i, (f i).2.nodes.length) + d*(2*d+A.nodes.length+4) + B.nodes.length := by
  rw [header,listPrice,List.map_ofFn,List.sum_ofFn]
  have one (i : Fin d) : 1+(entry d A (f i)).nodes.length =
      (f i).2.nodes.length + (2*d+A.nodes.length+4) := by
    rw [entry,sizePair,ticketSize]
    omega
  simp only [Function.comp_apply,one,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem headerSize (d : Nat) (A B : Mono) (f : Fin d → Fin d × Mono) :
    (header d A B f).nodes.length ≤
      (∑ i, (f i).2.nodes.length) + (d+2)^2*(A.nodes.length+B.nodes.length+1)*10 := by
  rw [headerExact,Nat.add_assoc]
  apply Nat.add_le_add_left
  ring_nf
  omega

#print axioms headerLow
#print axioms headerRank
#print axioms headerReflect
#print axioms headerExact
#print axioms headerSize
end TreeThree.FanCut
