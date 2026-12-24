import TreeThree.FanCommon
import TreeThree.FanChart
import TreeThree.FanTags

/-! If all remaining high moves admit compact charts at the first low
turn, then all of them fit at that turn. An oversized survivor would
pay, via pruning and two-fork combs, for a longer all-low replay. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open NativeComb (Mono compose leafAt)
open NativeBranches (real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker)
open BinCode (P)
open ControlledTriple (Triple degree)
open FundingTail (source)
open BinReplay (cost)
variable {d j h t s : Nat} {p X : Mono} {S T : Tree 1}

private theorem presentEmb (e : Nonempty (Embedding S T)) :
    Enters (present S) (present T) :=
  (NativeBranches.exact ..).mpr (FinalLines.comp (BinReplay.back S)
    (FinalLines.comp e (BinReplay.forward T)))

private theorem tagHit (hd : 7 ≤ d) (hit : Enters (D d 1) p) :
    Enters (marker 3 1) p := by
  have hb : 3 ≤ d := by omega
  exact compose ((constructorLaw ..).mpr (.inl ⟨rfl, Fin.castLE hb,
    fun _ _ eq => Fin.castLE_injective hb eq, fun _ => leafAt _⟩)) hit

private theorem tagInside (hj : 2 ≤ j) (le : j ≤ d) (hit : Enters (D d 1) p)
    (part : Enters p X) (low : Low d (j-1) X) :
    Inside (classAt d j) (below d j) (real X) := by
  have a := dive (back X) low
  have b : below d j (real X) := by
    have no := a.2 (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at no
    exact no
  exact ⟨⟨⟨a.1, fun _ e => b (compose (dMono (Nat.le_succ j)) e)⟩,
           compose hit (compose part (own X))⟩, b⟩

private theorem tagPlay {xs : List (Tree 1)} (hp : Enters (marker 3 1) p)
    (fit : p.nodes.length ≤ h) (legal : TreeLegal t xs)
    (valid : ∀ Y ∈ xs, TagOK d j p h (present Y)) :
    TreeLegal (t+cost h) (xs.map (fun Y => real (tag d j p h (present Y)))) := by
  induction xs generalizing t with
  | nil => trivial
  | cons Y xs ih =>
    have head := valid Y (.head _)
    have bill := tagFee fit head
    rw [NativeAddresses.size] at bill
    refine ⟨Nat.le_trans bill (Nat.add_le_add_right legal.1 _),?_,?_⟩
    · intro T ht e
      obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp ht
      exact legal.2.1 Z hZ (BinReplay.see
        (tagReflect hp head (valid Z (.tail _ hZ)) ((NativeBranches.exact ..).mpr e)))
    · rw [show t+cost h+1=t+1+cost h by omega]
      exact ih legal.2.2 (fun y hy => valid _ (.tail _ hy))

private theorem tagPrep (hp : Enters (marker 3 1) p) (big : 4096 ≤ h)
    (ready : p.nodes.length + 10 + h/2 ≤ t) :
    ∃ ys : List Triple,
      TreeLegal t (ys.map (fun x => real (P p (source x)))) ∧ h+1+cost h < t+ys.length := by
  obtain ⟨ys,legal,len⟩ := ControlledTriple.candidate (p.nodes.length+10) (h/2)
  have bill (x : Triple) : (real (P p (source x))).n ≤ p.nodes.length+10+degree x := by
    have sz : (source x).nodes.length = 5 + degree x := TerminalAssembly.cost x
    change (P p (source x)).nodes.length ≤ _
    rw [BinCode.sizeP,sz]
    omega
  have reflects {x y : Triple} (e : Nonempty (Embedding (real (P p (source x)))
      (real (P p (source y))))) : ControlledTriple.below x y := by
    have hit := prepReflect hp (OuterReserveObstruction.avoidsStar _)
      ((NativeBranches.exact ..).mpr e)
    exact (TerminalAssembly.order _ _).mp ((NativeBranches.exact ..).mp hit)
  have ok : TreeLegal (p.nodes.length+10+h/2) (ys.map (fun x => real (P p (source x)))) :=
    TreeResearch.transfer (fun x => real (P p (source x))) (fun e => reflects e) bill legal
  have budget := FanChart.paid big
  have runway := towerPays big
  exact ⟨ys,TreeResearch.relax ok ready,by omega⟩

private theorem paidPlay {cut : Tree 1} {rest : List (Tree 1)}
    (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) (big : 4096 ≤ h)
    (ready : h + 10 + h/2 ≤ t) (post : TreeLegal h (cut::rest))
    (perm : StandardTree.Permit (classAt d j) (cut::rest)) (low : below d j cut)
    (charts : ∀ Y∈rest, ¬below d j Y → BinReplay.compact h (real (present Y))) :
    ∃ ys : List (Tree 1), h+1+rest.length < t+ys.length ∧
      TreeLegal t ys ∧ StandardTree.Permit (Inside (classAt d j) (below d j)) ys := by
  have cutA := perm cut (.head _)
  have hp := tagHit hd cutA.2
  have cutL := lower hj cutA low
  have fit : (present cut).nodes.length ≤ h := (NativeAddresses.size cut).le.trans post.1
  have valid : ∀ Y ∈ rest, TagOK d (j-1) (present cut) h (present Y) := by
    intro Y hy
    exact ⟨fun e => post.2.1 _ hy (BinReplay.see e),
      fun bad => charts _ hy (fun b => bad (lower hj (perm Y (.tail _ hy)) b))⟩
  obtain ⟨xs,legal,long⟩ := tagPrep hp big (show (present cut).nodes.length+10+h/2 ≤ t by omega)
  let warm := xs.map (fun x => real (P (present cut) (source x)))
  have enough : h+1+cost h < t+warm.length := by
    rw [show warm.length = xs.length from List.length_map _]
    exact long
  have tail := TreeResearch.relax (tagPlay hp fit post.2.2 valid) (Nat.le_of_lt enough)
  refine ⟨_,?_,DecimalExchange.join legal tail ?_,?_⟩
  · rw [List.length_append,List.length_map,List.length_map]
    omega
  · intro X hx Y hy e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hY,rfl⟩ := List.mem_map.mp hy
    exact tagAvoid hp (valid y hY) _ ((NativeBranches.exact ..).mpr e)
  · intro X hx
    have hd' : 5 ≤ d := by omega
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
      exact tagInside hj le cutA.2 (BinCode.inP ..)
        (prepLow hd' cutL (OuterReserveObstruction.avoidsStar _))
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
      exact tagInside hj le cutA.2 (tagHas ..) (tagLow hd' cutL)

theorem affordable (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) (large : 1000*d ≤ s)
    (bound : ChartBound d j s) : Affordable s (classAt d j) (below d j) := by
  intro pre cut rest play perm optimal first low T hT outside
  let h := s+pre.length
  have big : 4096 ≤ h := by omega
  have charts := bound pre cut rest play perm optimal first low
  obtain ⟨prior,post,cross⟩ := splitLegal (xs:=pre) (ys:=cut::rest) play
  have postA : StandardTree.Permit (classAt d j) (cut::rest) :=
    fun X hx => perm X (List.mem_append_right _ hx)
  apply Nat.le_of_not_gt
  intro oversized
  obtain ⟨hit⟩ : Nonempty (Embedding (real (D d j)) T) :=
    FinalLines.comp ((NativeBranches.exact ..).mp (not_not.mp outside)) (BinReplay.back T)
  have small : (real (D d j)).n ≤ 1+2*d := dSize d j
  obtain ⟨xs,legal,len,each⟩ := MarkedPruning.reserve hit h
    (by omega) (Nat.le_of_lt oversized)
  have prep := DecimalExchange.join prior legal (by
    intro X hx Y hy e
    exact cross X hx T (.tail _ hT) (FinalLines.comp e (each Y hy).2.2))
  have early : StandardTree.Permit (Outside (classAt d j) (below d j)) (pre++xs) := by
    intro X hx
    rcases List.mem_append.mp hx with a|b
    · exact ⟨perm _ (List.mem_append_left _ a), first _ a⟩
    · have receives : Enters (D d j) (present X) :=
        (NativeBranches.exact ..).mpr (FinalLines.comp (each X b).2.1 (BinReplay.forward X))
      exact ⟨⟨dive (presentEmb (each X b).2.2) (postA T (.tail _ hT)).1,
        compose (dMono (by omega : 1 ≤ j)) receives⟩, fun u => u receives⟩
  have ready : h+10+h/2 ≤ s+(pre++xs).length := by
    rw [List.length_append]
    omega
  obtain ⟨ys,long,later,late⟩ := paidPlay hd hj le big ready post postA low charts
  have better := DecimalExchange.join prep later (by
    intro X hx Y hy e
    apply (early X hx).2
    intro hitX
    exact (late Y hy).2 (compose hitX (presentEmb e)))
  have cap := (peakSpec s (classAt d j)).2 _ better (by
    intro X hx
    rcases List.mem_append.mp hx with a|b
    · exact (early X a).1
    · exact (late X b).1)
  simp only [List.length_append,List.length_cons] at optimal cap long
  omega

#print axioms affordable
end TreeThree.FanCut
end
