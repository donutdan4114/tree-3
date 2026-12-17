import OuterCharts
import GlobalColour
import OuterReserveIdeal
namespace OuterHistory
open TreeResearch StandardTree GlobalExchange CombLevels OuterCharts FinalLines
set_option exponentiation.threshold 1200

theorem fullBinary {T : Tree 1} (h : Full T) : BinaryFunding.binary T := by
  obtain ⟨s,_,emb,_⟩ := h
  apply BinaryFunding.closed emb
  apply (BinaryNative.binaryIff _).mpr
  intro no
  have tree (xs : List Bool) : BinaryBudget.BinaryCode (NativeComb.tree xs) := by
    induction xs with
    | nil => exact BinaryBudget.binaryLeaf
    | cons x xs ih =>
      apply BinaryBudget.binaryGraft (show NativeComb.arity x≤2 by cases x <;> decide)
      intro i; unfold NativeComb.arms; split
      · exact ih
      · exact BinaryBudget.binaryLeaf
  exact tree _ ((NativeBranches.exact ..).mpr (BinaryNative.whole.mp no))

theorem fanCuts {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) :
    (∃ T∈pre, SortedFans.Ideal SortedFans.cherry T) ∧ (∃ T∈pre, SortedFans.Ideal SortedFans.path3 T) := by
  obtain ⟨a,b,eq,first,case_⟩ := splitAt BinaryFunding.binary pre
  rcases case_ with rfl|⟨P,tail,rfl,bin⟩
  · rw [List.append_nil] at eq
    subst pre
    exact BinaryFunding.bothHits play optimal first (fullBinary comb) (by omega)
  · subst pre
    rw [List.append_assoc,List.cons_append] at play optimal
    obtain ⟨⟨X,hx,px⟩,⟨Y,hy,py⟩⟩ := BinaryFunding.bothHits play optimal first bin (by omega)
    exact ⟨⟨X,List.mem_append_left _ hx,px⟩,⟨Y,List.mem_append_left _ hy,py⟩⟩

theorem funded : 2^1000≤FundingTail.W := by
  have h := TowerResidues.grow 248
  have step (n k : Nat) (h : k≤CombReplay.tower n) : 2^k≤CombReplay.tower (n+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) h
  have h1 : 1000≤CombReplay.tower (248+1) := Nat.le_trans (by decide : 1000≤2^10) (step 248 10 (by omega))
  have h2 : 2^1000≤CombReplay.tower 250 := step 249 1000 h1
  have := Funding.funded; omega

theorem startBig {s : Nat} (h : 2^999≤s) : 4096≤s := by
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 12≤999)) h

theorem coarseBudget {v k D : Nat} (big : 4096≤v) (tags : k≤SortedSupply.E 7 v)
    (width : D≤SortedSupply.E 4 v) : v+2+k+2*D+2≤SortedSupply.E 12 v := by
  have h4 := OuterReserveBudget.baseLE 4 v
  have h47 : SortedSupply.E 4 v≤SortedSupply.E 7 v := OuterReserveBudget.baseLE 3 _
  have h7 := OuterReserveBudget.baseLE 7 v
  have bd := OuterReserveBudget.expLinear (x:=SortedSupply.E 7 v) (by omega)
  have h8 : v+2+k+2*D+2≤SortedSupply.E 8 v := by
    rw [show 8=7+1 by decide,SortedSupply.expStep]; omega
  exact Nat.le_trans h8 (OuterReserveBudget.baseLE 4 _)

/-- A sorted triple family cannot be pristine at the first actual comb cut if
the residual has a coarse chart of the indicated size. The witness is played
against the entire optimal native history. -/
theorem excludesSupply {s k D : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (v := s+pre.length) (clock : v=s+pre.length := by rfl)
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤v) (first : ∀ T∈pre, ¬Full T)
    (c : Chart rest k D) (tags : k≤SortedSupply.E 4 v) (width : D≤SortedSupply.E 4 v)
    (f : ControlledTriple.Triple → Tree 1)
    (cost : ∀ z, SortedSupply.sorted z → (f z).n≤SortedSupply.cost z)
    (order : ∀ x y, SortedSupply.sorted x → SortedSupply.sorted y → E (f x) (f y) → ControlledTriple.below x y)
    (outside : ∀ z, SortedSupply.sorted z → ¬Full (f z)) :
    ∃ T∈pre, ∃ z, SortedSupply.sorted z ∧ E T (f z) := by
  classical
  apply Classical.byContradiction; intro unhit
  obtain ⟨ts,good,clock',allowed⟩ := SortedSupply.schedule v large
  obtain ⟨vs,map,typed⟩ := BinaryFunding.convert good allowed
  let lift (z : {z // SortedSupply.sorted z}) := f z.val
  have h := TreeResearch.transfer (le':=FinalLines.E) (w':=Tree.n) lift
    (fun {x y} cmp => order x.val y.val x.property y.property cmp)
    (fun x => cost x.val x.property) typed
  let warm := vs.map lift
  have warmLength : warm.length=ts.length := by have := congrArg List.length map; simpa [warm] using this
  have rep (U) (hu : U∈warm) : ∃ z, SortedSupply.sorted z ∧ U=f z := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨z.val,z.property,rfl⟩
  obtain ⟨before,after,_⟩ := splitLegal play
  have prefix_ := DecimalExchange.join before (show TreeLegal (s+pre.length) warm by simpa [←clock] using h) (by
    intro T ht U hu cmp
    obtain ⟨z,m,rfl⟩ := rep U hu; exact unhit ⟨T,ht,z,m,cmp⟩)
  have big := startBig large
  let L := 4*v+256
  obtain ⟨C,len⟩ := refined c L D (fun T h => Nat.le_trans (List.length_filter_le ..) (c.width T h))
  have cap := coarseBudget big (labelBudget big tags width) width
  change v+2+k*radix L D+2*D+2≤SortedSupply.E 12 v at cap
  have money : v+1+(k*radix L D+2*D+2)≤s+(pre++warm).length := by
    simp only [List.length_append]; omega
  have afterOk : TreeLegal (v+1) rest := by simpa [clock] using after.2.2
  have codes := ChartCore.replay C.tag C.slots _ D _ afterOk C.tags len C.cost C.sound
  have total := DecimalExchange.join prefix_ (relax codes money) (by
    intro X hx Y hy cmp
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hy
    have is := OuterReserveIdeal.downward _ _ cmp (OuterReserve.code_full ..)
    rcases List.mem_append.mp hx with a|b
    · exact first X a is
    · obtain ⟨z,m,rfl⟩ := rep X b; exact outside z m is)
  have lim := (peakSpec s (fun _ : Tree 1 => True)).2 _ total (fun _ _ => trivial)
  simp only [List.length_append,List.length_map,List.length_cons] at lim optimal
  omega

#print axioms fanCuts
#print axioms funded
#print axioms excludesSupply
end OuterHistory
