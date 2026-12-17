import OuterHistory
import CombExchange
namespace OuterAbsorption
open TreeResearch StandardTree GlobalExchange CombLevels FinalLines OuterCharts
def Noncomb (T : Tree 1) := ¬Full T
noncomputable def cutWidth (T : Tree 1) := max 2 (forks (CombChart.view T))

theorem fitsCut {v : Nat} {T : Tree 1} (large : 5≤v) (comb : Full T) (fee : T.n≤v) :
    2*cutWidth T+1≤v := by
  have rep := (CombChart.viewRep comb).1
  unfold weight at rep
  unfold cutWidth; omega

/-- An oversized outsider after an actual comb cut in a global optimum is
impossible whenever its actual suffix admits this bounded-dimensional chart. -/
theorem affordableAt {s k D : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    {v : Nat} (clock : v=s+pre.length)
    (play : TreeLegal s (pre++cut::rest))
    (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, Noncomb T) (comb : Full cut) (big : 4096≤v)
    (c : Chart rest k D) (tags : k≤SortedSupply.E 4 v) (width : D≤SortedSupply.E 4 v)
    (thin : ∀ T∈rest, (high (4*v+256) (c.slots T)).length≤cutWidth cut) :
    ∀ T∈rest, Noncomb T → T.n≤v := by
  intro T ht non
  apply Nat.le_of_not_gt; intro huge
  obtain ⟨prior,post,cross⟩ := splitLegal play
  let g := peak v (OuterReserveIdeal.Pool pre)
  obtain ⟨⟨ex,good,has,len⟩,_⟩ := peakSpec v (OuterReserveIdeal.Pool pre)
  have money : v-4≤g := OuterReserveIdeal.oversize (by omega) huge non (fun X hx =>
    cross X hx T (List.mem_cons_of_mem _ ht))
  have cost : cut.n≤v := clock ▸ post.1
  have f := fitsCut (by omega : 5≤v) comb cost
  obtain ⟨C,dim_⟩ := refined c (4*v+256) _ thin
  have budget := labelBudget big tags width
  have after : TreeLegal (v+1) rest := clock ▸ post.2.2
  obtain ⟨ys,legal,all,better⟩ := OuterReserve.replay big money f budget after C.tag C.slots C.tags dim_ C.cost C.sound
  have ext := DecimalExchange.join prior (clock ▸ good) (fun X hx U hu => (has U hu).2 X hx)
  have time : s+(pre++ex).length=v+g := by simp only [List.length_append,len]; dsimp [g]; omega
  have both := DecimalExchange.join ext (time ▸ legal) (by
    intro X hx U hu cmp
    have is := OuterReserveIdeal.downward _ _ cmp (all U hu)
    rcases List.mem_append.mp hx with a|b
    · exact first X a is
    · exact (has X b).1 is)
  have bound := (peakSpec s (fun _ : Tree 1 => True)).2 _ both (fun _ _ => trivial)
  change ex.length=g at len
  simp only [List.length_append,List.length_cons] at optimal bound
  omega

theorem globalAt (s : Nat) (aff : Affordable s (fun _ : Tree 1 => True) Full) :
    peak s (fun _ : Tree 1 => True)=peak s Noncomb+peak (s+peak s Noncomb) Full := by
  have fact := factor (fun _ : Tree 1 => True) Full OuterReserveIdeal.downward aff
  have outside : Outside (fun _ : Tree 1 => True) Full=Noncomb := by
    funext T; apply propext; exact ⟨And.right,fun h => ⟨trivial,h⟩⟩
  have inside : Inside (fun _ : Tree 1 => True) Full=Full := by
    funext T; apply propext; exact ⟨And.right,fun h => ⟨trivial,h⟩⟩
  simpa only [outside,inside] using fact

noncomputable def u := FundingTail.W+peak FundingTail.W Noncomb
noncomputable def w := u+peak u ThreeOrMore

theorem front (aff : Affordable FundingTail.W (fun _ : Tree 1 => True) Full) :
    StandardTree.TREE 3+1=w+peak w TerminalAssembly.AtMostTwo := by
  have first := GlobalColour.global
  rw [globalAt FundingTail.W aff] at first
  have bigU : 4096≤u := by
    have big := DecimalReduction.magnitude
    have fund := Funding.funded
    unfold u; omega
  have next := VerifiedCombExchange.finalC2 u bigU
  change peak u Full=peak u ThreeOrMore+peak w TerminalAssembly.AtMostTwo at next
  change StandardTree.TREE 3+1=FundingTail.W+(peak FundingTail.W Noncomb+peak u Full) at first
  rw [next] at first
  unfold w u at *; omega
#print axioms affordableAt
#print axioms front
end OuterAbsorption
