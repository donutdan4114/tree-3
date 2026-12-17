import CombCompress

namespace VerifiedCombExchange
open TreeResearch FinalLines CombLevels
open TerminalAssembly (AtMostTwo)
open GlobalExchange (peak peakSpec splitLegal)
open CombChart (view viewRep)

def Ideal (T : Tree 1) := ∃ U, AtMostTwo U ∧ E T U

theorem down (T U : Tree 1) (e : E T U) (h : Ideal U) : Ideal T := by
  obtain ⟨V,hv,u⟩ := h; exact ⟨V,hv,comp e u⟩

theorem included (h : AtMostTwo T) : Ideal T := ⟨T,h,⟨NativeEndgame.idEmb _⟩⟩

theorem excluded (h : ThreeOrMore T) : ¬Ideal T := fun ⟨_,small,cmp⟩ => CombLevels.disjoint h small cmp

theorem isLarge (h : Full T) (out : ¬Ideal T) : ThreeOrMore T := by
  obtain ⟨s,rep⟩ := h
  by_cases low : forks s≤2
  · exact False.elim (out (included (smallMember rep low)))
  · exact ⟨s,rep,by omega⟩

theorem isSmall (h : Full T) (in_ : Ideal T) : AtMostTwo T := by
  obtain ⟨s,rep⟩ := h
  by_cases low : forks s≤2
  · exact smallMember rep low
  · exact False.elim (excluded ⟨s,rep,by omega⟩ in_)

private theorem outsideEq : GlobalExchange.Outside Full Ideal=ThreeOrMore := by
  funext T; exact propext ⟨fun h => isLarge h.1 h.2,
    fun h => ⟨let ⟨s,rep,_⟩ := h; ⟨s,rep⟩,excluded h⟩⟩

private theorem insideEq : GlobalExchange.Inside Full Ideal=AtMostTwo := by
  funext T; exact propext ⟨fun h => isSmall h.1 h.2,
    fun h => ⟨let ⟨s,rep,_⟩ := smallFull h; ⟨s,rep⟩,included h⟩⟩

private theorem competitor {pre : List (Tree 1)} {u j : Nat} (clock : j=u+pre.length)
    (preOk : TreeLegal u pre) (large : StandardTree.Permit ThreeOrMore pre) (big : 5≤j) :
    2+CombReplay.tower (j+peak j (CombReserve.Pool pre)-4)≤u+peak u Full := by
  let g := peak j (CombReserve.Pool pre)
  obtain ⟨extra,h,allow,len⟩ := (peakSpec j (CombReserve.Pool pre)).1
  have combined := DecimalExchange.join preOk (clock ▸ h) (fun p hp T ht => (allow T ht).2 p hp)
  have all : StandardTree.Permit ThreeOrMore (pre++extra) := fun T ht =>
    (List.mem_append.mp ht).elim (large T) (fun ht => (allow T ht).1)
  let d := j+g-5
  have next : u+(pre++extra).length=j+g := by simp [List.length_append,clock,g,len,Nat.add_assoc]
  have off : 5+d=j+g := by dsimp [d]; omega
  have height : d+1=j+g-4 := by dsimp [d]; omega
  obtain ⟨ts,native,mem,extent⟩ := TerminalAssembly.attainable d
  rw [off,height] at extent; rw [off] at native
  have ok := DecimalExchange.join combined (next ▸ native)
    (fun x hx y hy => CombLevels.disjoint (all x hx) (Or.inl (mem y hy)))
  have result := (peakSpec u Full).2 _ ok (by
    intro T ht; rcases List.mem_append.mp ht with hx|hx
    · obtain ⟨s,rep,_⟩ := all T hx; exact ⟨s,rep⟩
    · obtain ⟨s,rep,_⟩ := smallFull (Or.inl (mem T hx)); exact ⟨s,rep⟩)
  rw [List.length_append] at result
  change 2+CombReplay.tower (j+g-4)≤_; omega

theorem affordable (u : Nat) (big : 4096≤u) : GlobalExchange.Affordable u Full Ideal := by
  intro pre cut rest valid perm optimal outside first later hl out
  let j := u+pre.length
  have jbig : u≤j := by simp [j]
  have phase := (splitLegal valid).2.1
  have preOk := (splitLegal valid).1
  have cross := (splitLegal valid).2.2
  have pType (x) (h : x∈pre) := isLarge (perm x (List.mem_append_left _ h)) (outside x h)
  have cType := isSmall (perm cut (List.mem_append_right _ (by simp))) first
  have allow (x) (h : x∈rest) := perm x (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have live (x) (h : x∈rest) : FinalReserve.Alive pre x := fun p hp => cross p hp x (List.mem_cons_of_mem _ h)
  have late := CombEarly.firstC2Bound big (j:=j) rfl valid perm optimal cType
  obtain ⟨start,init,startWt,avoids⟩ := CombEarly.first valid perm
  have cap (T) (ht : T∈rest) := firstCut (viewRep init) (viewRep (allow T ht)) startWt (avoids T ht)
  let count := (CombLate.used j rest).length
  let g := peak j (CombReserve.Pool pre)
  have limit := CombLate.nativeLate big jbig phase cType init startWt allow avoids
  change j+1+rest.length≤CombReplay.tower (j/4+(j+1+count)+2) at limit
  have funded := CombCompress.fund big late phase cType allow cap live
  change 32*count≤g at funded
  apply Nat.le_of_not_gt; intro oversize
  have rep := viewRep (allow later hl)
  have outsideRuns : 3≤forks (view later) := by
    apply Nat.le_of_not_gt; intro neg; exact out (included (smallMember rep (by omega)))
  have chain := CombReserve.sizeFund (cap later hl) outsideRuns (FinalReserve.smallerAlive (live later hl) rep.2.2)
    (rep.1 ▸ oversize : j<weight (view later))
  change j-2*u≤g at chain
  have room := (CombBudget.compressionRoom big late).2
  have compare := CombBudget.mono (show j/4+(j+1+count)+2≤j+g-4 by omega)
  have reachable := competitor (j:=j) rfl preOk pType (by omega)
  change 2+CombReplay.tower (j+g-4)≤u+peak u Full at reachable
  have endEq : u+peak u Full=j+1+rest.length := by
    simp only [List.length_append,List.length_cons] at optimal; dsimp [j]; omega
  omega

/-- The native full comb optimum equals a longest prefix of three-or-more-fork
trees plus the pristine native C2 optimum at its attained turn. -/
theorem finalC2 (u : Nat) (big : 4096≤u) :
    peak u Full=peak u ThreeOrMore+peak (u+peak u ThreeOrMore) AtMostTwo := by
  have eq := GlobalExchange.factor Full Ideal down (affordable u big)
  rw [outsideEq,insideEq] at eq; exact eq

#print axioms finalC2
end VerifiedCombExchange
