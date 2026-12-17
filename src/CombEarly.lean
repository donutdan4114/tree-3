import CombBudget
namespace CombEarly
open TreeResearch CombLevels FinalLines
open GlobalExchange (peak peakSpec)
open ControlledTriple (Triple degree below)
open CombReplay (tower)

def tripleWord (a : Nat) (x : Triple) : Word := ⟨a,[x.1,x.2.1,x.2.2]⟩

theorem layerWeight (a : Nat) (x : Triple) : weight (tripleWord a x)=(7+a)+degree x := by
  simp [tripleWord,weight,forks,degree]; omega

theorem layerOrder (a b : Nat) (x y : Triple) :
    E (tree (tripleWord a x)) (tree (tripleWord b y)) ↔ a≤b ∧ below x y := by
  rw [coordOrder (s:=tripleWord a x) (t:=tripleWord b y) rfl]
  simp [coords,tripleWord,CombReplay.fits,below,OrdinaryQuadrant.below,Nat.add_assoc]

theorem plane (a d : Nat) :
    ∃ xs : List (Tree 1), TreeLegal (7+a+d) xs ∧ 7+a+d+xs.length+3=7+a+tower (d+1) ∧
    ∀ T∈xs, ∃ x, T=tree (tripleWord a x) := by
  obtain ⟨ys,h,len⟩ := ControlledTriple.candidate (7+a) d
  refine ⟨ys.map (fun x => tree (tripleWord a x)),TreeResearch.transfer _ (fun e => ((layerOrder ..).mp e).2)
    (fun x => Nat.le_of_eq ((cost _).trans (layerWeight _ _))) h,by simpa using len,?_⟩
  intro T hT; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT; exact ⟨x,rfl⟩

theorem lower {u : Nat} (big : 4096≤u) : 4+tower (tower (u-7)-1)≤u+peak u Full := by
  obtain ⟨first,hf,firstEnd,forms⟩ := plane 1 (u-8)
  have eq : 7+1+(u-8)=u := by omega
  rw [eq] at hf firstEnd; rw [show u-8+1=u-7 by omega] at firstEnd
  let v := u+first.length
  have vbig : 7≤v := by dsimp [v]; omega
  obtain ⟨second,hs,secondEnd,shape⟩ := plane 0 (v-7)
  rw [show 7+0+(v-7)=v by omega] at hs secondEnd
  have both := DecimalExchange.join hf hs (by
    intro x hx y hy
    obtain ⟨a,rfl⟩ := forms x hx; obtain ⟨b,rfl⟩ := shape y hy
    exact fun e => (by decide : ¬1≤0) ((layerOrder ..).mp e).1)
  have cap := (peakSpec u Full).2 _ both (by
    intro T hT
    rcases List.mem_append.mp hT with h|h
    · obtain ⟨a,rfl⟩ := forms T h; exact ⟨_,canonical _⟩
    · obtain ⟨a,rfl⟩ := shape T h; exact ⟨_,canonical _⟩)
  have base : v-7+1=tower (u-7)-1 := by dsimp [v]; omega
  rw [base] at secondEnd
  dsimp [v] at secondEnd; simp only [List.length_append] at cap; omega

/-- The first legal move bounds fork count even when it is the C2 cut itself. -/
theorem first {pre xs : List (Tree 1)} {u : Nat} {cut : Tree 1}
    (valid : TreeLegal u (pre++cut::xs)) (perm : StandardTree.Permit Full (pre++cut::xs)) :
    ∃ T, Full T ∧ T.n≤u ∧ ∀ x∈xs, ¬E T x := by
  cases pre with
  | nil => exact ⟨cut,perm _ (by simp),valid.1,valid.2.1⟩
  | cons x pre =>
    exact ⟨x,perm _ (by simp),valid.1,fun T ht => valid.2.1 T (List.mem_append_right _ (List.mem_cons_of_mem _ ht))⟩

theorem firstC2Bound {pre xs : List (Tree 1)} {cut : Tree 1} {u j : Nat}
    (big : 4096≤u) (clock : j=u+pre.length) (valid : TreeLegal u (pre++cut::xs))
    (perm : StandardTree.Permit Full (pre++cut::xs)) (optimal : (pre++cut::xs).length=peak u Full)
    (hit : TerminalAssembly.AtMostTwo cut) : 2^(u*u)<j := by
  apply Nat.lt_of_not_ge; intro early
  obtain ⟨first,full,firstSize,unhit⟩ := first valid perm
  obtain ⟨_,phase,_⟩ := GlobalExchange.splitLegal valid
  rw [←clock] at phase
  have cover := CombChart.nativeEarly big (by omega : u≤j) phase hit full firstSize
    (fun T ht => perm T (List.mem_append_right _ (List.mem_cons_of_mem _ ht))) unhit
  have idx := CombBudget.beforeCut big early
  have large := CombBudget.mono (show CombChart.Q u j+CombChart.Q u j+2≤tower (u-7)-1 by omega)
  have rival := lower big
  simp only [List.length_append,List.length_cons] at optimal
  omega

#print axioms firstC2Bound
end CombEarly
