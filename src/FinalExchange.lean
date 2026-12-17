import FinalReserve
namespace VerifiedFinalExchange
open TreeResearch FinalLines FinalCover FinalReserve TerminalAssembly GlobalExchange

private theorem smallLog (j : Nat) (big : 4096≤j) : j+2≤2^(j/8) := by
  have aux (k : Nat) : 8*((k+8)+1)+2≤2^(k+8) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+8=(k+8)+1 by omega,Nat.pow_succ]; omega
  have h := aux (j/8-8)
  have e : j/8-8+8=j/8 := by omega
  rw [e] at h
  omega

private theorem strictClock {j g l : Nat} (big : 4096≤j) (large : j-4≤g) (many : 16*l≤g) :
    (j+2+(j+1)^3)*2^(j+1+l)<2^(j+g) := by
  have e := smallLog j big
  have linear : j+2≤(j+2)^3 := calc
    j+2=(j+2)^1 := by simp
    _ ≤ (j+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have cubes := Nat.pow_le_pow_left (by omega : j+1≤j+2) 3
  have bound := Nat.pow_le_pow_left e 3
  rw [←Nat.pow_mul] at bound
  have est : j+2+(j+1)^3≤2^((j/8)*3+1) := by
    rw [Nat.pow_succ 2]; omega
  have hi := Nat.mul_le_mul_right (2^(j+1+l)) est
  rw [←Nat.pow_add] at hi
  exact Nat.lt_of_le_of_lt hi (Nat.pow_lt_pow_of_lt (by decide : 1<2) (by omega))

/-- Downward closure makes the ideal law valid even on ambient trees outside C2.
Its intersection with C2 is precisely the represented C1 family. -/
def Ideal (T : Tree 1) := ∃ U, NativeEndgame.member U ∧ E T U

theorem lowerIdeal (x y : Tree 1) (e : E x y) (hy : Ideal y) : Ideal x := by
  obtain ⟨U,m,f⟩ := hy
  exact ⟨U,m,comp e f⟩

theorem inIdeal (h : NativeEndgame.member T) : Ideal T := ⟨T,h,⟨NativeEndgame.idEmb _⟩⟩

theorem outIdeal (h : TwoForks T) : ¬Ideal T := fun ⟨_,m,e⟩ => disjoint h m e

theorem identify {T : Tree 1} (h : AtMostTwo T) (hi : Ideal T) : NativeEndgame.member T :=
  h.resolve_left (fun ho => outIdeal ho hi)

theorem OutsideEq : Outside AtMostTwo Ideal=TwoForks := by
  funext T; apply propext
  exact ⟨fun h => h.1.resolve_right (fun m => h.2 (inIdeal m)),fun h => ⟨Or.inl h,outIdeal h⟩⟩

theorem InsideEq : Inside AtMostTwo Ideal=NativeEndgame.member := by
  funext T; apply propext
  exact ⟨fun h => identify h.1 h.2,fun h => ⟨Or.inr h,inIdeal h⟩⟩

private theorem competitor {pre : List (Tree 1)} {w j : Nat} (clock : j=w+pre.length)
    (preOk : TreeLegal w pre) (preOut : StandardTree.Permit TwoForks pre) (big : 2≤j) :
    2^(j+peak j (Pool pre))≤w+peak w AtMostTwo := by
  let g := peak j (Pool pre)
  obtain ⟨tail,play,inside,len⟩ := (peakSpec j (Pool pre)).1
  have full : TreeLegal w (pre++tail) :=
    DecimalExchange.join preOk (clock ▸ play) (fun p hp z hz => (inside z hz).2 p hp)
  have types : StandardTree.Permit TwoForks (pre++tail) := by
    intro T h; exact (List.mem_append.mp h).elim (preOut T) (fun hx => (inside T hx).1)
  have endClock : w+(pre++tail).length=j+g := by simp [List.length_append,clock,g,len,Nat.add_assoc]
  obtain ⟨pristine,legal,permit,optimal⟩ := (peakSpec (j+g) NativeEndgame.member).1
  have clockOne := nextOne (z:=j+g) (by omega)
  have best := (peakSpec w AtMostTwo).2 ((pre++tail)++pristine)
    (DecimalExchange.join full (endClock ▸ legal) (fun x hx y hy => disjoint (types x hx) (permit y hy)))
    (fun x hx => (List.mem_append.mp hx).elim (fun h => Or.inl (types x h)) (fun h => Or.inr (permit x h)))
  rw [List.length_append,optimal] at best
  change 2^(j+g)≤_
  omega

theorem affordable (w : Nat) (big : 4096≤w) : Affordable w AtMostTwo Ideal := by
  intro pre cut rest valid perm optimal outside first late inRest other
  let j := w+pre.length
  have jbig : 4096≤j := by dsimp [j]; omega
  obtain ⟨preOk,phase,cross⟩ := splitLegal valid
  have permitPre (x) (hx : x∈pre) := perm x (List.mem_append_left _ hx)
  have permitCut := perm cut (List.mem_append_right _ (by simp))
  have permitRest : StandardTree.Permit AtMostTwo rest := fun x hx =>
    perm x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have intact : ∀ x∈rest, Alive pre x := fun x hx p hp => cross p hp x (List.mem_cons_of_mem _ hx)
  have nativeCut := identify permitCut first
  obtain ⟨s,rep⟩ := nativeCut
  let ls := historyLines s j rest
  let g := peak j (Pool pre)
  have nativeBound := nativeCover rep phase permitRest
  change j+1+rest.length+1≤(j+2+(j+1)^3)*2^(j+1+ls.length) at nativeBound
  have cost := linesFund jbig rep phase permitRest intact
  change 16*ls.length≤g at cost
  apply Nat.le_of_not_gt; intro huge
  have type := (permitRest late inRest).resolve_right (fun m => other (inIdeal m))
  have funds := sizeFund (by omega : 5≤j) type huge (intact late inRest)
  change j-4≤g at funds
  have strict := strictClock jbig funds cost
  have rival := competitor (pre:=pre) (j:=j) rfl preOk (fun T h =>
    (permitPre T h).resolve_right (fun m => outside T h (inIdeal m))) (by omega)
  change 2^(j+g)≤w+peak w AtMostTwo at rival
  simp only [List.length_append,List.length_cons] at optimal
  have endEq : w+peak w AtMostTwo=j+1+rest.length := by dsimp [j]; omega
  omega

/-- Unconditional Lemma 10 for the actual native C2 and C1 maxima.
The proved threshold 4096 also covers every manuscript application. -/
theorem finalExchange (w : Nat) (big : 4096≤w) : TerminalAssembly.FinalExchange w := by
  have h := factor AtMostTwo Ideal lowerIdeal (affordable w big)
  rw [OutsideEq,InsideEq] at h
  exact h

#print axioms finalExchange
end VerifiedFinalExchange
