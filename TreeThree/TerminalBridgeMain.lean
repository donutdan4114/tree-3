import TreeThree.TerminalCovers
import TreeThree.TerminalEighth

/-! The first two turns of every upper block, and hence the first
eight strict pairs of the original pair game. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open StarWarm (leaves)
open QuadPhase (Trio)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0)
open TrioNext (Opt)
variable {n : Nat} {A T : Tree 1} {xs : List Trio}

theorem upperTwo (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+8) (Six n A T) xs) :
    ∃ z j tail W, xs=z::j::tail ∧ Both z (row (n+1) A A) ∧
      Both j (row (n+1) (m0 n) W) ∧ Cover n A T W := by
  obtain ⟨pre,tail,rfl,u,_⟩ := whole eq a af an t tf miss tn o
  obtain ⟨ws,p,l,h⟩ := sevenSupply eq a af an t tf miss tn.le
  have len := l.trans (u.2.2 _ p h)
  have := reserveSize eq
  obtain ⟨z,j,rest,rfl⟩ : ∃ z j rest, pre = z::j::rest := by
    match pre with
    | [] => rw [List.length_nil] at len; omega
    | [_] => rw [List.length_cons,List.length_nil] at len; omega
    | z::j::rest => exact ⟨z,j,rest,rfl⟩
  have first := seventh eq a af an t tf miss tn u
  have next : Opt (3*(n+4)+9) (TopTail n A T) (j::rest) := banSuffix u first
  obtain ⟨X,Y,b,c,d⟩ := terminalCovers eq a af an t tf miss tn
  obtain ⟨W,g,f⟩ := eighthPair eq a af an t tf miss tn b c d next
  exact ⟨z,j,rest++tail,W,rfl,first,g,f⟩

theorem eightStart (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+4)+2) (MiddleCut.Pairs (n+1)) xs) :
    ∃ p q r u v w z j tail A T W, xs=p::q::r::u::v::w::z::j::tail ∧
      Both p (StrictSeeds.pair n 0 0) ∧ Both q (winner n) ∧ Both r (square n) ∧
      Both u (row (n+1) (spike n) A) ∧ Both v (row (n+1) (m0 n) A) ∧
      Both w (row (n+1) (spike n) T) ∧ Both z (row (n+1) A A) ∧
      Both j (row (n+1) (m0 n) W) ∧
      Big (n+1) A ∧ Free n A ∧ A.n=n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n=n+10 ∧ Cover n A T W := by
  obtain ⟨pre,tail,rfl,l,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil => exact (Inside.nonempty eq l rfl).elim
  | cons p ps =>
    have j := Inside.after eq l
    cases ps with
    | nil => exact (nonempty eq j rfl).elim
    | cons q qs =>
      obtain ⟨r,u,rest,rfl,g,⟨A,h,a,af,an⟩,o⟩ := delayStart eq (after eq j)
      obtain ⟨v,w,more,T,rfl,i,k,t,tf,miss,tn,s⟩ := fifthAndSixth eq a af an (banSuffix o h)
      obtain ⟨z,z',last,W,rfl,y,h₈,c⟩ := upperTwo eq a af an t tf miss tn s
      exact ⟨p,q,r,u,v,w,z,z',last++tail,A,T,W,rfl,Inside.strictFirst eq l,forced eq j,g,h,i,k,y,h₈,
        a,af,an,t,tf,miss,tn,c⟩

#print axioms upperTwo
#print axioms eightStart
end TreeThree.AfterSpike
end
