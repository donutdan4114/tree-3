import TreeThree.UpperStepsLong

/-! The fourth triple and the remaining game above the unary minimum. -/
noncomputable section
namespace TreeThree.UpperSteps
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)

def Shallow (k : Nat) (W : Tree 1) := After k W ∧ ¬ E (double k) W

theorem openAfter (eq : k = leaves-1) (opt : Opt (Trio.initial+3) (Game k (After k)) xs) :
    ∃ x tail, xs = x::tail ∧ Both x (term k (double k)) ∧
      Opt (Trio.initial+4) (Game k (Shallow k)) tail := by
  have hk : 6 ≤ k := by subst k; decide
  have t : Trio.initial = 3*k+8 := by subst k; decide
  have cover : Cover (up (B k)) (After k) (double k) :=
    ⟨above hk (base hk),by have := sizes k; omega⟩
  have c : OneCover.Class k (up (B k)) (After k) :=
    ⟨base hk,⟨_,cover⟩,(domain hk).good⟩
  obtain ⟨x,tail,W,rfl,w,g,a⟩ := OneCover.reduce eq c
    (by rw [upSize,bSize]; omega) (OneCover.enough eq (by omega)) opt
  have use {U : Tree 1} (l : E W U) (r : E U W) :
      Both x (term k U) ∧ Opt (Trio.initial+4)
        (Game k (fun V => After k V ∧ ¬ E U V)) tail := by
    have f : (fun V => After k V ∧ ¬ E W V) = (fun V => After k V ∧ ¬ E U V) := by
      funext V
      apply propext
      exact and_congr_right fun _ => not_congr
        ⟨fun h => ProfileTrees.law.trans r h,fun h => ProfileTrees.law.trans l h⟩
    rw [f] at a
    exact ⟨⟨TrioNext.law.trans g.1 (MixOrder.vec l (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)),
      TrioNext.law.trans (MixOrder.vec r (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)) g.2⟩,a⟩
  rcases choices hk w with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨ys,p,all,len⟩ := longer eq (use l r).2
    exact (not_le_of_gt len (opt.2.2 _ p all)).elim
  exact ⟨_,_,rfl,use l r⟩

theorem stages (eq : k = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ z w rest pairs tail, xs = (z::w::rest)++pairs++tail ∧
      Both z (start k) ∧ Both w (term k (double k)) ∧
      Opt (Trio.initial+4) (Game k (Shallow k)) rest ∧
      Opt (Trio.initial+4+rest.length) (MiddleCut.Pairs k) pairs ∧
      Opt (Trio.initial+4+rest.length+pairs.length) (MarkedCut.Later k) tail := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨pre,pairs,tail,rfl,h,l,r,len⟩ := MiddleCut.stages eq opt
  cases pre with
  | nil =>
    exact (Nat.not_le_of_lt (by rw [List.length_nil]; exact Nat.two_pow_pos _) len).elim
  | cons z zs =>
    have first := DoubleStar.third eq (z:=z) (xs:=zs++pairs++tail) opt
    have sub := TrioNext.Opt.suffix (pre:=[z]) (tail:=zs) h
    rw [actual hk first] at sub
    obtain ⟨w,rest,rfl,g,a⟩ := openAfter eq sub
    have price : Trio.initial+2+(z::w::rest).length = Trio.initial+4+rest.length := by
      rw [List.length_cons,List.length_cons]
      omega
    rw [price] at l r
    exact ⟨_,_,_,_,_,rfl,first,g,a,l,r⟩

theorem fourth (eq : k = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::z::p::xs)) :
    Both p ![up (up (B k)),J k,J k] := by
  obtain ⟨v,w,_,_,_,e,_,g,_⟩ := stages eq opt
  simp only [List.cons_append,List.cons.injEq] at e
  exact e.2.1.symm ▸ g

#print axioms openAfter
#print axioms stages
#print axioms fourth
end TreeThree.UpperSteps
end
