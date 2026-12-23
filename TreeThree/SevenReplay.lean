import TreeThree.SevenCode
import TreeThree.SixClass

/-! No two-vertex side is optimal in a pair on turn seven. The
construction recovers all remaining moves after a seven-turn gain. -/
namespace TreeThree.SevenReplay
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open DModel (view raw)
open Small (E hit)
open EChain (tag)
open T5 (Good Setup pair)
open SevenCode (body Ready)
open SixClass (Row double allowed value)
open OpeningAD (first second)

variable {p q Y T S X : Small.Bi} {a w y z K : Bi} {xs : List Small.Bi} {t : Nat}

def Permit (p Y : Small.Bi) (z K : Bi) (T : Small.Bi) :=
  allowed hit p Y (double z) T ∧ ¬ E (real (pair z K)) T

noncomputable def code (z K : Bi) (T : Small.Bi) := real (body z K (view T))

theorem ready (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (h : Permit p (real (unary B y)) (unary B w) K T) :
    Ready (unary B w) K (view T) := by
  have back := (DModel.original h.1.1.1.1).2
  apply SevenArms.make s (Fifth.ok step).1
  · exact fun e => h.1.1.1.2 (ProfileTrees.law.trans e back)
  · exact fun e => h.1.1.2 (ProfileTrees.law.trans e back)
  · exact fun e => h.1.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back)
  exact fun e => h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back)

theorem reflect (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (edge : Enters (tag 1) (unary B w)) (sm : K.nodes.length = 2)
    (h : Permit p (real (unary B y)) (unary B w) K S)
    (g : Permit p (real (unary B y)) (unary B w) K T)
    (cmp : E (code (unary B w) K S) (code (unary B w) K T)) : E S T := by
  have e := SevenCode.recover s.size sm edge (ready s step h) (ready s step g)
    ((NativeBranches.exact ..).mpr cmp)
  exact ProfileTrees.law.trans (DModel.original h.1.1.1.1).1
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (DModel.original g.1.1.1.1).2)

theorem replay (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (edge : Enters (tag 1) (unary B w)) (sm : K.nodes.length = 2)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Permit p (real (unary B y)) (unary B w) K T) :
    TreeLegal (t+7) (xs.map (code (unary B w) K)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have h := all T (.head _)
    have post := fun U (m : U ∈ xs) => all U (.tail _ m)
    refine ⟨?_,?_,ih ok.2.2 post⟩
    · apply (SevenCode.size s.size sm (view T)).trans
      rw [DModel.size h.1.1.1.1]
      have := ok.1
      omega
    intro U m cmp
    obtain ⟨V,n,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 _ n (reflect s step edge sm h (post _ n) cmp)

theorem gain (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (rev : E p (real (unary B a))) (edge : Enters (tag 1) (unary B w))
    (sm : K.nodes.length = 2) (f : ¬ Enters first K) (g : ¬ Enters second K)
    (ok : TreeLegal 8 xs) (all : ∀ T ∈ xs, Permit p (real (unary B y)) (unary B w) K T) :
    9 + xs.length ≤ Fifth.value hit p (real (unary B y)) := by
  let z := unary B w
  have small : Good a K := by
    refine ⟨f,g,?_⟩
    intro e
    have le := s.forbidden.trans (EChain.mono e)
    omega
  let pre := (T5Wide.front z y).map real
  have before : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (T5Wide.play s)
  have post : TreeLegal (5+pre.length) (xs.map (code z K)) := replay s step edge sm ok all
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp n
    exact SevenCode.separate s sm (ready s step (all T k)) h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 5 (DGoal.Eligible p)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨U,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨g,e,_⟩ := T5Wide.casesFront s k
      exact (T5.readyAt s g e).1
    obtain ⟨U,k,rfl⟩ := List.mem_map.mp r
    have h := (all U k).1.1.1
    exact SevenCode.good s (SixCode.pull rev h) (DModel.mark h.1) small)
  change _ ≤ DFour.residual p at cap
  rw [List.length_append,List.length_map,List.length_map,Fifth.exactResidual step] at cap
  change 10 + xs.length ≤ _ at cap
  omega

theorem margin (r : Row p Y z) (sm : K.nodes.length = 2)
    (f : ¬ Enters first K) (g : ¬ Enters second K) :
    8 + peak 8 (Permit p Y z K) ≤ value hit p Y (double z) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 8 (Permit p Y z K)).1
  have goal : 9 + xs.length ≤ Fifth.value hit p Y := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine gain T5.chain (.inl ⟨rfl,rfl⟩) ?_ (EChain.tagMono (by decide : 1 ≤ 3)) sm f g ok all
      rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
    refine gain T5.stars (.inr ⟨rfl,rfl⟩) ?_ ?_ sm f g ok all
    · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
    apply (NativeBranches.exact ..).mpr
    rw [←Patterns.realize_eq,←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  rw [len,SixClass.residual r] at goal
  omega

theorem skip (r : Row p Y z) (sm : K.nodes.length = 2)
    (f : ¬ Enters first K) (g : ¬ Enters second K)
    (opt : Phase.Best 7 (allowed hit p Y (double z)) (X::xs)) :
    ¬ E X (real (pair z K)) := by
  intro e
  have le := (peakSpec 8 (Permit p Y z K)).2 xs opt.1.2.2 fun T m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 T m (ProfileTrees.law.trans e cmp)⟩
  have len : (X::xs).length = value hit p Y (double z) := opt.2.2
  rw [List.length_cons] at len
  have := margin r sm f g
  omega

#print axioms replay
#print axioms margin
#print axioms skip
end TreeThree.SevenReplay
