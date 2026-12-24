import TreeThree.MarkedNext

/-! A simple move is either a tagged pair with one free side, a unary
parent of the tag, or the tag alone. The last two moves can always be
appended in this order, and every pair costs five more than its side. -/
namespace TreeThree.SimplePhase
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (peak peakSpec)
open Small (E)
open T5 (pair)
open T5Wide (Open wrap)
open MarkedNext (Simple SameTree simpleCases)
open NativeAddresses (present)
open Shift (Clean Payload)
variable {p Y T U : Small.Bi} {w X A : Bi} {t : Nat} {xs : List Small.Bi}

theorem clean (h : Open T) : Clean (present T) := by
  refine ⟨(T5Wide.clean T5.chain ?_ (.inl rfl) (.inr rfl) h).1,
    (T5Wide.clean T5.stars ?_ (.inr rfl) (.inl rfl) h).1⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

theorem admit (c : Clean A) : Open (real A) := by
  by_cases h : MultiOrder.Only 1 (real A)
  · exact .inr h
  have b : Has A := by
    obtain ⟨i,blue⟩ := OpeningMark.zeroExists h
    apply (NativeBranches.exact ..).mpr
    refine ⟨⟨fun _ => i,fun {_ _} _ => Subsingleton.elim (α:=Fin 1) _ _,?_,?_⟩⟩
    · intro x
      rw [Subsingleton.elim (α:=Fin 1) x 0]
      exact blue
    intro x y
    exact ((real A).idem _).symm
  exact .inl ⟨T5Short.eligible T5.chain b c.1,(T5Short.eligible T5.stars b c.2).2⟩

theorem tag (r : Shift.Order p Y w) (h : Simple p Y w T) : E (real (unary B w)) T := by
  rcases simpleCases r h with eq|eq|⟨A,_,eq⟩
  · exact eq.1
  · exact ProfileTrees.law.trans ((NativeBranches.exact ..).mp (SevenArms.up _)) eq.1
  exact ProfileTrees.law.trans ((NativeBranches.exact ..).mp (T5Wide.pairMark _ _)) eq.1

theorem rootLast (r : Shift.Order p Y w) (h : SameTree (unary B w) T)
    (ok : TreeLegal t (T::xs)) (all : ∀ U∈xs, Simple p Y w U) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons X ys => exact (ok.2.1 X (.head _) (ProfileTrees.law.trans h.2
      (tag r (all X (.head _))))).elim

theorem singleLast (r : Shift.Order p Y w) (h : SameTree (unary C (unary B w)) T)
    (ok : TreeLegal t (T::xs)) (all : ∀ U∈xs, Simple p Y w U) :
    xs = [] ∨ ∃ U, xs = [U] ∧ SameTree (unary B w) U := by
  cases xs with
  | nil => exact .inl rfl
  | cons X ys =>
    have no := ok.2.1 X (.head _)
    rcases simpleCases r (all X (.head _)) with eq|eq|⟨A,_,eq⟩
    · have nil := rootLast r eq ok.2.2 (fun U m => all U (.tail _ m))
      exact .inr ⟨X,by rw [nil],eq⟩
    · exact (no (ProfileTrees.law.trans h.2 eq.1)).elim
    exact (no (ProfileTrees.law.trans h.2 (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (EightFour.pairStem _ _)) eq.1))).elim

theorem unpack (r : Shift.Order p Y w) (ok : TreeLegal (t+5) xs)
    (all : ∀ T∈xs, Simple p Y w T) :
    ∃ ys, TreeLegal t ys ∧ (∀ U∈ys, Open U) ∧ xs.length ≤ ys.length+2 ∧
      ∀ U∈ys, ∃ T∈xs, ∃ A, U = real A ∧ SameTree (pair (unary B w) A) T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons T xs ih =>
    have tail (U) (m : U∈xs) := all U (.tail _ m)
    rcases simpleCases r (all T (.head _)) with eq|eq|⟨A,c,eq⟩
    · have empty := rootLast r eq ok tail
      exact ⟨[],trivial,by simp [empty]⟩
    · rcases singleLast r eq ok tail with rfl|⟨_,rfl,_⟩ <;>
        exact ⟨[],trivial,by simp⟩
    obtain ⟨ys,leg,good,len,each⟩ := ih ok.2.2 tail
    refine ⟨real A::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨admit c,good⟩,?_,?_⟩
    · have fit := ok.1
      rw [←eq.size,T5Wide.pairSize r.payload.size] at fit
      change A.nodes.length ≤ t
      omega
    · intro U m e
      obtain ⟨V,k,D,rfl,sub⟩ := each U m
      have cmp := (NativeBranches.exact ..).mp
        (EightFour.pairMono (unary B w) ((NativeBranches.exact ..).mpr e))
      exact ok.2.1 _ k (ProfileTrees.law.trans eq.2 (ProfileTrees.law.trans cmp sub.1))
    · rw [List.length_cons,List.length_cons]
      omega
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,A,rfl,eq⟩
    obtain ⟨V,k,D,e,g⟩ := each _ m
    exact ⟨V,.tail _ k,D,e,g⟩

theorem cap (r : Shift.Order p Y w) (t : Nat) :
    peak (t+5) (Simple p Y w) ≤ peak t Open + 2 := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec (t+5) (Simple p Y w)).1
  obtain ⟨ys,leg,good,k,_⟩ := unpack r ok all
  have upper := (peakSpec t Open).2 ys leg good
  omega

noncomputable def ending (w : Bi) :=
  [real (unary C (unary B w)),real (unary B w)]

theorem pack (r : Shift.Order p Y w) (ok : TreeLegal t xs) (all : ∀ T∈xs, Open T) :
    TreeLegal (t+5) (xs.map (wrap (unary B w)) ++ ending w) ∧
    ∀ T∈xs.map (wrap (unary B w)) ++ ending w, Simple p Y w T := by
  have abs (U) (m : U∈xs) := (clean (all U m)).avoid r.payload
  have pre : TreeLegal (t+5) (xs.map (wrap (unary B w))) := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact T5Wide.imageLegal T5.chain ok abs
    exact T5Wide.imageLegal T5.stars ok abs
  have one : (real (unary B w)).n = 4 := r.payload.size
  have two : (real (unary C (unary B w))).n = 5 := by
    change (unary C (unary B w)).nodes.length = 5
    rw [T5.unarySize,r.payload.size]
  have post : TreeLegal (t+5+(xs.map (wrap (unary B w))).length) (ending w) := by
    refine ⟨by omega,?_,by omega,by simp,trivial⟩
    intro U m e
    obtain rfl := List.mem_singleton.mp m
    have := ProfileTrees.mono e
    omega
  refine ⟨DecimalExchange.join pre post ?_,?_⟩
  · intro S m T n e
    obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
    have size : (wrap (unary B w) U).n = 5 + U.n := by
      change (pair (unary B w) (present U)).nodes.length = _
      rw [T5Wide.pairSize r.payload.size,NativeAddresses.size]
    have pos : 0 < U.n := by
      rw [←NativeAddresses.size U]
      exact List.length_pos_of_mem (present U).root
    have h := ProfileTrees.mono e
    simp only [ending,List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl <;> omega
  intro S m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨T,k,rfl⟩ := List.mem_map.mp m
    exact MarkedNext.side r (clean (all _ k))
  simp only [ending,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact MarkedNext.single r
  exact MarkedNext.root r

theorem exactAll (r : Shift.Order p Y w) (t : Nat) :
    peak (t+5) (Simple p Y w) = peak t Open + 2 := by
  apply Nat.le_antisymm (cap r _)
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Open).1
  obtain ⟨leg,good⟩ := pack r ok all
  have lower := (peakSpec (t+5) (Simple p Y w)).2 _ leg good
  rw [List.length_append,List.length_map,len] at lower
  exact lower

theorem exact (r : Shift.Order p Y w) (_big : 5 ≤ t) :
    peak (t+5) (Simple p Y w) = peak t Open + 2 := exactAll r t

#print axioms unpack
#print axioms pack
#print axioms exact
end TreeThree.SimplePhase
