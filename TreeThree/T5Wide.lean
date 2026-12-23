import TreeThree.T5WideFront

/-! From turn 15 the new opening admits an entire common game as one
side tree and then an unrestricted one-colour game. Afterwards the
common game can begin again at the larger budget. -/
namespace TreeThree.T5Wide
open TreeResearch GlobalExchange
open NativeBranches (real Enters)
open NativeAddresses (present isomorphism)
open FundingShapes
open Small (E)
open DGoal (F L Safe Eligible)
open OpeningHC (D)
open T5 (Setup Good)
open OpeningAD (first second)
open MultiOrder (Only mono monoOrder)
open GoucherRuns (weak)

def Open (T : Small.Bi) := Safe T ∨ Only 1 T

variable {p q S T : Small.Bi} {a z y : Bi}

private theorem restrictions (h : Open T) :
    ¬ E D.1 T ∧ ¬ E D.2 T ∧ ¬ E F T ∧ ¬ E L T := by
  rcases h with ok|h
  · exact ⟨ok.1.1.2.1,ok.1.1.2.2,ok.1.2,ok.2⟩
  have avoid {P : Small.Bi} (m : Small.hit P) : ¬ E P T :=
    fun e => m (MultiOrder.ideal _ _ _ e h)
  exact ⟨avoid (Pairs.valid OpeningOne.member).2.2.1,
    avoid (Pairs.valid OpeningOne.member).2.2.2.1,
    avoid (DFour.valid DGoal.memberF).2.1,avoid (DFour.valid DGoal.memberL).2.1⟩

private theorem avoiding (h : Open T) (m : p = F ∨ p = L) : ¬ E p T := by
  rcases m with rfl|rfl
  · exact (restrictions h).2.2.1
  exact (restrictions h).2.2.2

private theorem clean (s : Setup p q a z y) (rev : E p (real (unary B a)))
    (m : p = F ∨ p = L) (n : q = F ∨ q = L) (h : Open T) :
    Good a (present T) ∧ ¬ Enters z (present T) := by
  obtain ⟨_,back,_⟩ := isomorphism T
  have pull {P : Small.Bi} {X : Bi} (no : ¬ E P T) (e : E P (real X)) :
      ¬ Enters X (present T) := by
    obtain ⟨f⟩ := e
    intro cmp
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp cmp
    exact no ⟨back.comp (g.comp f)⟩
  refine ⟨⟨pull (restrictions h).1 ?_,pull (restrictions h).2.1 ?_,
    pull (avoiding h m) rev⟩,pull (avoiding h n) s.require⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

noncomputable def wrap (z : Bi) (T : Small.Bi) := real (T5.pair z (present T))

theorem imageLegal (s : Setup p q a z y) {xs : List Small.Bi} {t : Nat}
    (ok : TreeLegal t xs) (abs : ∀ T∈xs, ¬ Enters z (present T)) :
    TreeLegal (t+5) (xs.map (wrap z)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    refine ⟨?_,?_,ih ok.2.2 (fun T m => abs T (.tail _ m))⟩
    · change (T5.pair z (present S)).nodes.length ≤ _
      rw [pairSize s.size,NativeAddresses.size]
      have := ok.1
      omega
    intro U m cmp
    obtain ⟨T,h,rfl⟩ := List.mem_map.mp m
    have into := pairOrder (H:=present S) s.size (abs T (.tail _ h))
      ((NativeBranches.exact ..).mpr cmp)
    obtain ⟨f,_,_⟩ := isomorphism S
    obtain ⟨_,g,_⟩ := isomorphism T
    obtain ⟨k⟩ := (NativeBranches.exact ..).mp into
    exact ok.2.1 _ h ⟨g.comp (k.comp f)⟩

private theorem joined (s : Setup p q a z y) (rev : E p (real (unary B a)))
    (m : p = F ∨ p = L) (n : q = F ∨ q = L) :
    ∃ xs : List Small.Bi, TreeLegal 5 xs ∧ xs.length = 10 + peak 10 Open ∧
      ∀ T∈xs, Eligible p T ∧ E q T := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec 10 Open).1
  have rule := fun T h => clean s rev m n (allow T h)
  let pre := (front z y).map real
  have init : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (play s)
  have after : TreeLegal (5+pre.length) (xs.map (wrap z)) :=
    imageLegal s ok (fun T h => (rule _ h).2)
  have both := DecimalExchange.join init after (by
    intro U hu V hv cmp
    obtain ⟨X,h,rfl⟩ := List.mem_map.mp hu
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp hv
    exact separate s h (rule T k).2 ((NativeBranches.exact ..).mpr cmp))
  refine ⟨_,both,by rw [List.length_append,List.length_map,List.length_map,len]; rfl,?_⟩
  intro T h
  rcases List.mem_append.mp h with l|r
  · obtain ⟨X,k,rfl⟩ := List.mem_map.mp l
    obtain ⟨g,e,_⟩ := casesFront s k
    exact T5.readyAt s g e
  obtain ⟨X,k,rfl⟩ := List.mem_map.mp r
  apply T5.readyAt s _ (pairMark _ _)
  apply T5.Good.node
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact s.tag
  exact (rule _ k).1

theorem full (s : Setup p q a z y) (rev : E p (real (unary B a)))
    (m : p = F ∨ p = L) (n : q = F ∨ q = L) :
    10 + peak 10 Open + peak (15 + peak 10 Open) Safe ≤ DFour.residual p := by
  obtain ⟨xs,ok,len,all⟩ := joined s rev m n
  obtain ⟨ys,leg,good,sz⟩ := (peakSpec (15 + peak 10 Open) Safe).1
  have post : TreeLegal (5+xs.length) ys := by
    rw [len,←Nat.add_assoc]
    exact leg
  have play := DecimalExchange.join ok post (by
    rintro U h V k ⟨e⟩
    obtain ⟨f⟩ := (all _ h).2
    exact avoiding (.inl (good V k)) n ⟨e.comp f⟩)
  have le := (peakSpec 5 (Eligible p)).2 _ play (by
    intro U h
    rcases List.mem_append.mp h with l|r
    · exact (all U l).1
    exact ⟨(good U r).1.1,avoiding (.inl (good U r)) m⟩)
  rw [List.length_append,len,sz] at le
  exact le

theorem wide {n : Nat} (h : n ≤ peak 10 Open) :
    10+n + peak (15+n) Safe ≤ min (DFour.residual F) (DFour.residual L) := by
  have le := Nat.add_le_add (Nat.add_le_add_left h 10)
    (FundingTail.peakMono Safe (Nat.add_le_add_left h 15))
  apply le.trans
  apply Nat.le_min.mpr
  refine ⟨full T5.chain ?_ (.inl rfl) (.inr rfl),full T5.stars ?_ (.inr rfl) (.inl rfl)⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

theorem openGame :
    peak 10 Safe + weak (9 + peak 10 Safe) ≤ peak 10 Open := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec 10 Safe).1
  obtain ⟨ys,leg,_,sz⟩ := (peakSpec (10+xs.length) (fun _ : TreeResearch.Tree 1 => True)).1
  have after : TreeLegal (10+xs.length) (ys.map (mono (1 : Fin 2))) :=
    transfer (mono 1) (fun e => (monoOrder _ _ _).mp e) (fun _ => Nat.le_refl _) leg
  have green (T : Small.Bi) (h : T ∈ ys.map (mono 1)) : Only 1 T := by
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp h
    exact fun _ => rfl
  have play := DecimalExchange.join ok after (by
    intro S m T n cmp
    exact (allow S m).1.1.1 (MultiOrder.ideal _ _ _ cmp (green _ n)))
  have cap := (peakSpec 10 Open).2 _ play (by
    intro T h
    exact (List.mem_append.mp h).imp (allow T) (green T))
  rw [List.length_append,List.length_map,sz,len] at cap
  rw [weak,show 9 + peak 10 Safe + 1 = 10 + peak 10 Safe by omega]
  exact cap

theorem both {n : Nat} (h : n ≤ peak 10 Safe) :
    10+n + peak (15+n) Safe ≤ min (DFour.residual F) (DFour.residual L) :=
  wide (h.trans ((Nat.le_add_right _ _).trans openGame))

#print axioms wide
#print axioms both
#print axioms openGame
end TreeThree.T5Wide
