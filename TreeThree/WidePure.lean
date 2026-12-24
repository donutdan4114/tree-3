import TreeThree.T5Wide
import TreeThree.MixedOrder

/-! After the ten preliminary moves, insert an entire one-colour game
inside frames with two green side arms. A later frame needs just one side
arm and therefore cannot receive any of these new frames. -/
namespace TreeThree.WidePure
open TreeResearch GlobalExchange
open NativeBranches (real Enters constructorLaw)
open NativeAddresses (present isomorphism)
open FundingShapes
open Small (E)
open DGoal (F L Safe Eligible)
open T5 (Setup Good frame arms)
open T5Wide (front Open wrap clean avoiding)
open MultiOrder (Only mono monoOrder)
open GoucherRuns (weak)
open EJ (Has into)
open MixedOrder (main frameMatch larger)

variable {p q S T : Small.Bi} {a z y H X : Bi}

def sides (X : Bi) := arms (leaf C) (fun _ : Fin 1 => X)
def double (z X : Bi) := frame z (sides X)

theorem size (sz : z.nodes.length = 4) (X : Bi) :
    (double z X).nodes.length = X.nodes.length + 6 := by
  rw [double,T5.frameSize sz]
  simp only [sides,List.finRange,List.map_ofFn,List.ofFn_succ,T5.main,T5.slot,
    Function.comp_def,List.sum_cons,List.ofFn_zero,List.sum_nil,List.map_cons,List.map_nil,
    show (leaf C).nodes.length=1 from rfl]
  omega

theorem only (h : Only 1 T) : ¬ Has (present T) := by
  obtain ⟨_,back,_⟩ := isomorphism T
  intro e
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  have g := MultiOrder.ideal _ _ _ ⟨back.comp f⟩ h
  exact absurd (g (0 : Fin 1)) (by decide)

theorem green (h : ¬ Has X) (i) : ¬ Has (sides X i) := by
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact EJ.noGreen
  exact h

theorem free (s : Setup p q a z y) (h : ¬ Has X) (i) : ¬ Enters z (sides X i) :=
  fun e => green h i (into s.blue e)

theorem reflect (s : Setup p q a z y) (h : ¬ Has X)
    (e : Enters (double z H) (double z X)) : Enters H X := by
  obtain ⟨f,_,sub⟩ := MixedOrder.cancel (frameMatch s.size (free s h) e)
  exact sub 0

theorem noWrap (s : Setup p q a z y) (no : ¬ Enters z H) :
    ¬ Enters (double z X) (T5.pair z H) := by
  intro e
  have le : 2 ≤ 1 := (frameMatch s.size (ys:=fun _ : Fin 1 => H) (fun _ => no) e).le
  contradiction

private theorem narrow {r : T5Wide.Row} (mem : r ∈ T5Wide.rows)
    (le : r.1+(r.2.1+r.2.2) ≤ 2) :
    ∃ i, Has (T5.sides r.1 r.2.1 r.2.2 i) := by
  simp only [T5Wide.rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  · exact ⟨0,EChain.self _⟩
  · exact ⟨1,EChain.self _⟩
  exact ⟨0,EChain.self _⟩

theorem separate (s : Setup p q a z y) (m : H ∈ front z y) (h : ¬ Has X) :
    ¬ Enters H (double z X) := by
  have blocked {U : Bi} (has : Enters z U) (big : 4 < U.nodes.length)
      (i) : ¬ Enters U (arms z (sides X) i) := by
    intro e
    cases i using Fin.cases with
    | zero =>
      have le : U.nodes.length ≤ z.nodes.length := EChain.mono e
      rw [s.size] at le
      omega
    | succ j => exact free s h j (into has e)
  obtain ⟨_,has,big⟩ := T5Wide.casesFront s m
  intro e
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact blocked has big i dive
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact blocked (U:=unary C z) (EJ.rootChild (a:=fun _ : Fin 1 => z) 0)
        (by rw [T5.unarySize,s.size]; decide) (f 0) (sub 0)
    exact blocked has big i dive
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  have matchArms := frameMatch s.size (free s h) e
  obtain ⟨i,b⟩ := narrow mem matchArms.le
  obtain ⟨f,_,sub⟩ := matchArms
  exact green h (f i) (into b (sub i))

noncomputable def code (z : Bi) (T : Small.Bi) := real (double z (present T))

theorem image (s : Setup p q a z y) {xs : List Small.Bi} {t : Nat}
    (ok : TreeLegal t xs) (all : ∀ T∈xs, Only 1 T) : TreeLegal (t+6) (xs.map (code z)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    refine ⟨?_,?_,ih ok.2.2 (fun T m => all T (.tail _ m))⟩
    · change (double z (present S)).nodes.length ≤ _
      rw [size s.size,NativeAddresses.size]
      exact Nat.add_le_add_right ok.1 _
    intro U m cmp
    obtain ⟨T,h,rfl⟩ := List.mem_map.mp m
    have sub := reflect s (only (all T (.tail _ h))) ((NativeBranches.exact ..).mpr cmp)
    obtain ⟨f,_,_⟩ := isomorphism S
    obtain ⟨_,g,_⟩ := isomorphism T
    obtain ⟨k⟩ := (NativeBranches.exact ..).mp sub
    exact ok.2.1 _ h ⟨g.comp (k.comp f)⟩


private theorem joined (s : Setup p q a z y) (rev : E p (real (unary B a)))
    (m : p = F ∨ p = L) (n : q = F ∨ q = L) :
    ∃ xs : List Small.Bi, TreeLegal 5 xs ∧ xs.length = 10 + weak 8 + peak (10 + weak 8) Open ∧
      ∀ T∈xs, Eligible p T ∧ E q T := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec (10 + weak 8) Open).1
  have rule := fun T h => clean s rev m n (allow T h)
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec 9 (fun _ : TreeResearch.Tree 1 => True)).1
  let us := ts.map (mono (1 : Fin 2))
  have play : TreeLegal 9 us :=
    transfer (mono 1) (fun e => (monoOrder _ _ _).mp e) (fun _ => Nat.le_refl _) leg
  have monoGreen (T : Small.Bi) (h : T ∈ us) : Only 1 T := by
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp h
    exact fun _ => rfl
  have usLen : us.length = weak 8 := (List.length_map ..).trans sz
  let pre := (front z y).map real
  let mid := us.map (code z)
  have init : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (T5Wide.play s)
  have after : TreeLegal (5+pre.length) mid := image s play monoGreen
  have both := DecimalExchange.join init after (by
    intro U hu V hv cmp
    obtain ⟨X,h,rfl⟩ := List.mem_map.mp hu
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp hv
    exact separate s h (only (monoGreen T k)) ((NativeBranches.exact ..).mpr cmp))
  have prefixLength : (pre ++ mid).length = 10+weak 8 := by
    rw [List.length_append,show mid.length = weak 8 from (List.length_map ..).trans usLen]
    rfl
  have later : TreeLegal (5+(pre++mid).length) (xs.map (wrap z)) := by
    rw [prefixLength,show 5+(10+weak 8)=10+weak 8+5 by omega]
    exact T5Wide.imageLegal s ok (fun T h => (rule _ h).2)
  have all := DecimalExchange.join both later (by
    intro U hu V hv cmp
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hu with first|second
    · obtain ⟨X,h,rfl⟩ := List.mem_map.mp first
      exact T5Wide.separate s h (rule T k).2 ((NativeBranches.exact ..).mpr cmp)
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp second
    exact noWrap s (rule T k).2 ((NativeBranches.exact ..).mpr cmp))
  refine ⟨_,all,by rw [List.length_append,prefixLength,List.length_map,len],?_⟩
  intro T h
  rcases List.mem_append.mp h with l|r
  · rcases List.mem_append.mp l with first|second
    · obtain ⟨X,k,rfl⟩ := List.mem_map.mp first
      obtain ⟨g,e,_⟩ := T5Wide.casesFront s k
      exact T5.readyAt s g e
    obtain ⟨X,k,rfl⟩ := List.mem_map.mp second
    apply T5.readyAt s _ (main _)
    apply Good.node
    intro i
    cases i using Fin.cases with
    | zero => exact s.tag
    | succ j =>
      rcases EJPrelude.twoCases j with rfl|rfl
      · exact Good.tiny s (.stem 0 (by decide))
      exact (clean s rev m n (.inr (monoGreen X k))).1
  obtain ⟨X,k,rfl⟩ := List.mem_map.mp r
  apply T5.readyAt s _ (T5Wide.pairMark _ _)
  apply Good.node
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact s.tag
  exact (rule _ k).1

theorem full (s : Setup p q a z y) (rev : E p (real (unary B a)))
    (m : p = F ∨ p = L) (n : q = F ∨ q = L) :
    10 + weak 8 + peak (10 + weak 8) Open +
      peak (15 + weak 8 + peak (10 + weak 8) Open) Safe ≤ DFour.residual p := by
  obtain ⟨xs,ok,len,all⟩ := joined s rev m n
  obtain ⟨ys,leg,good,sz⟩ := (peakSpec (15+weak 8+peak (10+weak 8) Open) Safe).1
  have post : TreeLegal (5+xs.length) ys := by
    rw [len,←Nat.add_assoc,←Nat.add_assoc]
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

theorem wide {k n : Nat} (u : k ≤ weak 8) (h : n ≤ peak (10+k) Open) :
    10+k+n + peak (15+k+n) Safe ≤ min (DFour.residual F) (DFour.residual L) := by
  have b := h.trans (FundingTail.peakMono Open (Nat.add_le_add_left u 10))
  have le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left u 10) b)
    (FundingTail.peakMono Safe (Nat.add_le_add (Nat.add_le_add_left u 15) b))
  apply le.trans
  apply Nat.le_min.mpr
  refine ⟨full T5.chain ?_ (.inl rfl) (.inr rfl),full T5.stars ?_ (.inr rfl) (.inl rfl)⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms full
#print axioms wide
end TreeThree.WidePure
