import TreeThree.Exact
import TreeThree.Optimum

/-! Once the comb endpoint is known in arithmetic form, a single
restricted maximum at turn two gives its input. Its two shape tests
are simpler than the three tests for the height itself. -/
namespace TreeThree.Front
open TreeResearch MultiOrder GlobalExchange CombLevels
open OuterAbsorption (Noncomb)
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

def allow (r : Nat) (T : TreeResearch.Tree (r+2)) :=
  ¬(Only (designated r) T ∧ Full (flat T))

theorem attain (r : Nat) : TREEn.u r ≤ 2 + peak 2 (allow r) := by
  let C := designated r
  obtain ⟨a,ha,pa,la⟩ := (peakSpec 2 (fun T : TreeResearch.Tree (r+2) => ¬Only C T)).1
  obtain ⟨b,hb,pb,lb⟩ := (peakSpec (W r) Noncomb).1
  have init : W r = 2 + a.length := by rw [la]; rfl
  have post : TreeLegal (W r) (b.map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hb
  have both := DecimalExchange.join ha (init ▸ post) (by
    intro x hx y hy
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hy
    rintro ⟨f⟩
    exact pa x hx (fun i => (f.label i).symm))
  have cap := (peakSpec 2 (allow r)).2 _ both (by
    intro T hT h
    rcases List.mem_append.mp hT with h1|h2
    · exact pa T h1 h.1
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h2
    have small := h.2
    rw [Collapse.flatten] at small
    exact pb S hS small)
  rw [List.length_append,List.length_map] at cap
  unfold TREEn.u
  omega

theorem upper (r : Nat) : 2 + peak 2 (allow r) ≤ TREEn.u r := by
  let C := designated r
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 2 (allow r)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec (TREEn.u r) ThreeOrMore).1
  apply Nat.le_of_not_gt
  intro gt
  have mapped : TreeLegal (TREEn.u r) (ys.map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have post : TreeLegal (2+xs.length) (ys.map (mono C)) := relax mapped (by omega)
  have played := DecimalExchange.join hx post (by
    intro x h y hy' e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    apply px x h
    obtain ⟨f⟩ := e
    have sub : FinalLines.E (flat x) z :=
      ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
    obtain ⟨s,rep,_⟩ := py z hz
    exact ⟨fun i => (f.label i).symm,OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩⟩)
  have bound := (peakSpec 2 (Collapse.external r)).2 _ played (by
    intro T hT h
    rcases List.mem_append.mp hT with inx|iny
    · obtain ⟨s,a,_⟩ := smallFull h.2
      exact px T inx ⟨h.1,s,a⟩
    · obtain ⟨U,hU,rfl⟩ := List.mem_map.mp iny
      have small := h.2
      rw [Collapse.flatten] at small
      exact VerifiedCombExchange.excluded (py U hU) (VerifiedCombExchange.included small))
  rw [List.length_append,List.length_map] at bound
  have eq := Collapse.height r
  unfold TREEn.w at eq
  omega

theorem reduction (r : Nat) : TREEn.u r = 2 + peak 2 (allow r) :=
  Nat.le_antisymm (attain r) (upper r)

def test (r : Nat) (T : TreeResearch.Tree (r+2)) : Bool :=
  !(decide (∀ i, T.colour i = designated r)) || Patterns.outside (flat T)

theorem test_iff (r : Nat) (T : TreeResearch.Tree (r+2)) :
    test r T = true ↔ allow r T := by
  rw [test,Bool.or_eq_true,Patterns.outside_iff]
  simp only [allow,Only,not_and_or,Bool.not_eq_true',decide_eq_false_iff_not]

def start (r : Nat) := 2 + Search.solve 2 (test r)

theorem spec (r : Nat) : TREEn.u r = start r := by
  rw [reduction,start,Search.correct,Search.rank]
  have e : (fun T => test r T = true) = allow r :=
    funext fun T => propext (test_iff r T)
  rw [e]

theorem three :
    TREE 3 = 4 * tower (Layers.endpoint (start 0) - 3) - 1 := by
  rw [←spec]
  exact Optimum.tree 0

#print axioms reduction
#print axioms three
end TreeThree.Front
