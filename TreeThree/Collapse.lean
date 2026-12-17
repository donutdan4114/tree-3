import TREEn

/-! Collapse the three consecutive optimizations in Barstein §8 to a single
upward-closed family. The upper bound only needs monotonicity of the length of
the reserved tail. No exchange principle for the union is assumed. -/
namespace Collapse
open TreeResearch StandardTree GlobalExchange MultiOrder CombLevels
open TerminalAssembly (AtMostTwo)
open OuterAbsorption (Noncomb)

def external (r : Nat) (T : TreeResearch.Tree (r+2)) : Prop :=
  ¬ (Only (designated r) T ∧ AtMostTwo (flat T))

theorem flatten (C : Fin q) (T : Tree 1) : flat (mono C T) = T := by
  have e : (fun _ : Fin T.n => (0 : Fin 1)) = T.colour := by
    funext i
    exact Subsingleton.elim _ _
  change OpeningEquivalence.labels T (fun _ => 0) = T
  rw [e]; rfl

theorem initial (r : Nat) : TREEn.w r ≤ 2 + peak 2 (external r) := by
  let C := designated r
  obtain ⟨a, ha, pa, la⟩ := (peakSpec 2 (fun T : TreeResearch.Tree (r+2) => ¬Only C T)).1
  obtain ⟨b, hb, pb, lb⟩ := (peakSpec (W r) Noncomb).1
  obtain ⟨c, hc, pc, lc⟩ := (peakSpec (TREEn.u r) ThreeOrMore).1
  have hW : W r = 2 + a.length := by rw [la]; rfl
  have hu : TREEn.u r = W r + b.length := by rw [lb]; rfl
  have hbc : TreeLegal (W r) (b ++ c) := by
    apply DecimalExchange.join hb (hu ▸ hc)
    intro x hx y hy e
    obtain ⟨s, rep, _⟩ := pc y hy
    exact pb x hx (OuterReserveIdeal.downward x y e ⟨s,rep⟩)
  have mapped : TreeLegal (W r) ((b ++ c).map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hbc
  have played := DecimalExchange.join ha (hW ▸ mapped) (by
    intro x hx y hy
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy
    rintro ⟨f⟩
    exact pa x hx (fun i => (f.label i).symm))
  have bound := (peakSpec 2 (external r)).2 _ played (by
    intro T hT h
    rcases List.mem_append.mp hT with h1|h2
    · exact pa T h1 h.1
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h2
    have small := h.2
    rw [flatten] at small
    rcases List.mem_append.mp hS with hs|hs
    · obtain ⟨s,rep,_⟩ := smallFull small
      exact pb S hs ⟨s,rep⟩
    · exact VerifiedCombExchange.excluded (pc S hs) (VerifiedCombExchange.included small))
  simp only [List.length_append,List.length_map] at bound
  unfold TREEn.w
  omega

theorem upper (r : Nat) : 2 + peak 2 (external r) ≤ TREEn.w r := by
  let C := designated r
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 2 (external r)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec (TREEn.w r) AtMostTwo).1
  apply Nat.le_of_not_gt
  intro gt
  have mapped : TreeLegal (TREEn.w r) (ys.map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have post : TreeLegal (2 + xs.length) (ys.map (mono C)) := relax mapped (by omega)
  have played := DecimalExchange.join hx post (by
    intro x h y hy' e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    apply px x h
    obtain ⟨f⟩ := e
    have sub : FinalLines.E (flat x) z :=
      ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
    obtain ⟨s,rep,_⟩ := smallFull (py z hz)
    exact ⟨fun i => (f.label i).symm,
      VerifiedCombExchange.isSmall (OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩)
        ⟨z,py z hz,sub⟩⟩)
  have bound := (peakSpec 2 (fun _ : TreeResearch.Tree (r+2) => True)).2 _ played (fun _ _ => trivial)
  simp only [List.length_append,List.length_map] at bound
  have h := TREEn.front r
  rw [OpeningEquivalence.exactOpening (r+2)] at h
  omega

theorem height (r : Nat) : TREEn.w r = 2 + peak 2 (external r) :=
  Nat.le_antisymm (initial r) (upper r)

#print axioms height
end Collapse
