import FourLex
import GreedyClock

/-! Degree-by-degree domination for arbitrary homogeneous antichain histories.
The four-variable shadow comparison is applied after inserting each actual
move. The comparator is the decreasing lexicographic greedy history. -/
namespace DynamicLex
open Finset MonomialShadow LexDegree
open ControlledTriple (Triple Quad)
attribute [-instance] instDecidableEqFin

def ofQuad (x : Quad) : Exps 4 := fun i =>
  if i=0 then x.1.1 else if i=1 then x.1.2.1 else if i=2 then x.1.2.2 else x.2

def pivot (n : ℕ) (s : Triple) : Exps 4 := ofQuad (s,n-ControlledTriple.degree s)

theorem degree_quad (x : Quad) : degree (ofQuad x)=ControlledTriple.sum x := by
  simp [degree,ofQuad,ControlledTriple.sum,ControlledTriple.degree]

theorem pivot_degree {n : ℕ} {s : Triple} (hs : ControlledTriple.degree s≤n) :
    degree (pivot n s)=n := by
  rw [pivot,degree_quad]; unfold ControlledTriple.sum; dsimp; omega

noncomputable def shell (n : ℕ) : Family 4 := by
  classical exact (Fintype.piFinset (fun _ : Fin 4 => range (n+1))).filter (degree · = n)

theorem mem_shell {n : ℕ} {x : Exps 4} : x∈shell n ↔ degree x=n := by
  classical
  simp only [shell,mem_filter,Fintype.mem_piFinset,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro i; rcases fin4 i with rfl|rfl|rfl|rfl <;> unfold degree at h <;> omega

noncomputable def segment (n : ℕ) (s : Triple) : Family 4 := by
  classical exact (shell n).filter (leLex (pivot n s))

noncomputable def before (n : ℕ) (s : Triple) : Family 4 := by
  classical exact (segment n s).erase (pivot n s)

theorem mem_segment {n : ℕ} {s : Triple} {x : Exps 4} :
    x∈segment n s ↔ degree x=n ∧ leLex (pivot n s) x := by
  classical simp only [segment,mem_filter,mem_shell]

theorem segment_top (n : ℕ) (s : Triple) : Top n (segment n s) :=
  ⟨fun _ hx => (mem_segment.mp hx).1,
   fun _ hx _ dy h => mem_segment.mpr ⟨dy,le_trans (mem_segment.mp hx).2 h⟩⟩

theorem mem_pivot {n : ℕ} {s : Triple} (hs : ControlledTriple.degree s≤n) :
    pivot n s∈segment n s := mem_segment.mpr ⟨pivot_degree hs,le_refl _⟩

theorem card_segment {n : ℕ} {s : Triple} (hs : ControlledTriple.degree s≤n) :
    (segment n s).card=(before n s).card+1 := by
  classical exact (card_erase_add_one (mem_pivot hs)).symm

theorem coordinate_cases {x y : Exps 4} (hne : x≠y)
    (eq : degree x=degree y) : x 0≠y 0 ∨ x 1≠y 1 ∨ x 2≠y 2 := by
  by_contra! h
  apply hne; funext i
  rcases fin4 i with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · unfold degree at eq; omega

/-- At the new degree, every point strictly above the next pivot lies
weakly above the old pivot. In each reset case, feasibility bounds the
last nonfixed coordinate at that degree. -/
theorem preceding {n : ℕ} {s t : Triple} (feas : ControlledTriple.degree s≤n)
    (step : GreedyClock.step n s=some t) :
    ControlledTriple.degree t≤n+1 ∧ ∀ z∈before (n+1) t, leLex (pivot n s) z := by
  classical
  rcases s with ⟨a,b,c⟩
  cases c <;> cases b <;> cases a <;> simp [GreedyClock.step] at step <;> subst t
  all_goals
    constructor
    · simp [ControlledTriple.degree] at *; omega
    · intro z hz
      obtain ⟨hn,hm⟩ := mem_erase.mp hz
      obtain ⟨dz,lex⟩ := mem_segment.mp hm
      have neq := coordinate_cases hn (dz.trans (pivot_degree
        (by dsimp [ControlledTriple.degree] at feas ⊢; omega)).symm)
      simp [leLex,pivot,ofQuad,degree,ControlledTriple.degree] at neq lex dz feas ⊢; omega

/-- Shadows of the comparator cover the segment occurring before its next move. -/
theorem shadow_segment {n : ℕ} {s : Triple} (hs : ControlledTriple.degree s≤n)
    {z : Exps 4} (dz : degree z=n+1) (lex : leLex (pivot n s) z) :
    z∈upper (segment n s) := by
  have mem : bump (pivot n s) 3 ∈ upper (segment n s) :=
    mem_upper.mpr ⟨_,mem_pivot hs,3,rfl⟩
  apply (top_upper (segment_top n s)).2 _ mem _ dz
  simpa [leLex,bump] using lex

def Avoids (F : Family 4) (ys : List Quad) :=
  ∀ f∈F, ∀ y∈ys, ¬(∀ i, f i≤ofQuad y i)

theorem quad_le {x y : Quad} (h : ∀ i, ofQuad x i≤ofQuad y i) :
    ControlledTriple.le4 x y := by
  exact ⟨⟨by simpa [ofQuad] using h 0,by simpa [ofQuad] using h 1,
    by simpa [ofQuad] using h 2⟩,by simpa [ofQuad] using h 3⟩

theorem consume {n : ℕ} {s : Triple} {F : Family 4} {y : Quad} {ys : List Quad}
    (hs : ControlledTriple.degree s≤n) (hom : Homogeneous n F)
    (enough : (before n s).card≤F.card) (avoid : Avoids F (y::ys))
    (dy : ControlledTriple.sum y=n)
    (bad : ∀ z∈ys, ¬ControlledTriple.le4 y z ∧ ¬ControlledTriple.le4 z y) :
    let G := insert (ofQuad y) F
    Homogeneous (n+1) (upper G) ∧ (upper (segment n s)).card≤(upper G).card ∧
    Avoids (upper G) ys := by
  classical
  intro G
  have fresh : ofQuad y∉F := fun h => avoid _ h _ (by simp) (fun _ => le_rfl)
  have hG : Homogeneous n G := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact (degree_quad y).trans dy
    · exact hom x hx
  refine ⟨?_,FourLex.upper_min G _ hG (segment_top n s) ?_,?_⟩
  · intro x hx; obtain ⟨z,hz,i,rfl⟩ := mem_upper.mp hx; rw [bump_degree,hG _ hz]
  · rw [card_segment hs]; dsimp [G]; rw [card_insert_of_not_mem fresh]; omega
  · intro f hf z hz le
    obtain ⟨x,hx,i,rfl⟩ := mem_upper.mp hf
    have divides : ∀ j, x j≤ofQuad z j := by
      intro j; exact (Nat.le_add_right _ _).trans (le j)
    rcases mem_insert.mp hx with rfl | hx
    · exact (bad z hz).1 (quad_le divides)
    · exact avoid _ hx z (List.mem_cons_of_mem _ hz) divides

theorem end_shadow (n : ℕ) : upper (segment n (0,0,0))=shell (n+1) := by
  classical
  ext z; rw [mem_shell]
  constructor
  · exact (top_upper (segment_top n (0,0,0))).1 z
  · intro dz; apply shadow_segment (s:=(0,0,0)) (by simp [ControlledTriple.degree]) dz
    simp [leLex,pivot,ofQuad]; omega

theorem start_before (d : ℕ) : before d (d,0,0)=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨hn,hm⟩ := mem_erase.mp hz
  obtain ⟨dz,lex⟩ := mem_segment.mp hm
  have neq := coordinate_cases hn (dz.trans (pivot_degree
    (by simp [ControlledTriple.degree])).symm)
  simp [pivot,ofQuad,leLex,degree] at neq dz lex; omega

theorem dominates {n : ℕ} {s : Triple} {xs : List Triple}
    (run : GreedyClock.Run n s xs) :
    ∀ (ys : List Quad) (F : Family 4), ControlledTriple.degree s≤n →
    Homogeneous n F → (before n s).card≤F.card → Avoids F ys →
    ControlledTriple.Graded n ys →
    ys.Pairwise (fun x y => ¬ControlledTriple.le4 x y ∧ ¬ControlledTriple.le4 y x) →
    ys.length≤xs.length := by
  classical
  induction run with
  | stop n =>
    intro ys F hs hom enough avoid graded pair
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨dy,rest⟩ := graded
      obtain ⟨hG,cmp,free⟩ := consume hs hom enough avoid dy (List.pairwise_cons.mp pair).1
      cases ys with
      | nil => simp
      | cons z zs =>
        have eq : upper (insert (ofQuad y) F)=shell (n+1) := by
          apply eq_of_subset_of_card_le (fun x hx => mem_shell.mpr (hG x hx))
          rwa [← end_shadow]
        have hz : ofQuad z∈upper (insert (ofQuad y) F) := by
          rw [eq,mem_shell,degree_quad]; exact rest.1
        exact False.elim (free _ hz _ (by simp) (fun _ => le_rfl))
  | @more n s t xs step run ih =>
    intro ys F hs hom enough avoid graded pair
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨dy,rest⟩ := graded
      obtain ⟨bad,pw⟩ := List.pairwise_cons.mp pair
      obtain ⟨hG,cmp,free⟩ := consume hs hom enough avoid dy bad
      obtain ⟨ht,pred⟩ := preceding hs step
      have sub : before (n+1) t⊆upper (segment n s) := by
        intro x hx
        exact shadow_segment hs (mem_segment.mp (mem_erase.mp hx).2).1 (pred x hx)
      have tail := ih ys _ ht hG ((card_le_card sub).trans cmp) free rest pw
      simpa using tail

/-- The sharp homogeneous antichain bound with no extremal or simulation hypotheses. -/
theorem antichainBound : ControlledTriple.AntichainBound := by
  classical
  intro d ys _ graded pw
  obtain ⟨xs,run,count⟩ := GreedyClock.exactRun d
  have bound := dominates run ys ∅ (by simp [ControlledTriple.degree])
    (by simp [Homogeneous]) (by rw [start_before])
    (by simp [Avoids]) graded pw
  omega

#print axioms antichainBound

end DynamicLex
