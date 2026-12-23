import TreeThree.OpeningCB

/-! Transfer from opening I into B. In a mixed tree the ones form a
single nonempty descendant cone. Two zero leaves recover its top.
Three leaves at the root distinguish the all-zero case. -/
namespace TreeThree.OpeningIB
open TreeResearch MultiOrder Small Pairs Opening OpeningMark
open OpeningCB (paint markCount readBack intoB)
open NativeAddresses (root above)
open StandardTree (Anc anti)

abbrev I : Pair := (edge 1 0, fan 0 1 1)

private def Tag (T : Bi) (z : V T) (m : Nat) : Prop :=
  (m = 3 ∧ z = root T ∧ ∀ x, T.colour x = 0) ∨
  (m = 2 ∧ z ≠ root T ∧ ∀ x, T.colour x = 1 ↔ Anc T z x)

private theorem classify {T : Bi} (h : after hit I T) : ∃ z m, Tag T z m := by
  by_cases mixed : ∃ x, T.colour x = 1
  · obtain ⟨x,hx⟩ := mixed
    obtain ⟨z,hz,minimal⟩ := extremum (fun x y => Above T y x) (fun x => T.colour x = 1)
      (fun _ h => h.2 rfl) (fun _ _ _ a b => above_trans b a)
      (List.ofFn id) ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,hx⟩
    have cone (y : V T) : T.colour y = 1 ↔ Anc T z y := by
      constructor
      · intro hy
        have closed : T.colour (T.meet z y) = 1 := by
          rcases bit (T.colour (T.meet z y)) with g|g
          · exact (h.2.2 (forkAt g hz hy (by intro e; rw [e,hz] at g; contradiction)
              (by intro e; rw [e,hy] at g; contradiction))).elim
          exact g
        by_contra ne
        exact minimal _ (List.mem_ofFn.mpr ⟨_,rfl⟩) closed ⟨meetLeft ..,ne⟩
      · intro le
        rcases bit (T.colour y) with g|g
        · exact (h.2.1 (edge_iff.mpr ⟨z,y,hz,g,le,by intro e; rw [←e,hz] at g; contradiction⟩)).elim
        exact g
    have nonroot : z ≠ root T := by
      intro eq
      exact h.1 (fun y => (cone y).mpr (by rw [eq]; exact above T y))
    exact ⟨z,2,.inr ⟨rfl,nonroot,cone⟩⟩
  · exact ⟨root T,3,.inl ⟨rfl,rfl,fun x => (bit _).resolve_right (fun hx => mixed ⟨x,hx⟩)⟩⟩

private theorem reflect {S T : Bi} {z : V S} {w : V T} {m n : Nat}
    (a : Tag S z m) (b : Tag T w n) (cmp : E (paint S z m) (paint T w n)) : E S T := by
  have counts := markCount cmp
  have two : 2 ≤ m := by rcases a with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  obtain ⟨f,eq⟩ := readBack two cmp
  refine ⟨⟨f.f,f.inj,?_,f.infimum⟩⟩
  intro x
  rcases a with ⟨rfl,_,pureS⟩|⟨rfl,proper,coneS⟩ <;>
    rcases b with ⟨rfl,rootEq,pureT⟩|⟨rfl,_,coneT⟩
  · exact (pureT _).trans (pureS x).symm
  · omega
  · have low : Anc T (f.f (root S)) (f.f z) := by
      change T.meet _ _ = _
      have maps : f.f (S.meet (root S) z) = T.meet (f.f (root S)) (f.f z) := f.infimum _ _
      rw [←maps,show S.meet (root S) z = root S from above S z]
    have high : Anc T (f.f z) (f.f (root S)) := by rw [eq,rootEq]; exact above ..
    exact (proper (f.inj (anti high low))).elim
  · apply sameBit (c:=1)
    rw [coneT,coneS,←eq]
    have maps : f.f (S.meet z x) = T.meet (f.f z) (f.f x) := f.infimum _ _
    unfold Anc
    rw [←maps]
    exact ⟨f.inj,congrArg _⟩

theorem transfer : 3 + score hit I ≤ score hit B := by
  classical
  have choose (T : Bi) : ∃ z m, after hit I T → Tag T z m := by
    by_cases h : after hit I T
    · obtain ⟨z,m,ok⟩ := classify h
      exact ⟨z,m,fun _ => ok⟩
    exact ⟨root T,2,fun g => (h g).elim⟩
  let loc (T : Bi) := (choose T).choose
  let count (T : Bi) := (choose T).choose_spec.choose
  have spec (T : Bi) : after hit I T → Tag T (loc T) (count T) := (choose T).choose_spec.choose_spec
  refine intoB (p:=I) [path 0 1 1,fan 0 1 1,edge 0 1] (by decide +kernel) loc count ?_
    (fun hs ht => reflect (spec _ hs) (spec _ ht))
  intro T ht
  change 0 < count T ∧ count T ≤ 3
  rcases spec T ht with ⟨h,_⟩|⟨h,_⟩ <;> omega

#print axioms transfer
end TreeThree.OpeningIB
