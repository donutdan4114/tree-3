import TreeThree.FanWritten

/-! Write any tree avoiding the pattern by recursion on the input size. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

variable {p : Fin m → Mono} {g : Fin n → Mono} {X : Mono} {r : Nat}
  {R : Fin r → Option (Fin n)} {L : Fin d → Option (Fin m × Fin n)}

theorem State.place (s : State d j h p) (a : Domain d (graft 0 p) (graft 0 g)) :
    ∃ k r R L, Mode (width d m) (live d j m) k r ∧ Served p g r d R L ∧
      ∀ b v, L b = some v → r < k := by
  have nd := arity a.1
  by_cases full : m=d → n=d
  · obtain ⟨R,L,q⟩ := served s.hd s.hj s.le s.md nd full s.low a.2
    exact ⟨_,_,R,L,.inl ⟨rfl,rfl⟩,q,fun _ _ _ =>
      Nat.lt_of_lt_of_le (Nat.sub_lt s.ha (by decide)) s.an⟩
  have eq : m = d := by omega
  obtain ⟨R,q⟩ := servedPlain (p:=p) (f:=g) (d:=d) (by omega)
  refine ⟨d-1,d-1,R,_,.inr ?_,q,fun _ _ e => by cases e⟩
  have := s.hd
  have := s.le
  have := s.hj
  simp only [width,live,if_neg (by omega : ¬ m < d)]
  exact ⟨by omega,trivial,by omega⟩

theorem State.label (s : State d j h p) (a : Domain d (graft 0 p) (graft 0 g))
    (c : Served p g r d R L) : ∃ W, Labels s g L W := by
  let t : Fin d × Mono := (⟨0,Nat.lt_of_lt_of_le (by decide) s.hd⟩,leaf)
  let u (x : Fin m × Fin n) := (Fin.castLE s.md x.1, s.sub x.1 (g x.2))
  refine ⟨fun i => (L i).elim t u,?_,?_⟩
  · intro b w
    rw [w]; rfl
  intro b v i w
  rw [w]
  exact ⟨rfl,rfl,(a.down (enterChild _ g i (ident _))).1,c.miss w⟩

theorem State.build (s : State d j h p) (out : Enters X (graft 0 g)) (into : Enters (graft 0 g) X)
    (a : Domain d (graft 0 p) (graft 0 g)) (child : ∀ i, ∃ Y, Written s (g i) Y) :
    ∃ Y, Written s X Y := by
  obtain ⟨k,r,R,L,mode,c,list⟩ := s.place a
  obtain ⟨W,label⟩ := s.label a c
  choose F run using child
  let G (i) := (R i).elim s.C F
  have pad (b) (e : R b = none) : G b = s.C := by unfold G; rw [e]; rfl
  have step (b i) (e : R b = some i) : Written s (g i) (G b) := by
    unfold G; rw [e]; exact run i
  have good (b) : Low d (j-1) (G b) ∧ Enters s.C (G b) ∧ ¬ Enters s.Z (G b) := by
    cases w : R b with
    | none => rw [pad _ w]; exact ⟨s.lc,ident _,s.zc⟩
    | some i =>
      have z := (step b i w).info
      exact ⟨z.low,z.hit,z.avoid⟩
  have lim : r ≤ k ∧ k ≤ d ∧ 2 ≤ k := by
    have := s.hn
    have := s.an
    have := s.nd
    unfold Mode at mode
    omega
  have all := label.rank
  have pos := frameContains (G:=G) s.hn s.ha s.an mode all.1 all.2.2
    (fun i => by rw [←s.c]; exact (good i).2.1)
  rw [←s.c] at pos
  refine ⟨_,.make out into mode c label list pad step
    ⟨frameLow s.hd s.hj s.le s.an s.nd s.ad mode label.low (fun i => (good i).1),
      ⟨k,lim.2.2,_,rfl⟩,?_,pos.1,pos.2,?_⟩⟩
  · exact codingPrice c lim.1 lim.2.1 (embSize into) s.cost pad
      (fun b i e => (step b i e).info.cost) label.pad label.cost
  rw [s.z]
  exact frameSafe s.ha s.an mode all.2.1
    (fun i => by rw [←s.z]; exact (good i).2.2)

theorem State.write (s : State d j h p) (X : Mono) (a : Domain d (graft 0 p) X) :
    ∃ Y, Written s X Y := by
  obtain ⟨n,g,out,into⟩ := splitMono X
  have b := a.down into
  apply s.build out into b
  intro i
  exact s.write _ (b.down (enterChild _ g i (ident _)))
termination_by X.nodes.length
decreasing_by exact (shrink g i).trans_le (embSize into)

#print axioms State.place
#print axioms State.label
#print axioms State.build
#print axioms State.write
end TreeThree.FanCut
end
