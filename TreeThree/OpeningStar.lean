import TreeThree.OpeningMark

/-! After 00 and 011, each zero and its descendants form a star.
Recolour the leaves of those stars zero, leaving the rest of the tree
unchanged. A reflected embedding may have to move a zero leaf back
to the centre of such a star. -/
namespace TreeThree.OpeningStar
open TreeResearch Small Pairs Opening OpeningMark
open StandardTree (Anc refl trans anti glb along left right)

abbrev source : Pair := (edge 0 0,path 0 1 1)
abbrev target : Pair := (edge 0 1,path 0 0 0)

def below (T : Bi) (x : V T) := ∃ a, T.colour a = 0 ∧ Anc T a x

noncomputable def code (T : Bi) : Bi := by
  classical
  exact { T with colour := fun x => if below T x then 0 else 1 }

variable {S T : Bi} {x y z : V T}

theorem zero : (code T).colour x = 0 ↔ below T x := by
  classical
  simp [code]

private theorem orig (h : T.colour x = 0) : below T x := ⟨x,h,refl x⟩

private theorem down (h : below T x) (a : Anc T x y) : below T y := by
  obtain ⟨u,hu,ux⟩ := h
  exact ⟨u,hu,trans ux a⟩

private theorem next (ht : after hit source T) (hx : T.colour x = 0) (a : Above T x y) :
    T.colour y = 1 :=
  (bit _).resolve_left (fun b => ht.2.1 (edge_iff.mpr ⟨x,y,hx,b,a⟩))

/-- Only the centre of a recoloured star can have a strict descendant. -/
private theorem centre (ht : after hit source T) (hx : below T x) (a : Above T x y) :
    T.colour x = 0 := by
  obtain ⟨u,hu,ux⟩ := hx
  by_cases eq : u = x
  · exact eq ▸ hu
  have b : Above T u x := ⟨ux,eq⟩
  exact (ht.2.2 (path_iff.mpr ⟨u,x,y,hu,next ht hu b,next ht hu (above_trans b a),b,a⟩)).elim

theorem accept (ht : after hit source T) : after hit target (code T) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := zeroExists ht.1
    intro all
    have eq : (code T).colour a = 1 := all a
    rw [zero.mpr (orig ha)] at eq
    contradiction
  · intro e
    obtain ⟨a,b,ha,hb,ab⟩ := edge_iff.mp e
    have eq := zero.mpr (down (T:=T) (x:=a) (y:=b) (zero.mp ha) ab.1)
    exact (by decide : (0 : Bit) ≠ 1) (eq.symm.trans hb)
  · intro e
    obtain ⟨a,b,c,ha,hb,_,ab,bc⟩ := path_iff.mp e
    exact ht.2.1 (edge_iff.mpr ⟨a,b,centre ht (zero.mp ha) ab,centre ht (zero.mp hb) bc,ab⟩)

variable (f : Embedding (code S) (code T))

private theorem coloured (i : V S) : below T (f.f i) ↔ below S i := by
  rw [←zero,←zero,f.label]

private theorem strict {i j : V S} (h : Above S i j) : Above T (f.f i) (f.f j) :=
  ⟨(f.infimum i j).symm.trans (congrArg f.f h.1),fun e => h.2 (f.inj e)⟩

private theorem chooseImage (ht : after hit source T) (i : V S) :
    ∃ v, Anc T v (f.f i) ∧ T.colour v = S.colour i ∧ (v ≠ f.f i → S.colour i = 0) := by
  rcases bit (S.colour i) with hi|hi
  · obtain ⟨u,hu,a⟩ := (coloured f i).mpr (orig hi)
    exact ⟨u,a,hu.trans hi.symm,fun _ => hi⟩
  refine ⟨f.f i,refl _,?_,fun h => (h rfl).elim⟩
  rw [hi]
  apply (bit _).resolve_left
  intro bad
  obtain ⟨u,hu,a⟩ := (coloured f i).mp (orig bad)
  have b : Above S u i := ⟨a,fun e => (by decide : (0 : Bit) ≠ 1)
    (hu.symm.trans ((congrArg _ e).trans hi))⟩
  have c := strict f b
  have col := centre ht ((coloured f u).mpr (orig hu)) c
  exact ht.2.1 (edge_iff.mpr ⟨_,_,col,bad,c⟩)

theorem reflect (hs : after hit source S) (ht : after hit source T)
    (cmp : E (code S) (code T)) : E S T := by
  obtain ⟨f⟩ := cmp
  let g (i : V S) := (chooseImage f ht i).choose
  have arch (i : V S) : Anc T (g i) (f.f i) := (chooseImage f ht i).choose_spec.1
  have col (i : V S) : T.colour (g i) = S.colour i := (chooseImage f ht i).choose_spec.2.1
  have moved (i : V S) : g i ≠ f.f i → S.colour i = 0 := (chooseImage f ht i).choose_spec.2.2
  have high {i j : V S} (a : Above S i j) : g i = f.f i ∧ Above T (f.f i) (g j) := by
    have cmp := strict f a
    constructor
    · by_contra ne
      have hi := moved i ne
      have back := centre ht ((coloured f i).mpr (orig hi)) cmp
      exact ht.2.1 (edge_iff.mpr ⟨_,_,(col i).trans hi,back,arch i,ne⟩)
    · by_cases eq : g j = f.f j
      · rw [eq]; exact cmp
      have hj := moved j eq
      have no : ¬ Anc T (g j) (f.f i) := by
        intro bad
        have above := (coloured f i).mp ⟨_,(col j).trans hj,bad⟩
        exact hs.2.1 (edge_iff.mpr ⟨_,_,centre hs above a,hj,a⟩)
      exact ⟨(along (t:=T) cmp.1 (arch j)).resolve_right no,fun h => no (h ▸ refl _)⟩
  have meet (i j : V S) : g (S.meet i j) = T.meet (g i) (g j) := by
    by_cases eq : i = j
    · subst j; rw [S.idem,T.idem]
    have fix : g (S.meet i j) = f.f (S.meet i j) := by
      by_cases e : S.meet i j = i
      · exact (high (j:=j) ⟨right i j,fun h => eq (e.symm.trans h)⟩).1
      exact (high (j:=i) ⟨left i j,e⟩).1
    have le (k : V S) (a : Anc S (S.meet i j) k) : Anc T (g (S.meet i j)) (g k) := by
      by_cases e : S.meet i j = k
      · rw [e]; exact refl _
      rw [fix]
      exact (high (i:=S.meet i j) (j:=k) ⟨a,e⟩).2.1
    apply anti (t:=T) (glb (le i (left i j)) (le j (right i j)))
    rw [fix,show f.f (S.meet i j) = T.meet (f.f i) (f.f j) from f.infimum i j]
    exact glb (trans (left _ _) (arch i)) (trans (right _ _) (arch j))
  refine ⟨⟨g,?_,col,meet⟩⟩
  intro i j eq
  have same : g (S.meet i j) = g j := by rw [meet,eq,T.idem]
  have check (k : V S) (a : Anc S (S.meet i j) k) (e : g k = g j) : S.meet i j = k := by
    by_contra ne
    obtain ⟨fix,above⟩ := high (i:=S.meet i j) (j:=k) ⟨a,ne⟩
    exact above.2 (fix.symm.trans (same.trans e.symm))
  exact (check i (left i j) eq).symm.trans (check j (right i j) rfl)

theorem transfer : score hit source ≤ score hit target :=
  reduce code reflect (fun _ _ => Nat.le_refl _) (fun _ => accept)

#print axioms transfer
end TreeThree.OpeningStar
