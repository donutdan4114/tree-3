import TreeThree.OpeningChainSort

/-! A tree avoiding 01 has entire zero subtrees. Contract each such
subtree to its root for the purpose of computing meets of distinct
vertices, retaining all vertices and colours. The result has zero
stars. On the source family every zero subtree is a chain. -/
namespace TreeThree.OpeningChain
open TreeResearch Small Opening OpeningMark
open StandardTree (Anc anti trans glb along depth depthStrict left right)

abbrev Closed (T : Bi) := ¬ E (edge 0 1) T

variable {T S : Bi} {x y z : V T}

private theorem down (h : Closed T) (a : Anc T x y) (hx : T.colour x = 0) :
    T.colour y = 0 := by
  apply (bit _).resolve_right
  intro hy
  exact h (edge_iff.mpr ⟨x,y,hx,hy,a,by rintro rfl; rw [hx] at hy; contradiction⟩)

private theorem existsKey (T : Bi) (x : V T) :
    ∃ p, Anc T p x ∧ T.colour p = T.colour x ∧ (T.colour x = 1 → p = x) ∧
      ∀ z, Anc T z x → T.colour z = 0 → T.colour x = 0 → Anc T p z := by
  rcases bit (T.colour x) with hx|hx
  · let P (z : V T) := Anc T z x ∧ T.colour z = 0
    obtain ⟨p,⟨px,hp⟩,min⟩ := extremum (fun a b => Above T b a) P
      (fun _ e => e.2 rfl) (fun _ _ _ a b => above_trans b a)
      (List.finRange T.n) ⟨x,StandardTree.memAll _,StandardTree.refl _,hx⟩
    refine ⟨p,px,hp.trans hx.symm,by intro a; rw [hx] at a; contradiction,?_⟩
    intro z zx hz _
    rcases along px zx with q|q
    · exact q
    by_cases eq : z=p
    · rw [eq]; exact StandardTree.refl _
    exact (min z (StandardTree.memAll _) ⟨zx,hz⟩ ⟨q,eq⟩).elim
  · exact ⟨x,StandardTree.refl _,rfl,fun _ => rfl,
      fun _ _ _ hz => by rw [hx] at hz; contradiction⟩

/-- The first zero above a zero, and the vertex itself for a one. -/
noncomputable def key (T : Bi) (x : V T) := (existsKey T x).choose

theorem up (T : Bi) (x : V T) : Anc T (key T x) x := (existsKey T x).choose_spec.1

theorem label (T : Bi) (x : V T) : T.colour (key T x) = T.colour x :=
  (existsKey T x).choose_spec.2.1

theorem keep (hx : T.colour x = 1) : key T x = x := (existsKey T x).choose_spec.2.2.1 hx

theorem common (h : Closed T) (a : Anc T x y) (hx : T.colour x = 0) :
    key T x = key T y := by
  have hy := down h a hx
  have b := (existsKey T y).choose_spec.2.2.2 x a hx hy
  apply anti
  · exact (existsKey T x).choose_spec.2.2.2 _ b ((label T y).trans hy) hx
  · exact (existsKey T y).choose_spec.2.2.2 _ (trans (up T x) a) ((label T x).trans hx) hy

theorem fixed (h : Closed T) (x : V T) : key T (key T x) = key T x := by
  rcases bit (T.colour (key T x)) with b|b
  · exact common h (up T x) b
  exact keep b

private theorem mono (h : Closed T) (a : Anc T x y) : Anc T (key T x) (key T y) := by
  rcases bit (T.colour x) with hx|hx
  · rw [common h a hx]
    exact StandardTree.refl _
  rw [keep hx]
  rcases along a (up T y) with b|b
  · exact b
  rcases bit (T.colour (key T y)) with hy|hy
  · have := down h b hy
    rw [hx] at this
    contradiction
  rwa [keep ((label T y).symm.trans hy)]

private theorem meetFixed (h : Closed T) (x y : V T) :
    key T (T.meet (key T x) (key T y)) = T.meet (key T x) (key T y) := by
  rcases bit (T.colour (T.meet (key T x) (key T y))) with b|b
  · apply anti (up T _)
    rw [common h (left _ _) b,fixed h]
    exact left _ _
  exact keep b

theorem project (h : Closed T) (x y : V T) :
    key T (T.meet x y) = T.meet (key T x) (key T y) := by
  apply anti (glb (mono h (left x y)) (mono h (right x y)))
  have a : Anc T (T.meet (key T x) (key T y)) (T.meet x y) :=
    glb (trans (left _ _) (up T x)) (trans (right _ _) (up T y))
  have b := mono h a
  rwa [meetFixed h] at b

noncomputable def inf (T : Bi) (x y : V T) := if x=y then x else key T (T.meet x y)

private theorem inf_id (T : Bi) (x : V T) : inf T x x = x := if_pos rfl

private theorem inf_symm (T : Bi) (x y : V T) : inf T x y = inf T y x := by
  by_cases e : x=y
  · rw [e]
  rw [inf,if_neg e,inf,if_neg (Ne.symm e),T.comm]

theorem key_inf (h : Closed T) (x y : V T) :
    key T (inf T x y) = T.meet (key T x) (key T y) := by
  by_cases e : x=y
  · rw [e,inf_id,T.idem]
  rw [inf,if_neg e,fixed h,project h]

private theorem inf_fix (h : Closed T) (e : x ≠ y) : key T (inf T x y) = inf T x y := by
  rw [inf,if_neg e,fixed h]

private theorem inf_assoc (h : Closed T) (x y z : V T) :
    inf T (inf T x y) z = inf T x (inf T y z) := by
  have eq : key T (inf T (inf T x y) z) = key T (inf T x (inf T y z)) := by
    rw [key_inf h,key_inf h,key_inf h,key_inf h,T.assoc]
  by_cases same : x=y ∧ y=z
  · rw [same.1,same.2,inf_id]
  have a : key T (inf T (inf T x y) z) = inf T (inf T x y) z := by
    by_cases e : inf T x y = z
    · have ne : x ≠ y := by
        intro p
        rw [p,inf_id] at e
        exact same ⟨p,e⟩
      rw [←e,inf_id,inf_fix h ne]
    exact inf_fix h e
  have b : key T (inf T x (inf T y z)) = inf T x (inf T y z) := by
    by_cases e : x = inf T y z
    · have ne : y ≠ z := by
        intro p
        rw [←p,inf_id] at e
        exact same ⟨e,p⟩
      rw [e,inf_id,inf_fix h ne]
    exact inf_fix h e
  exact a.symm.trans (eq.trans b)

private theorem inf_linear (h : Closed T) (x y z : V T)
    (a : inf T x z = x) (b : inf T y z = y) : inf T x y = x ∨ inf T y x = y := by
  by_cases ex : x=z
  · exact Or.inr (by rwa [ex])
  by_cases ey : y=z
  · exact Or.inl (by rwa [ey])
  by_cases ne : x=y
  · exact Or.inl (by rw [ne,inf_id])
  have fx := inf_fix h ex
  have fy := inf_fix h ey
  rw [a] at fx
  rw [b] at fy
  rcases T.ancestorsLinear (key T x) (key T y) (key T z)
    (by rw [←key_inf h,a]) (by rw [←key_inf h,b]) with p|p
  · exact Or.inl (by rw [inf,if_neg ne,project h,p,fx])
  · exact Or.inr (by rw [inf,if_neg (Ne.symm ne),project h,p,fy])

noncomputable def star (T : Bi) (h : Closed T) : Bi where
  n := T.n
  nonempty := T.nonempty
  colour := T.colour
  meet := inf T
  idem := inf_id T
  comm := inf_symm T
  assoc := inf_assoc h
  ancestorsLinear := inf_linear h

private theorem aboveZero {h : Closed T} (a : Above (star T h) x y) (hx : T.colour x = 0) :
    key T y = x ∧ T.colour y = 0 := by
  have eq : inf T x y = x := a.1
  rw [inf,if_neg a.2] at eq
  have m : T.colour (T.meet x y) = 0 := (label T _).symm.trans ((congrArg _ eq).trans hx)
  exact ⟨(common h (right x y) m).symm.trans eq,down h (right x y) m⟩

theorem legal (h : Closed T) (ok : hit T) :
    after hit (edge 0 1,path 0 0 0) (star T h) := by
  refine ⟨ok,?_,?_⟩
  · intro e
    obtain ⟨x,y,hx,hy,xy⟩ := edge_iff.mp e
    have eq := (aboveZero xy hx).2
    change T.colour y = 1 at hy
    rw [eq] at hy
    contradiction
  · intro e
    obtain ⟨x,y,z,hx,_,_,xy,yz⟩ := path_iff.mp e
    have eq := (aboveZero xy hx).1
    have fy := inf_fix (T:=T) h (x:=y) (y:=z) yz.2
    change inf T y z = y ∧ _ at yz
    rw [yz.1] at fy
    exact xy.2 (eq.symm.trans fy)

private theorem onChain (h : Closed T) (no : ¬ E (fan 0 0 0) T)
    (m : T.colour (T.meet x y) = 0) :
    T.meet x y = x ∨ T.meet x y = y := by
  by_cases lx : T.meet x y = x
  · exact Or.inl lx
  by_cases ly : T.meet x y = y
  · exact Or.inr ly
  exact (no (forkAt m (down h (left _ _) m) (down h (right _ _) m) lx ly)).elim

/-- Rechoose the image of each vertex inside its target component.
Within zero chains this preserves order. Meets coloured one are unchanged. -/
theorem reflect (hs : Closed S) (ht : Closed T)
    (s : ¬ E (fan 0 0 0) S) (t : ¬ E (fan 0 0 0) T)
    (e : E (star S hs) (star T ht)) : E S T := by
  obtain ⟨f⟩ := e
  obtain ⟨g,inj,keys,sorted⟩ :=
    arrange (key T) (depth S) (depth T) f.f (fun _ _ eq => f.inj eq)
  have col (x : V S) : T.colour (g x) = S.colour x := by
    rw [←label T,keys,label]
    exact f.label x
  have meets (x y : V S) : key T (T.meet (g x) (g y)) = key T (f.f (inf S x y)) := by
    have eq : f.f (inf S x y) = inf T (f.f x) (f.f y) := f.infimum x y
    rw [project ht,keys,keys,eq,key_inf ht]
  have meetCol (x y : V S) : T.colour (T.meet (g x) (g y)) = S.colour (S.meet x y) := by
    rw [←label T,meets,label,show T.colour (f.f (inf S x y)) = S.colour (inf S x y)
      from f.label _]
    by_cases ne : x=y
    · rw [ne,inf_id,S.idem]
    rw [inf,if_neg ne,label]
  have forward {x y : V S} (a : Above S x y) (m : S.colour (S.meet x y) = 0) :
      T.meet (g x) (g y) = g x := by
    have tm := (meetCol x y).trans m
    have eq := (common ht (left _ _) tm).symm.trans (common ht (right _ _) tm)
    have le := sorted x y eq (depthStrict (t:=S) a.1 a.2)
    rcases onChain ht t tm with q|q
    · exact q
    have rev : Anc T (g y) (g x) := (T.comm _ _).trans q
    have lt := depthStrict rev (fun same => a.2 (inj same.symm))
    omega
  refine ⟨⟨g,fun e => inj e,col,?_⟩⟩
  intro x y
  by_cases ne : x=y
  · rw [ne,S.idem,T.idem]
  rcases bit (S.colour (S.meet x y)) with m|m
  · rcases onChain hs s m with a|a
    · exact (congrArg g a).trans (forward ⟨a,ne⟩ m).symm
    rw [S.comm] at a m ⊢
    rw [T.comm]
    exact (congrArg g a).trans (forward ⟨a,Ne.symm ne⟩ m).symm
  · have k := meets x y
    rw [inf,if_neg ne,keep m,←keys,
      keep ((col _).trans m),keep ((meetCol x y).trans m)] at k
    exact k.symm

noncomputable def code (T : Bi) : Bi := by
  classical exact if h : Closed T then star T h else T

theorem code_eq (h : Closed T) : code T = star T h := by
  classical
  exact dif_pos h

theorem chainToStar :
    score hit (edge 0 1,fan 0 0 0) ≤ score hit (edge 0 1,path 0 0 0) := by
  apply OpeningMark.reduce code
  · rintro S T ⟨_,hs,s⟩ ⟨_,ht,t⟩ e
    rw [code_eq hs,code_eq ht] at e
    exact reflect hs ht s t e
  · rintro S ⟨_,hs,_⟩
    rw [code_eq hs]
    exact Nat.le_refl _
  · rintro S ⟨ok,hs,_⟩
    rw [code_eq hs]
    exact legal hs ok

#print axioms star
#print axioms reflect
#print axioms chainToStar
end TreeThree.OpeningChain
