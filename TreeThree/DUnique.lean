import TreeThree.OpeningOne

/-! Every longest colour play starts with the two full-size terms of
D, up to relabelling vertices. Strict comparisons of canonical pairs
need a separate extension argument for actual undersized terms. -/
namespace TreeThree.DUnique
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark
open OpeningHC (D E₀ F G I J K)
open MultiOrder (W)

theorem reverse {S T : Bi} (e : E S T) (eq : S.n = T.n) : E T S := by
  obtain ⟨f⟩ := e
  have bij : Function.Bijective f.f :=
    (Fintype.bijective_iff_injective_and_card f.f).mpr
      ⟨fun _ _ h => f.inj h,by rw [Fintype.card_fin,Fintype.card_fin,eq]⟩
  let g := Equiv.ofBijective f.f bij
  have section_ (x : V T) : f.f (g.symm x) = x := g.apply_symm_apply _
  refine ⟨⟨g.symm,fun {_ _} h => g.symm.injective h,?_,?_⟩⟩
  · intro x
    exact (f.label (g.symm x)).symm.trans (congrArg T.colour (section_ x))
  intro x y
  apply f.inj
  rw [section_,f.infimum,section_,section_]

theorem canonical {p : Pair} (m : p ∈ raw) : p = D ∨ score hit p < score hit D := by
  obtain ⟨b,c,i,j,k⟩ := OpeningFive.drops
  obtain ⟨a,f,g⟩ := OpeningTwo.gaps
  have e := OpeningOne.strict
  have ltA : score hit A < score hit D := by omega
  have ltB : score hit B < score hit D := by omega
  have ltC : score hit C < score hit D := by omega
  have ltF : score hit F < score hit D := by omega
  have ltG : score hit G < score hit D := by omega
  have ltI : score hit I < score hit D := by omega
  simp only [raw,row,row00,row01,row10,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr ltA
  · exact .inr ltB
  · exact .inr ltC
  · exact .inl rfl
  · exact .inr (Nat.lt_of_le_of_lt j e)
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.antichainToC ltC)
  · exact .inr e
  · exact .inr (Nat.lt_of_le_of_lt (OpeningHC.leavesToB (a:=0) (b:=1) (by decide)) ltB)
  · exact .inr ltF
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.subtreeToC ltC)
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.mixedToC ltC)
  · exact .inr (Nat.lt_of_le_of_lt k e)
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.shortToA ltA)
  · exact .inr ltG
  · exact .inr (Nat.lt_of_le_of_lt (OpeningHC.leavesToB (a:=1) (b:=0) (by decide)) ltB)
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.chainToC ltC)
  · exact .inr (Nat.lt_of_le_of_lt OpeningHC.hToC ltC)
  exact .inr ltI

private theorem delay {k : Nat} {xs : List Bi} (ok : TreeLegal k xs) :
    TreeLegal (k+1) xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.le.step ok.1,ok.2.1,ih ok.2.2⟩

private theorem chain {S T U : Bi} (a : E S T) (b : E T U) : E S U := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨g.comp f⟩

/-- A strictly larger covering term can be inserted before the old one,
leaving the rest of the play in its original order. -/
private theorem insert {k : Nat} {xs : List Bi} {x u : Bi} (ok : TreeLegal k (x::xs))
    (fits : u.n ≤ k) (sub : E x u) (no : ¬ E u x) : TreeLegal k (u::x::xs) := by
  refine ⟨fits,?_,delay ok⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · exact no
  exact fun e => ok.2.1 _ m (chain sub e)

theorem «prefix» {xs : List Bi} (ok : TreeLegal 2 xs) (hitAll : ∀ x∈xs, hit x)
    (opt : 2 + xs.length = W 0) :
    ∃ x y zs, xs = x::y::zs ∧ (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) := by
  have exactD := OpeningOne.colour
  have upper (ys : List Bi) (play : TreeLegal 2 ys) (all : ∀ t ∈ ys, hit t) :
      ys.length ≤ xs.length := by
    have le := (peakSpec 2 hit).2 ys play all
    change 2 + xs.length = 2 + peak 2 hit at opt
    omega
  match xs with
  | [] | [_] => simp only [List.length_nil,List.length_cons] at opt; omega
  | x::y::zs =>
    obtain ⟨p,m,fx,fy⟩ := cover ok.1 ok.2.2.1 (hitAll _ (.head _))
      (hitAll _ (.tail _ (.head _))) (ok.2.1 _ (.head _))
    have bound : zs.length ≤ score hit p := by
      apply (peakSpec 4 (after hit p)).2 _ ok.2.2.2.2
      exact fun _ h => ⟨hitAll _ (.tail _ (.tail _ h)),
        fun e => ok.2.1 _ (.tail _ h) (chain fx e),
        fun e => ok.2.2.2.1 _ h (chain fy e)⟩
    have len : zs.length = score hit D := by
      rw [List.length_cons,List.length_cons] at opt
      omega
    have eq : p = D := (canonical m).resolve_right (by omega)
    subst p
    obtain ⟨s,t,hx,hy,bad⟩ := valid m
    refine ⟨x,y,zs,rfl,⟨fx,?_⟩,fy,?_⟩
    · by_contra no
      have cap := upper _ (insert ok s.le fx no) (by
        intro z h
        rcases List.mem_cons.mp h with rfl|h
        · exact hx
        exact hitAll _ h)
      exact Nat.not_succ_le_self _ cap
    by_contra no
    have play : TreeLegal 2 (D.1::D.2::y::zs) := by
      refine ⟨s.le,?_,insert ok.2.2 t.le fy no⟩
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact bad
      exact fun e => ok.2.1 _ h (chain fx e)
    have cap := upper _ play (by
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact hx
      rcases List.mem_cons.mp h with rfl|h
      · exact hy
      exact hitAll _ (.tail _ h))
    exact Nat.not_succ_le_self _ cap

#print axioms reverse
#print axioms canonical
#print axioms «prefix»
end TreeThree.DUnique
