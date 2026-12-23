import TreeThree.Fifth

/-! The true colour block and both turn-six continuation problems. -/
namespace TreeThree.Fifth
open TreeResearch GlobalExchange
open Small (Bi E hit)
open DGoal (Eligible F L)
open Phase (Best Divided)
open MultiOrder (W Only paint)
open OpeningHC (D)
open OpeningLift (anyTree)
open FriedmanOrderBridge (TREE)

def Follow (p Y : Bi) := (p = F ∧ Y = chain5) ∨ (p = L ∧ Y = stars5)
def allowed (A : Opening.Game) (p Y T : Bi) := (Opening.after A D T ∧ ¬ E p T) ∧ ¬ E Y T
noncomputable def value (A : Opening.Game) (p Y : Bi) := peak 6 (allowed A p Y)

theorem ok {p Y : Bi} (h : Follow p Y) :
    (p = F ∨ p = L) ∧ Eligible p Y ∧ Y.n = 5 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl rfl,(T5.readyAt T5.chain T5.chain.extra T5.chain.contains).1,rfl⟩
  exact ⟨.inr rfl,(T5.readyAt T5.stars T5.stars.extra T5.stars.contains).1,rfl⟩

theorem fromFour {p x y z : Bi} {tail : List Bi}
    (best : Best 2 hit (x::y::z::tail))
    (hx : E x D.1 ∧ E D.1 x) (hy : E y D.2 ∧ E D.2 y) (hz : E z p ∧ E p z) :
    Best 5 (Eligible p) tail := by
  have h := MustPlay.suffix (pre:=[x,y,z]) (tail:=tail) best
  have eq : MustPlay.remaining hit [x,y,z] = Eligible p := by
    funext T
    apply propext
    constructor
    · rintro ⟨a,n⟩
      exact ⟨⟨a,fun e => n x (by simp) (ProfileTrees.law.trans hx.1 e),
        fun e => n y (by simp) (ProfileTrees.law.trans hy.1 e)⟩,
        fun e => n z (by simp) (ProfileTrees.law.trans hz.1 e)⟩
    rintro ⟨⟨a,b,c⟩,d⟩
    refine ⟨a,?_⟩
    intro T m e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact b (ProfileTrees.law.trans hx.2 e)
    · exact c (ProfileTrees.law.trans hy.2 e)
    exact d (ProfileTrees.law.trans hz.2 e)
  rw [eq] at h
  exact h

theorem ne : F ≠ L := by
  intro e
  have h : ¬ E F L := by
    have no : Alphabet.fits F L = false := by decide +kernel
    exact fun q => Bool.false_ne_true (no.symm.trans (Alphabet.fits_iff.mpr q))
  exact h (e ▸ ProfileTrees.law.refl _)

theorem afterFive {p Y : Bi} {xs : List Bi} (h : Follow p Y)
    (opt : Best 5 (Eligible p) xs) :
    ∃ X tail, xs = X::tail ∧ E X Y ∧ E Y X ∧ Best 6 (allowed hit p Y) tail := by
  obtain ⟨which,legal,sz⟩ := ok h
  cases xs with
  | nil =>
    obtain ⟨_,m,_⟩ := MustPlay.initial opt legal sz.le
    contradiction
  | cons X tail =>
    have same : E X Y ∧ E Y X := by
      have cases := choice which opt
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (cases.resolve_right (fun e => ne e.1)).2
      exact (cases.resolve_left (fun e => ne e.1.symm)).2
    refine ⟨X,tail,rfl,same.1,same.2,?_⟩
    have rest := MustPlay.suffix (pre:=[X]) (tail:=tail) opt
    have eq : MustPlay.remaining (Eligible p) [X] = allowed hit p Y := by
      funext T
      apply propext
      refine ⟨fun ⟨a,b⟩ => ⟨a,fun e => b X (.head _) (ProfileTrees.law.trans same.1 e)⟩,?_⟩
      rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      intro Z m e
      obtain rfl := List.mem_singleton.mp m
      exact b (ProfileTrees.law.trans same.2 e)
    rw [eq] at rest
    exact rest

theorem exactResidual {p Y : Bi} (h : Follow p Y) :
    DFour.residual p = 1 + value hit p Y := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 5 (Eligible p)).1
  obtain ⟨X,tail,rfl,_,_,_,_,len⟩ := afterFive h ⟨a,b,c⟩
  change (X::tail).length = DFour.residual p at c
  change tail.length = value hit p Y at len
  rw [List.length_cons] at c
  omega

theorem colour : W 0 = 6 + max (value hit F chain5) (value hit L stars5) := by
  rw [DTwo.colour,exactResidual (Y:=chain5) (.inl ⟨rfl,rfl⟩),
    exactResidual (Y:=stars5) (.inr ⟨rfl,rfl⟩)]
  omega

def Starts (xs : List Bi) :=
  ∃ x y z X tail p Y, xs = x::y::z::X::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧ Follow p Y ∧
    DFour.Wins p ∧ E z p ∧ E p z ∧ E X Y ∧ E Y X ∧ Best 6 (allowed hit p Y) tail

theorem forced {xs : List Bi} (h : Forced.Starts xs) (opt : Best 2 hit xs) : Starts xs := by
  obtain ⟨x,y,z,ys,p,rfl,hx,hy,hp,w,hz⟩ := h
  have late := fromFour opt hx hy hz
  have existsY : ∃ Y, Follow p Y := hp.elim (fun e => ⟨_,.inl ⟨e,rfl⟩⟩) (fun e => ⟨_,.inr ⟨e,rfl⟩⟩)
  obtain ⟨Y,k⟩ := existsY
  obtain ⟨X,tail,rfl,a,b,c⟩ := afterFive k late
  exact ⟨x,y,z,X,tail,p,Y,rfl,hx,hy,k,w,hz.1,hz.2,a,b,c⟩

theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2) (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,h,start,div⟩ := Phase.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,h,forced start div.1,div⟩

#print axioms afterFive
#print axioms colour
#print axioms three
end TreeThree.Fifth
