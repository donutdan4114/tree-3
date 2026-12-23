import TreeThree.SixClass
import TreeThree.SevenArms

/-! Covering the seventh move by the two remaining edges or two
singleton side branches. The marked child must be a direct copy of z. -/
namespace TreeThree.SixClass
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E hit)
open DGoal (F L)
open EJPrelude (M blocker)
open DModel (Obj raw view)
open T5 (pair frame Setup)
open EJ (into)
open EChain (tag)
open Phase (Best)

variable {p q X Y : Small.Bi} {z a y w : Bi} {xs : List Small.Bi}

def twoSides (z : Bi) (i j : Fin 2) :=
  frame z (fun t : Fin 2 => if t=0 then leaf i else leaf j)

theorem twoSize (h : z.nodes.length=4) (i j : Fin 2) :
    (twoSides z i j).nodes.length=7 := by
  rw [twoSides,T5.frameSize h]
  simp [List.finRange,List.ofFn_succ]
  rfl

private theorem aLeaf (U : Bi) : ∃ k, Enters (leaf k) U := by
  by_cases h : EJ.Has U
  · exact ⟨B,h⟩
  exact ⟨C,DModel.green h⟩

private theorem wideInto {n : Nat} {us : Fin n → Bi} {i j k : Fin n}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (mark : Enters z (us i)) :
    ∃ b c, Enters (twoSides z b c) (graft C us) := by
  obtain ⟨b,eb⟩ := aLeaf (us j)
  obtain ⟨c,ec⟩ := aLeaf (us k)
  let f : Fin (2+1) → Fin n := Fin.cases i (fun t => if t=0 then j else k)
  refine ⟨b,c,(constructorLaw ..).mpr (.inl ⟨rfl,f,?_,?_⟩)⟩
  · intro u v eq
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => rfl
      | succ v =>
        rcases EJPrelude.twoCases v with rfl|rfl
        · exact (ij eq).elim
        exact (ik eq).elim
    | succ u =>
      cases v using Fin.cases with
      | zero =>
        rcases EJPrelude.twoCases u with rfl|rfl
        · exact (ij eq.symm).elim
        exact (ik eq.symm).elim
      | succ v =>
        rcases EJPrelude.twoCases u with rfl|rfl <;> rcases EJPrelude.twoCases v with rfl|rfl
        · rfl
        · exact (jk eq).elim
        · exact (jk eq.symm).elim
        rfl
  intro u
  cases u using Fin.cases with
  | zero => exact mark
  | succ u =>
    rcases EJPrelude.twoCases u with rfl|rfl
    · exact eb
    exact ec

private theorem smallSide {n : Nat} {us : Fin n → Bi} {i : Fin n}
    (other : ∀ j k, i≠j → i≠k → j=k) (exactTag : Enters (us i) z)
    (sides : ∀ j, i≠j → Enters (us j) (tag 1)) :
    Enters (graft C us) (pair z (tag 1)) := by
  let f : Fin n → Fin 2 := fun j => if i=j then 0 else 1
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f,?_,?_⟩
  · intro j k eq
    by_cases a : i=j <;> by_cases b : i=k
    · exact a.symm.trans b
    · rw [show f j=0 from if_pos a,show f k=1 from if_neg b] at eq; contradiction
    · rw [show f j=1 from if_neg a,show f k=0 from if_pos b] at eq; contradiction
    exact other j k a b
  intro j
  by_cases a : i=j
  · subst j
    rw [show f i=0 from if_pos rfl]
    exact exactTag
  rw [show f j=1 from if_neg a]
  exact sides j a

/-- A side arm is below 01, or contains a blue-green edge,
or contains a green-rooted edge. -/
private theorem edge (u : Obj) :
    Enters (raw u) (tag 1) ∨ Enters (tag 1) (raw u) ∨
      ∃ k, Enters (unary C (leaf k)) (raw u) := by
  cases u with
  | bare => exact .inl (SixThin.leafTag B)
  | blue T plain => exact .inr (.inl (Ladder.liftBlue (DModel.green plain)))
  | @one n us =>
    cases n with
    | zero =>
      have eq : raw (.one us) = leaf C :=
        congrArg (graft C) (funext fun i => i.elim0)
      rw [eq]
      exact .inl (SixThin.leafTag C)
    | succ n =>
      obtain ⟨k,e⟩ := aLeaf (raw (us 0))
      exact .inr (.inr ⟨k,SevenArms.rise (xs:=fun i => raw (us i)) (i:=0) e⟩)

private theorem sevenShape {x : Obj} (s : Setup p q a (unary B w) y)
    (side : p=F ∨ p=L) (hp : PayloadCode.Free p x)
    (hy : PayloadCode.Free (real (unary B y)) x)
    (hh : ¬ Enters (T5.high (unary B w)) (raw x))
    (has : Enters (unary B w) (raw x))
    (outside : ¬ Enters (raw x) (pair (unary B w) (tag 1))) :
    (∃ K, (K : Bi).nodes.length=2 ∧ Enters (pair (unary B w) K) (raw x)) ∨
      (∃ i j, Enters (twoSides (unary B w) i j) (raw x)) := by
  have notSmall : ¬ Enters (raw x) (unary B w) :=
    fun e => outside (into e (T5Wide.pairMark _ _))
  cases x with
  | bare => exact (notSmall s.blue).elim
  | blue T plain =>
    exact (notSmall (smallBlue s side plain hp (fun e => hy ((NativeBranches.exact ..).mp e)))).elim
  | @one n us =>
    rw [raw] at has
    rcases (constructorLaw ..).mp has with ⟨bad,_⟩|⟨i,mark⟩
    · contradiction
    by_cases large : ∃ j k : Fin n, i≠j ∧ i≠k ∧ j≠k
    · obtain ⟨j,k,ij,ik,jk⟩ := large
      exact .inr (wideInto (us:=fun i => raw (us i)) ij ik jk mark)
    have other : ∀ j k, i≠j → i≠k → j=k :=
      fun j k a b => Classical.byContradiction (fun h => large ⟨j,k,a,b,h⟩)
    have exactTag := SevenArms.direct s side (PayloadCode.childFree hp i)
      (PayloadCode.childFree hy i) (fun e => hh
        (SevenArms.rise (xs:=fun j => raw (us j)) (i:=i) e)) mark
    have side : ∃ j, i≠j ∧ ¬ Enters (raw (us j)) (tag 1) := by
      by_contra none
      exact outside (smallSide (us:=fun j => raw (us j)) other exactTag
        (fun j ne => Classical.byContradiction (fun e => none ⟨j,ne,e⟩)))
    obtain ⟨j,ij,notTiny⟩ := side
    rcases edge (us j) with e|e|⟨k,e⟩
    · exact (notTiny e).elim
    · exact .inl ⟨tag 1,rfl,SixThin.pairIn (xs:=fun j => raw (us j)) ij mark e⟩
    exact .inl ⟨unary C (leaf k),rfl,SixThin.pairIn (xs:=fun j => raw (us j)) ij mark e⟩

private theorem markedSeven (s : Setup p q a (unary B w) y)
    (h : Row p (real (unary B y)) (unary B w)) (side : Fifth.link p q)
    (rev : E (real (unary B w)) q)
    (gain : SixReplay.Improves p (real (unary B y)) (unary B w))
    (opt : Best 7 (allowed hit p (real (unary B y)) (double (unary B w))) (X::xs)) :
    (∃ K : Bi, K.nodes.length=2 ∧ ¬ Enters OpeningAD.first K ∧ ¬ Enters OpeningAD.second K ∧
      E X (real (pair (unary B w) K))) ∨
    (∃ i j : Fin 2, E X (real (twoSides (unary B w) i j)) ∧
      E (real (twoSides (unary B w) i j)) X) := by
  have best := prependSix h opt
  have pre := prepend h.follow best
  have marked := Fifth.hasOther (pre:=[real (unary B y),double (unary B w)])
    (X:=X) (tail:=xs) side pre (by simp)
  have no := SixReplay.seventh gain best
  obtain ⟨⟨⟨good,ap⟩,ay⟩,ah⟩ := opt.2.1 X (.head _)
  obtain ⟨f,g⟩ := DModel.original good
  have hp : PayloadCode.Free p (view X) := fun e => ap (ProfileTrees.law.trans e g)
  have hy : PayloadCode.Free (real (unary B y)) (view X) := fun e => ay (ProfileTrees.law.trans e g)
  have back {t : Bi} (e : Enters t (raw (view X))) : E (real t) X :=
    ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) g
  have flip {t : Bi} (sz : t.nodes.length=7) (e : E (real t) X) : E X (real t) :=
    DUnique.reverse e (by
      have cap : X.n ≤ 7 := opt.1.1
      have le := ProfileTrees.mono e
      change (real t).n=7 at sz
      omega)
  have has := (NativeBranches.exact ..).mpr
    (ProfileTrees.law.trans rev (ProfileTrees.law.trans marked f))
  rcases sevenShape s (side.imp And.left And.left) hp hy (fun e => ah (back e)) has
    (fun e => no (ProfileTrees.law.trans f ((NativeBranches.exact ..).mp e))) with
    ⟨K,sz,sub⟩|⟨i,j,sub⟩
  · have len : (pair (unary B w) K).nodes.length=7 := by rw [T5Wide.pairSize s.size,sz]
    have e := back sub
    have sub' : Enters K (pair (unary B w) K) :=
      EJ.rootChild (a:=T5.arms (unary B w) (fun _ : Fin 1 => K)) (0 : Fin 1).succ
    have a : ¬ Enters OpeningAD.first K :=
      fun q => DModel.clean (view X) (into q (into sub' sub))
    have b : ¬ Enters OpeningAD.second K :=
      fun q => (by have hi := EChain.mono q; change 3 ≤ K.nodes.length at hi; omega)
    exact .inl ⟨K,sz,a,b,flip len e⟩
  exact .inr ⟨i,j,flip (twoSize s.size i j) (back sub),back sub⟩

theorem seven (h : Row p Y z) (opt : Best 7 (allowed hit p Y (double z)) (X::xs)) :
    (∃ K : Bi, K.nodes.length=2 ∧ ¬ Enters OpeningAD.first K ∧ ¬ Enters OpeningAD.second K ∧
      E X (real (T5.pair z K))) ∨
    (∃ i j : Fin 2, E X (real (T5.frame z (fun t : Fin 2 => if t=0 then leaf i else leaf j))) ∧
      E (real (T5.frame z (fun t : Fin 2 => if t=0 then leaf i else leaf j))) X) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine markedSeven T5.chain chains (.inl ⟨rfl,rfl⟩) ?_ SixReplay.both.1 opt
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  refine markedSeven T5.stars stars (.inr ⟨rfl,rfl⟩) ?_ SixReplay.both.2 opt
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms seven
end TreeThree.SixClass
