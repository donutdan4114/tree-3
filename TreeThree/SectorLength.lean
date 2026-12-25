import TreeThree.SectorMain

/-! Maximize the sum of the two regional lengths over compatible choices. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}
variable {P : Trio → Prop} {S : Tree 1 → Prop}
variable {R : Tree 1 → Prop}
open MiddleSingle (Large)

def Compatible (n : Nat) (A T : Tree 1) :=
  Big (n+1) A ∧ Free n A ∧ A.n=n+8 ∧
  Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n=n+10

def Scores (n : Nat) : Set Nat := {m | ∃ (A T : Tree 1) (us vs : List Trio),
  Compatible n A T ∧ Play (3*(n+4)+8) us ∧ (∀ u ∈ us, Upper n A T u) ∧
  Play (3*(n+4)+8+us.length) vs ∧ (∀ v ∈ vs, Outside n A T v) ∧
  m=us.length+vs.length}

private theorem putBack {D V : Tree 1} (h : Play (s+1) xs)
    (permit : ∀ u ∈ xs, P u ∧ Ban n D V u)
    (m : P (row (n+1) D V)) (fit : cost (row (n+1) D V) ≤ s) :
    Play s (row (n+1) D V::xs) ∧ ∀ u ∈ row (n+1) D V::xs, P u :=
  ⟨⟨fit,fun u i => (permit u i).2,h⟩,
    List.forall_mem_cons.mpr ⟨m,fun u i => (permit u i).1⟩⟩

/-- Any two regional plays at the linked prices can be used together. -/
theorem restoreScore (hn : 5 ≤ n) (score : s ∈ Scores n) :
    ∃ xs, Play (3*(n+4)+5) xs ∧ (∀ x ∈ xs, OpenSlot n x) ∧ xs.length=3+s := by
  obtain ⟨A,T,us,vs,⟨a,af,an,t,tf,miss,tn⟩,p,h,q,k,rfl⟩ := score
  have b := sectorSix (A:=A) (T:=T) hn
  have play := DecimalExchange.join p q (fun x i y j e =>
    (k y j).2 (b.closed (h x i).2 e (k y j).1))
  have all : ∀ u ∈ us ++ vs, Six n A T u :=
    List.forall_mem_append.mpr ⟨fun x i => (h x i).1,fun y j => (k y j).1⟩
  obtain ⟨r,d⟩ := putBack (s:=3*(n+4)+7) play all (sixthAllowed hn t tf miss)
    (by rw [row,cost3,bSize,spikeSize,tn]; omega)
  obtain ⟨r',d'⟩ := putBack (s:=3*(n+4)+6) r d (fifthAllowed hn a af)
    (by rw [row,cost3,bSize,(markerSizes n).2.1,an]; omega)
  have z : OpenSlot n (row (n+1) (spike n) A) := (openSlot hn).mpr
    ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,spikeBig hn,a,af⟩
  obtain ⟨l,m⟩ := putBack (s:=3*(n+4)+5) r' d' z
    (by rw [row,cost3,bSize,spikeSize,an]; omega)
  exact ⟨_,l,m,by simp only [List.length_cons,List.length_append]; omega⟩

theorem sectorLength (eq : n+1 = leaves-1) :
    ∃ A T u v, Compatible n A T ∧
      Trio.Maximum (Upper n A T) (3*(n+4)+8) u ∧
      Trio.Maximum (Outside n A T) (3*(n+4)+8+u) v ∧
      IsGreatest (Scores n) (u+v) ∧
      FivePair.pairs 2 = 6+(u+v)+peak (n+4+8+(u+v)) (MarkedCut.mid (n+1)) := by
  obtain ⟨p,l,h⟩ := length eq
  obtain ⟨ys,i,j,rfl⟩ := l.1
  obtain ⟨x,y,tail,rfl,_,⟨A,w,a,af,an⟩,o⟩ := delayStart eq (TrioNext.ofMaximum l i j rfl)
  obtain ⟨r,s,rest,T,rfl,_,_,t,tf,e,tn,op⟩ := fifthAndSixth eq a af an (banSuffix o w)
  obtain ⟨pre,more,rfl,first,last⟩ := whole eq a af an t tf e tn op
  have good : Compatible n A T := ⟨a,af,an,t,tf,e,tn⟩
  refine ⟨A,T,pre.length,more.length,good,
    ⟨⟨_,first.1,first.2.1,rfl⟩,first.2.2⟩,⟨⟨_,last.1,last.2.1,rfl⟩,last.2.2⟩,
    ⟨⟨A,T,pre,more,good,first.1,first.2.1,last.1,last.2.1,rfl⟩,?_⟩,?_⟩
  · intro p k
    obtain ⟨_,u,v,f⟩ := restoreScore (by unfold leaves at eq; omega : 5 ≤ n) k
    have := o.2.2 _ u v
    simp only [List.length_cons,List.length_append] at this
    omega
  rw [h]
  simp only [List.length_cons,List.length_append]
  rw [show n+4+4+(pre.length+more.length+1+1+1+1) =
    n+4+8+(pre.length+more.length) by omega]
  omega

#print axioms restoreScore
#print axioms sectorLength
end TreeThree.AfterSpike
end
