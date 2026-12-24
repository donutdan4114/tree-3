import TreeThree.WeakPathsOne

/-! The third layer has a leaf across from the child fork. Its size
is one more than layer 1 at the same height. The costly diagonal points
therefore move to the unused diagonal in layer 1. -/
namespace TreeThree.WeakPaths
open TreeResearch GlobalExchange
open NativeBranches (Enters constructorLaw)
open NativeComb (Mono leaf compose ident)
open CompilerMarkers (pair pairKids pairLaw sizePair embSize)
open MarkerRank (stem unary intoStem)
open GreenStem (Run path branch code pathSize codeSize)
open Sorted (Triple ordered below cost Play)


variable {a b c d e f h : Nat} {X : Mono}

def upper (b c : Nat) := pair leaf (branch 0 b c)

def threeBody (x : Triple) :=
  if x.1 = 2 then upper x.2.1 x.2.2 else code x

theorem threeMono {x y : Triple} (vx : ordered x ∧ x.1 ≤ 2)
    (vy : ordered y ∧ y.1 ≤ 2) (r : below x y) :
    Enters (threeBody x) (threeBody y) := by
  unfold threeBody
  have ad := r.1
  split
  · rw [if_pos (by omega)]
    exact (pairLaw ..).mpr (.inl
      ⟨ident _,branchMono (Nat.le_refl 0) r.2.1 r.2.2⟩)
  split
  · exact compose (branchMono (by omega : x.1 ≤ 1) r.2.1 r.2.2)
      (unaryRight leaf (branch 0 _ _))
  exact codeMono r

theorem lowBody (a b c : Nat) (low : a ≤ 1) : threeBody (a,b,c) = branch a b c :=
  if_neg (by change a ≠ 2; omega)

theorem upperCost (b c : Nat) : (upper b c).nodes.length = 3+cost (2,b,c) := by
  change (pair leaf (code (0,b,c))).nodes.length = _
  rw [sizePair,codeSize,show leaf.nodes.length = 1 by rfl]
  simp only [cost]
  omega

def threeChart : Chart Three where
  body := threeBody
  valid x := ordered x ∧ x.1 ≤ 2
  rel := below
  less := id
  mono := fun u v r => threeMono u v r
  repr := by
    rintro X (⟨a,b,c,lo,bc,s⟩|⟨b,c,bc,s⟩)
    · exact ⟨(a,b,c),⟨bc,lo.trans (by decide)⟩,branchSize s,by rw [lowBody a b c lo]; exact s⟩
    exact ⟨(2,b,c),⟨bc,Nat.le_refl 2⟩,(upperCost b c).symm.le.trans (embSize s.1),s⟩

def unpairThree (h : Nat) (x : Triple) : Mono :=
  if x.1 = 1 ∧ cost x = h then upper x.2.1 x.2.2
  else if x.1 = 2 then upper (h-1-x.2.2) (h-1-x.2.1)
  else code (mirror h x)

theorem threeCover (h : Nat) : threeChart.Covers h := by
  refine ⟨fun i x => if i then unpairThree h x else threeBody x,?_⟩
  rintro X (⟨a,b,c,lo,bc,s⟩|⟨b,c,bc,s⟩) no
  · have low : a ≤ 2 := by omega
    by_cases lit : a+b+c ≤ h
    · have t : Same (threeBody (a,b,c)) X := by rw [lowBody a b c lo]; exact s
      exact ⟨false,(a,b,c),⟨bc,low⟩,lit,t.1,t⟩
    obtain ⟨v,l,m,r⟩ := mirrored bc (heightLimit s no) (by omega)
    refine ⟨true,mirror h (a,b,c),⟨v,low⟩,l.le,?_,?_⟩
    · change Enters (threeBody (a,h-a-c,h-a-b)) X
      rw [lowBody _ _ _ lo]
      exact compose (codeMono m) s.1
    change Same (unpairThree h (mirror h (a,b,c))) X
    rw [unpairThree,if_neg (fun e => Nat.ne_of_lt l e.2),if_neg (by change a ≠ 2; omega),r]
    exact s
  have u : Enters (branch 1 b c) (upper b c) := unaryRight _ _
  have lim : 1+c ≤ h := by
    by_contra bad
    exact no (compose (pathMono (by omega : h+2 ≤ 1+c+1))
      (compose (branchHeight 1 b c) (compose u s.1)))
  by_cases lit : 2+b+c ≤ h
  · exact ⟨false,(2,b,c),⟨bc,Nat.le_refl 2⟩,lit,s.1,s⟩
  by_cases eq : 1+b+c = h
  · refine ⟨true,(1,b,c),⟨bc,by exact (by decide : 1 ≤ 2)⟩,eq.le,compose u s.1,?_⟩
    change Same (unpairThree h (1,b,c)) X
    rw [unpairThree,if_pos ⟨rfl,eq⟩]
    exact s
  refine ⟨true,(2,h-1-c,h-1-b),⟨?_,Nat.le_refl 2⟩,?_,?_,?_⟩
  · change h-1-c ≤ h-1-b
    omega
  · change 2+(h-1-c)+(h-1-b) ≤ h
    omega
  · exact compose ((pairLaw ..).mpr (.inl ⟨ident _,
      branchMono (Nat.le_refl 0) (by omega : h-1-c ≤ b) (by omega : h-1-b ≤ c)⟩)) s.1
  change Same (unpairThree h (2,h-1-c,h-1-b)) X
  simp only [unpairThree,show (2:Nat) ≠ 1 by decide,false_and,if_false,if_true]
  rw [show h-1-(h-1-b) = b by omega,show h-1-(h-1-c) = c by omega]
  exact s

theorem three (bound : ∀ xs, Play 4 xs → (∀ x ∈ xs, x.1 ≤ 2) →
      4+xs.length+1 ≤ 422212465065980)
    {xs : List Mono} (ok : Run 7 xs) (all : ∀ X ∈ xs, Path X ∨ Three X) :
    7+xs.length ≤ 844424930131964 := by
  apply paired (d:=4) (Q:=422212465065980) threeChart _ (fun h _ => threeCover h) ok all
  intro us r
  exact bound us ⟨r.1,fun x m => (r.2 x m).1⟩ (fun x m => (r.2 x m).2)

#print axioms three
end TreeThree.WeakPaths
