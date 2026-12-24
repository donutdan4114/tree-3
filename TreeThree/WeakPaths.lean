import TreeThree.WeakPathsThree
import TreeThree.WeakLayersBase

/-! The two low fork layers together with a line of double forks
and one exceptional tree. The line carries path index j (path size j+1).
Its last two possible terms j=h−1,h have affordable partners j−2. -/
namespace TreeThree.WeakPaths
open TreeResearch GlobalExchange
open NativeBranches (Enters constructorLaw)
open NativeComb (Mono leaf compose ident)
open CompilerMarkers (pair pairKids pairLaw sizePair embSize)
open MarkerRank (stem unary intoStem)
open GreenStem (Run path branch code pathSize codeSize)
open Sorted (Triple ordered below cost Play)


namespace Line
variable {a b c d e f h j : Nat} {X : Mono} {x y : Triple}

def double (j : Nat) := pair (path j) (pair leaf leaf)
def special := pair (pair leaf leaf) (pair leaf leaf)
def single : Triple := (3,0,1)

def valid (x : Triple) :=
  (x.1 ≤ 1 ∧ ordered x) ∨ (x.1 = 2 ∧ x.2.1 = 0) ∨ x = single

def rel (x y : Triple) := below x y ∧ (y.1 ≤ 1 ∨ x.1 = y.1)

def body (x : Triple) :=
  if x.1 ≤ 1 then code x else if x.1 = 2 then double x.2.2 else special

theorem bodyMono (_vx : valid x) (_vy : valid y) (r : rel x y) :
    Enters (body x) (body y) := by
  have l := r.1.1
  have q := r.2
  unfold body
  split
  · rw [if_pos (by omega)]
    exact codeMono r.1
  rw [if_neg (by omega : ¬ y.1 ≤ 1)]
  split
  · rw [if_pos (by omega : y.1 = 2)]
    exact (pairLaw ..).mpr (.inl ⟨pathMono r.1.2.2,ident _⟩)
  rw [if_neg (by omega : y.1 ≠ 2)]
  exact ident _

theorem doubleSize (j : Nat) : (double j).nodes.length = 3+cost (2,0,j) := by
  rw [double,sizePair,sizePair,pathSize,show leaf.nodes.length = 1 by rfl]
  simp only [cost]
  omega

def chart : Chart WithLine where
  body := body
  valid := valid
  rel := rel
  less := fun r => r.1
  mono := fun v w r => bodyMono v w r
  repr := by
    rintro X (⟨a,b,c,lo,bc,s⟩|⟨j,s⟩|s)
    · exact ⟨(a,b,c),.inl ⟨lo,bc⟩,branchSize s,by rw [body,if_pos lo]; exact s⟩
    · exact ⟨(2,0,j),.inr (.inl ⟨rfl,rfl⟩),(doubleSize j).symm.le.trans (embSize s.1),s⟩
    exact ⟨single,.inr (.inr rfl),embSize s.1,s⟩

def decode (h : Nat) (x : Triple) : Mono :=
  if x.1 ≤ 1 then code (mirror h x) else double (x.2.2+2)

theorem covers (h : Nat) (lo : 4 ≤ h) : chart.Covers h := by
  refine ⟨fun i x => if i then decode h x else body x,?_⟩
  rintro X (⟨a,b,c,low,bc,s⟩|⟨j,s⟩|s) no
  · by_cases lit : a+b+c ≤ h
    · have t : Same (body (a,b,c)) X := by rw [body,if_pos low]; exact s
      exact ⟨false,(a,b,c),.inl ⟨low,bc⟩,lit,t.1,t⟩
    obtain ⟨v,l,m,r⟩ := mirrored bc (heightLimit s no) (by omega)
    have hit : Same (code (a,b,c)) X := s
    refine ⟨true,mirror h (a,b,c),.inl ⟨low,v⟩,l.le,?_,?_⟩
    · change Enters (body (mirror h (a,b,c))) X
      rw [body,if_pos (show (mirror h (a,b,c)).1 ≤ 1 from low)]
      exact compose (codeMono m) hit.1
    change Same (decode h (mirror h (a,b,c))) X
    rw [decode,if_pos (show (mirror h (a,b,c)).1 ≤ 1 from low),r]
    exact s
  · by_cases lit : 2+j ≤ h
    · exact ⟨false,(2,0,j),.inr (.inl ⟨rfl,rfl⟩),lit,s.1,s⟩
    have lim : j ≤ h := by
      by_contra bad
      have g : Enters (path (j+1)) (double j) :=
        (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => 0,
          fun i k _ => Subsingleton.elim i k,fun _ => ident (path j)⟩)
      exact no (compose (pathMono (by omega : h+2 ≤ j+1)) (compose g s.1))
    refine ⟨true,(2,0,j-2),.inr (.inl ⟨rfl,rfl⟩),?_,?_,?_⟩
    · change 2+(j-2) ≤ h
      omega
    · exact compose ((pairLaw ..).mpr (.inl ⟨pathMono (Nat.sub_le j 2),ident _⟩)) s.1
    change Same (double (j-2+2)) X
    rw [show j-2+2=j by omega]
    exact s
  exact ⟨false,single,.inr (.inr rfl),lo,s.1,s⟩

private theorem eraseSingle {xs : List Triple} (ok : chart.Play d xs) :
    ∃ ys, chart.Play (d+1) ys ∧ xs.length ≤ ys.length+1 ∧
      single ∉ ys ∧ ys ⊆ xs := by
  induction xs generalizing d with
  | nil => exact ⟨[],⟨trivial,by simp⟩,by simp,by simp,by simp⟩
  | cons x xs ih =>
    have rest : chart.Play (d+1) xs := ⟨ok.1.2.2,fun _ m => ok.2 _ (.tail _ m)⟩
    by_cases eq : x=single
    · subst x
      exact ⟨xs,rest,Nat.le_refl _,fun m => ok.1.2.1 _ m
        ⟨⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩,.inr rfl⟩,fun _ m => .tail _ m⟩
    obtain ⟨ys,g,n,abs,sub⟩ := ih rest
    refine ⟨x::ys,⟨⟨Nat.le.step ok.1.1,fun _ m => ok.1.2.1 _ (sub m),g.1⟩,?_⟩,
      Nat.succ_le_succ n,by simp [Ne.symm eq,abs],List.cons_subset_cons _ sub⟩
    intro y m
    exact ok.2 y (List.cons_subset_cons x sub m)

private def proj (x : Triple) : WeakLayers.Move :=
  if x.1 ≤ 1 then .point x else .line 0 x.2.2

private theorem projected (vx : valid x) (nx : x ≠ single) :
    WeakLayers.allowed 1 (proj x) ∧ WeakLayers.cost (proj x) = cost x := by
  rcases vx with ⟨lo,o⟩|⟨a,b⟩|eq
  · rw [proj,if_pos lo]
    exact ⟨⟨o,lo⟩,rfl⟩
  · simp [proj,a,b,cost,WeakLayers.cost,WeakLayers.allowed]
  exact (nx eq).elim

private theorem reflect (vx : valid x) (nx : x ≠ single)
    (vy : valid y) (ny : y ≠ single) (cmp : WeakLayers.below (proj x) (proj y)) : rel x y := by
  rcases vx with ⟨lo,_⟩|⟨a,b⟩|eq <;> rcases vy with ⟨low,_⟩|⟨c,e⟩|eq'
  all_goals try exact (nx eq).elim
  all_goals try exact (ny eq').elim
  · rw [proj,if_pos lo,proj,if_pos low] at cmp
    exact ⟨cmp,.inl low⟩
  · simp [proj,lo,c,WeakLayers.below] at cmp
  · simp [proj,low,a,WeakLayers.below] at cmp
  simp [proj,a,c,WeakLayers.below] at cmp
  simp [rel,below,a,b,c,e,cmp]

private theorem transfer {xs : List Triple} (ok : chart.Play d xs) (no : single ∉ xs) :
    WeakLayers.Play d 1 (xs.map proj) := by
  induction xs generalizing d with
  | nil => exact ⟨trivial,by simp⟩
  | cons x xs ih =>
    have nx : x ≠ single := by rintro rfl; exact no (.head _)
    have vx := ok.2 _ (.head _)
    have n : single ∉ xs := fun m => no (.tail _ m)
    have g := ih (d:=d+1) ⟨ok.1.2.2,fun _ m => ok.2 _ (.tail _ m)⟩ n
    obtain ⟨v,eq⟩ := projected vx nx
    refine ⟨⟨eq.le.trans ok.1.1,?_,g.1⟩,?_⟩
    · intro y m e
      obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
      exact ok.1.2.1 z k (reflect vx nx (ok.2 _ (.tail _ k)) (by rintro rfl; exact n k) e)
    intro y m
    rcases List.mem_cons.mp m with rfl|h
    · exact v
    exact g.2 _ h

theorem bound (upper : ∀ xs, WeakLayers.Play 5 1 xs → 5+xs.length+1 ≤ 422212465065980)
    (xs : List Triple) (ok : chart.Play 4 xs) : 4+xs.length+1 ≤ 422212465065980 := by
  obtain ⟨ys,g,n,abs,_⟩ := eraseSingle ok
  have := upper _ (transfer g abs)
  rw [List.length_map] at this
  omega
end Line

theorem withLine
    (bound : ∀ xs, WeakLayers.Play 5 1 xs → 5+xs.length+1 ≤ 422212465065980)
    {xs : List Mono} (ok : Run 7 xs) (all : ∀ X ∈ xs, Path X ∨ WithLine X) :
    7+xs.length ≤ 844424930131964 :=
  paired (d:=4) Line.chart (Line.bound bound) Line.covers ok all

#print axioms withLine
end TreeThree.WeakPaths
