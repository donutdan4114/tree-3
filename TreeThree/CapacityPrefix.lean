import TreeThree.CapacityJump
import TreeThree.SpineGap

/-! Funding the rectangle jump from the D opening. Two short paths and
five existing Goucher blocks all contain 101. They can precede the entire
region, for any choice of rectangle parameters. -/
namespace TreeThree.Capacity
open TreeResearch GlobalExchange ProfileTrees
open Small (Bi hit path)
open Opening (after score)
open OpeningOffset (D)
open GoucherShape GoucherRuns GoucherStart
open NativeBranches (Enters graft real constructorLaw)
open FundingShapes (leaf unary fork B stem)
open NativeComb (Mono)

private abbrev green := FundingShapes.C

def Mixed (T : Bi) := after hit D T ∧ E (path 1 0 1) T

private def p011 := unary B (stem green 1 (leaf green))
private def p101 := unary green long
private def p1011 := unary green p011
private def p1101 := unary green p101

private theorem start :
    TreeLegal 4 [real p1011,real p1101] ∧ ∀ T ∈ [real p1011,real p1101], Mixed T := by
  rw [←Patterns.realize_eq,←Patterns.realize_eq]
  have h := OpeningOffset.checked (q:=D) (front:=[Patterns.realize p1011,Patterns.realize p1101])
    (t:=4) (by decide +kernel)
  refine ⟨h.1,fun T ht => ⟨h.2 T ht,?_⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> exact Alphabet.fits_iff.mp (by decide +kernel)

variable {a b t : Nat} {X : Mono} {T : Bi}

private theorem bodyMixed (pos : 0 < a) : Mixed (real (body a b X)) := by
  have left : E (real (unary B (leaf B))) D.1 := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have right : E (real (fork B (leaf green) (leaf green))) D.2 := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have mark : E (path 1 0 1) (real p101) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have cmp : Enters p101 (body a b X) := by
    apply (constructorLaw green green (fun _ : Fin 1 => long) (kids a b X)).mpr
    refine Or.inl ⟨rfl,fun _ => ⟨0,by omega⟩,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro _
    rw [kids,if_pos pos]
    exact view_iff.mp (NativeGraft.identity _)
  obtain ⟨i,hi⟩ := GoucherSize.bodyMark (X:=X) (b:=b) (a:=a) (by omega)
  refine ⟨⟨fun all => ?_,fun bad => ?_,fun bad => ?_⟩,law.trans mark
    ((NativeBranches.exact ..).mp cmp)⟩
  · have eq : B = 1 := hi.symm.trans (all i)
    contradiction
  · exact GoucherPre.avoidBody (T:=unary B (leaf B)) (.head _)
      ((NativeBranches.exact ..).mpr (law.trans left bad))
  · exact GoucherPre.avoidBody (T:=fork B (leaf green) (leaf green)) (.tail _ (.head _))
      ((NativeBranches.exact ..).mpr (law.trans right bad))

private theorem miss101 (i : Fin (a+b+1)) : ¬Enters p101 (kids a b X i) := by
  unfold kids
  split
  · intro cmp
    have lim := ProfileTrees.mono ((NativeBranches.exact ..).mp cmp)
    exact (by decide : ¬(3 ≤ 2)) lim
  split
  · exact GoucherReflect.noLeaf (by decide : 0 < 1)
  · rintro ⟨f⟩
    have eq : green = B := f.label (u:=[0]) (by decide : [0] ∈ p101.nodes)
    contradiction

private theorem avoidFirst : ¬Enters p1011 (body a b X) := by
  intro cmp
  have sub := GoucherReflect.branch (k:=fun _ : Fin 1 => p011) (t:=green) 0 cmp
  exact GoucherPre.avoidBody (T:=p011)
    (by simp only [pre,List.mem_cons,p011,green]; tauto) sub

private theorem avoidSecond : ¬Enters p1101 (body a b X) := by
  intro cmp
  rcases (constructorLaw green green (fun _ : Fin 1 => p101) (kids a b X)).mp cmp with
    ⟨_,f,_,sub⟩|⟨j,dive⟩
  · exact miss101 _ (sub 0)
  · exact miss101 j (GoucherReflect.branch (k:=fun _ : Fin 1 => p101) (t:=green) 0 dive)

private def BodyMove (T : Bi) := ∃ a b, 0 < a ∧ Has shallow a b T

private theorem joined {xs : List Bi} (play : TreeLegal 6 xs) (form : ∀ T∈xs, BodyMove T) :
    TreeLegal 4 ([real p1011,real p1101] ++ xs) ∧
      ∀ T∈[real p1011,real p1101] ++ xs, Mixed T := by
  constructor
  · apply DecimalExchange.join start.1 play
    intro T ht U hu cmp
    obtain ⟨a,b,_,X,rfl⟩ := form U hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact avoidFirst ((NativeBranches.exact ..).mpr cmp)
    · exact avoidSecond ((NativeBranches.exact ..).mpr cmp)
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact start.2 T h
    obtain ⟨a,b,pos,X,rfl⟩ := form T h
    exact bodyMixed pos

private def Run (t b n : Nat) :=
  ∃ xs, TreeLegal t xs ∧ n ≤ xs.length ∧ ∀ T∈xs, ∃ j ≤ b, Has shallow 1 j T

private theorem runZero (x : Nat) : Run (4+x) 0 (weak x) := by
  obtain ⟨xs,ok,len,form⟩ := block shallow 1 0 (4+x) x (by decide)
    (by change 1+2*1+0+x+1 ≤ _; omega)
  exact ⟨xs,ok,len.ge,fun T ht => ⟨0,Nat.le_refl _,form T ht⟩⟩

private theorem runStep {x u n m : Nat} (fit : 5+b+x ≤ t)
    (clock : u ≤ t+weak x) (len : m ≤ weak x+n) (post : Run u b n) :
    Run t (b+1) m := by
  obtain ⟨xs,ok,l,form⟩ := block shallow 1 (b+1) t x (by omega)
    (by change 1+2*1+(b+1)+x+1 ≤ _; omega)
  obtain ⟨ys,after,yl,yf⟩ := post
  have both := DecimalExchange.join ok (relax after (by omega)) (by
    intro T ht U hu cmp
    obtain ⟨j,jb,h⟩ := yf U hu
    have := booked (by omega) (form T ht) h cmp
    omega)
  refine ⟨_,both,by rw [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · exact ⟨_,Nat.le_refl _,form _ h⟩
  obtain ⟨j,jb,hj⟩ := yf T h
  exact ⟨j,by omega,hj⟩

/-- The endpoint funded by the two paths and mixed branch blocks.
This uses the repository convention weak x = peak (x+1) for one colour. -/
noncomputable def runway := 13 + weak 8 + weak (9+weak 8)

private theorem runThree : Run 7 3 (6+weak 8+weak (9+weak 8)) := by
  have h0 := weakGrow 0
  have h2 := Spine.five
  apply runStep (x:=0) (u:=8) (n:=5+weak 8+weak (9+weak 8)) (by decide) (by omega) (by omega)
  apply runStep (x:=2) (u:=13) (n:=weak 8+weak (9+weak 8)) (by decide) (by omega) (by omega)
  exact runStep (x:=8) (by decide) (by omega) (by omega) (runZero (9+weak 8))

theorem funding : ∃ xs, TreeLegal 4 xs ∧ runway ≤ 4+xs.length ∧ ∀ T∈xs, Mixed T := by
  obtain ⟨xs,ok,l,form⟩ := block shallow 2 0 6 0 (by decide) (by decide)
  have h0 := weakGrow 0
  obtain ⟨ys,play,len,shapes⟩ := runThree
  have both := DecimalExchange.join ok (relax play (by omega)) (by
    intro T ht U hu cmp
    obtain ⟨j,_,hj⟩ := shapes U hu
    have := booked (by decide) (form T ht) hj cmp
    omega)
  have full := joined both (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact ⟨2,0,by decide,form _ h⟩
    obtain ⟨j,_,hj⟩ := shapes T h
    exact ⟨1,j,by decide,hj⟩)
  refine ⟨_,full.1,?_,full.2⟩
  simp only [List.length_append,List.length_cons,List.length_nil,runway]
  omega

theorem mixedPrefix (lo : 4 ≤ t) (hi : t ≤ runway) :
    ∃ xs, TreeLegal 4 xs ∧ 4+xs.length=t ∧ ∀ T∈xs, Mixed T := by
  obtain ⟨xs,play,len,form⟩ := funding
  refine ⟨xs.take (t-4),?_,?_,fun T ht => form T (List.mem_of_mem_take ht)⟩
  · exact (splitLegal (ys:=xs.drop (t-4)) (by rw [List.take_append_drop]; exact play)).1
  · rw [List.length_take]
    omega

theorem funded (lo : 4 ≤ t) (hi : t ≤ runway) (d h e k : Nat) :
    (t-4) + peak t (Region d h e k) ≤ score hit D := by
  obtain ⟨xs,pre,lx,fx⟩ := mixedPrefix lo hi
  obtain ⟨ys,post,p,ly⟩ := (peakSpec t (Region d h e k)).1
  have tail : TreeLegal (4+xs.length) ys := by rw [lx]; exact post
  have legal := DecimalExchange.join pre tail
    (fun x hx y hy cmp => (p _ hy).miss (law.trans (fx x hx).2 cmp))
  have bound := (peakSpec 4 (after hit D)).2 _ legal (fun x hx =>
    (List.mem_append.mp hx).elim (fun h => (fx x h).1) (fun h => (p x h).eligible))
  rwa [List.length_append,ly,show xs.length=t-4 by omega] at bound

theorem available {d h e k : Nat} (lo : 4 ≤ t) (hi : t ≤ runway)
    (deg : e ≤ d) (height : h ≤ k) (first : M d h ≤ t)
    (second : M e k ≤ t + (C d h - C e h)) :
    (t-4) + (amount d h e k + peak (t + amount d h e k) Leaves) ≤ score hit D := by
  rw [←rectangleJump deg height first second]
  exact funded lo hi _ _ _ _

theorem enough : 365 ≤ runway := by
  have a : 256 ≤ weak 8 := Spine.weakExp 8 (by decide)
  have b := weakGrow (9+weak 8)
  unfold runway
  omega

/-- The 196-digit jump fits inside a legal continuation from D.
The prefix need not remove every other type of tree. -/
theorem concrete :
    361 + (shift + peak (365+shift) Leaves) ≤ score hit D := by
  rw [←certified]
  exact funded (by decide) enough 3 5 2 10

#print axioms funding
#print axioms available
#print axioms concrete

end TreeThree.Capacity
