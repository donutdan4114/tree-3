import TreeThree.GoucherRuns
import TreeThree.GoucherSize
import TreeThree.GoucherReflect

/-! Below an extra green root, spend four blocks on branches
then repeatedly restart monochrome histories. -/
namespace TreeThree.GoucherStart
open TreeResearch GoucherShape GoucherRuns GoucherSize GoucherReflect
open NativeBranches (real)
open NativeComb (Mono)
open MarkerGrowth (iterate)

def deep : Slot := ⟨crown,2,crownSize,crownMark,crownOrder⟩
def shallow : Slot := ⟨body,1,bodySize,bodyMark,bodyOrder⟩

abbrev Move := Tree 2
def Level (z : Slot) (k : Nat) (T : Move) :=
  ∃ a b, a ≤ k ∧ 0 < a+b ∧ Has z a b T

theorem stage (z : Slot) (a m t : Nat) (pos : 0 < m)
    (fit : z.extra+2*a+m+8 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ f m ≤ xs.length ∧ ∀ T∈xs, ∃ b, 0 < b ∧ Has z a b T := by
  obtain ⟨xs,ok,len,form⟩ := inner z a m t 7 pos (by omega)
  refine ⟨xs,ok,len,?_⟩
  intro T hT
  obtain ⟨b,bp,_,hb⟩ := form T hT
  exact ⟨_,bp,hb⟩

/-- A stage beginning at t with a+1 long markers can be followed by
any history with fewer long markers. -/
private theorem prepend {z : Slot} {a t : Nat} {xs ys : List Move}
    (ok : TreeLegal t xs) (form : ∀ T∈xs, ∃ b, 0 < b ∧ Has z (a+1) b T)
    (later : TreeLegal (t+xs.length) ys) (shape : ∀ U∈ys, Level z a U) :
    TreeLegal t (xs++ys) ∧ ∀ T∈xs++ys, Level z (a+1) T := by
  constructor
  · apply DecimalExchange.join ok later
    intro T ht U hu e
    obtain ⟨b,_,hb⟩ := form _ ht
    obtain ⟨c,d,le,_,hd⟩ := shape _ hu
    have := booked (by omega) hb hd e
    omega
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨b,bp,hb⟩ := form _ h
      exact ⟨a+1,b,Nat.le_refl _,by omega,hb⟩
    · obtain ⟨c,d,hc,lp,y⟩ := shape _ h
      exact ⟨c,d,by omega,lp,y⟩

noncomputable def reserve := f (f 8)

private theorem last (g : Nat → Nat) (k x : Nat) :
    iterate g (k+1) x = g (iterate g k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    exact ih (g x)

private theorem twice (x : Nat) (h : 11 ≤ x) : 2*x ≤ weak x := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top (x+1)+1) (x+1)
  have cap := (GlobalExchange.peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  have b := MarkerGrowth.big 0 0 (x+1) (by omega)
  rw [MarkerGrowth.L,Cascade.close] at b
  unfold weak
  omega

theorem large : 2*reserve ≤ f (f 8+1) := by
  have a := fGrow 8
  have b := iterGrow weak weakGrow (f 8) 7
  change 7+f 8 ≤ reserve at b
  have eq : f (f 8+1)=weak reserve := last weak _ _
  rw [eq]
  exact twice reserve (by omega)

/-- With one long marker play eight short-marker blocks. With no
long markers play f(8)+1 blocks to pay twice the next input. -/
theorem double (t : Nat) (h : 20 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ 2*reserve ≤ xs.length ∧ ∀ T∈xs, Level deep 1 T := by
  obtain ⟨ys,yok,ylen,yf⟩ := stage deep 1 8 t (by decide) h
  obtain ⟨zs,zok,zlen,zf⟩ := stage deep 0 (f 8+1) (t+ys.length) (Nat.succ_pos _) (by
    change 2+2*0+(f 8+1)+8 ≤ _; omega)
  have pair := prepend (a:=0) yok yf zok (by
    intro T ht
    obtain ⟨b,hb,e⟩ := zf T ht
    exact ⟨0,b,Nat.le_refl _,by omega,e⟩)
  have := large
  exact ⟨_,pair.1,by rw [List.length_append]; omega,pair.2⟩

def Early (T : Move) := ∃ a b, 2 ≤ a ∧ Has deep a b T

theorem early : ∃ xs, TreeLegal 9 xs ∧ 12 ≤ xs.length ∧ ∀ T∈xs, Early T := by
  obtain ⟨u,hu,lu,fu⟩ := block deep 3 0 9 0 (by decide) (by decide)
  have rise := weakGrow 0
  obtain ⟨v,hv,lv,fv⟩ := block deep 2 3 (9+u.length) 0 (by decide) (by
    change 2+2*2+3+0+1 ≤ _; omega)
  obtain ⟨w,hw,lw,fw⟩ := block deep 2 2 (9+u.length+v.length) 2 (by decide) (by
    change 2+2*2+2+2+1 ≤ _; omega)
  have rise2 := weakGrow 2
  obtain ⟨z,hz,lz,fz⟩ := block deep 2 1 (9+u.length+v.length+w.length) 6 (by decide) (by
    change 2+2*2+1+6+1 ≤ _; omega)
  have wz := DecimalExchange.join hw hz (by
    intro T ht U hU e
    have := booked (by decide) (fw T ht) (fz U hU) e
    omega)
  have vwz := DecimalExchange.join hv wz (by
    intro T ht U hU e
    rcases List.mem_append.mp hU with hx|hx
    · have := booked (by decide) (fv T ht) (fw U hx) e
      omega
    · have := booked (by decide) (fv T ht) (fz U hx) e
      omega)
  have low : ∀ U∈v++(w++z), ∃ b, Has deep 2 b U := by
    intro U hU
    rcases List.mem_append.mp hU with a|a
    · exact ⟨_,fv U a⟩
    rcases List.mem_append.mp a with b|b
    · exact ⟨_,fw U b⟩
    · exact ⟨_,fz U b⟩
  have full := DecimalExchange.join hu vwz (by
    intro T ht U hU e
    obtain ⟨b,hb⟩ := low U hU
    have := booked (by decide) (fu T ht) hb e
    omega)
  have rise6 := weakGrow 6
  refine ⟨_,full,by simp only [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with a|a
  · exact ⟨3,0,by decide,fu T a⟩
  obtain ⟨b,hb⟩ := low T a
  exact ⟨2,b,by decide,hb⟩

theorem build : ∃ xs, TreeLegal 9 xs ∧ 2*reserve + 12 ≤ xs.length ∧
    ∀ T∈xs, ∃ a b, 0 < a+b ∧ Has deep a b T := by
  obtain ⟨us,ok,len,form⟩ := early
  obtain ⟨ys,play,yl,fm⟩ := double (9+us.length) (by omega)
  have joined := DecimalExchange.join ok play (by
    intro T ht U hu e
    obtain ⟨a,b,size,x⟩ := form T ht
    obtain ⟨c,d,le,_,h⟩ := fm _ hu
    have := booked (by omega) x h e
    omega)
  refine ⟨_,joined,by rw [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨a,b,size,x⟩ := form T h
    exact ⟨a,b,by omega,x⟩
  · obtain ⟨a,b,_,bp,x⟩ := fm T h
    exact ⟨a,b,bp,x⟩

#print axioms build
end TreeThree.GoucherStart
