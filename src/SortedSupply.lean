import ControlledTriple
/-! A concrete descending schedule for representatives of three ordered counters.
Consecutive blocks double the available absolute time using only one layer. -/
namespace SortedSupply
set_option exponentiation.threshold 1200
open TreeResearch ControlledTriple
def c : Nat := 65536
def block : Nat := 8*c
def scale : Nat := 256*c*c
def sorted (x : Triple) := 1≤x.1 ∧ x.1≤x.2.1 ∧ x.2.1≤x.2.2
def cost (x : Triple) := c*(1+degree x)
abbrev Play := Legal below cost

private theorem row (x y top n t : Nat) (pos : 1≤x) (xy : x≤y) (yt : y≤top)
    (fits : ∀ j<n, cost (x,y,top+j)≤t) : ∃ xs : List Triple,
    Play t xs ∧ xs.length=n ∧ ∀ a∈xs, sorted a ∧ a.1=x ∧ a.2.1=y ∧ a.2.2<top+n := by
  induction n with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨xs,h,len,all⟩ := ih (fun j hj => fits j (by omega))
    refine ⟨(x,y,top+n)::xs,⟨fits n (by omega),?_,relax h (by omega)⟩,by simp [len],?_⟩
    · intro p hp cmp
      have lt := (all p hp).2.2.2
      have le : top+n≤p.2.2 := cmp.2.2
      omega
    · intro p hp; rcases List.mem_cons.mp hp with rfl|m
      · exact ⟨⟨pos,xy,by dsimp; omega⟩,rfl,rfl,by dsimp; omega⟩
      · obtain ⟨s,ex,ey,lt⟩ := all p m
        exact ⟨s,ex,ey,by omega⟩

private theorem rows (x low top n width t : Nat) (pos : 1≤x) (xl : x≤low)
    (end_ : low+n≤top) (fits : ∀ y, low≤y → y<low+n → ∀ j<width, cost (x,y,top+j)≤t) :
    ∃ xs : List Triple, Play t xs ∧ xs.length=n*width ∧
      ∀ p∈xs, sorted p ∧ p.1=x ∧ low≤p.2.1 ∧ p.2.1<low+n := by
  induction n with
  | zero => exact ⟨[],trivial,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨head,lh,sz,ah⟩ := row x (low+n) top width t pos (by omega) (by omega)
      (fits _ (by omega) (by omega))
    obtain ⟨tail,lt,len,at_⟩ := ih (by omega) (fun y l u => fits y l (by omega))
    refine ⟨head++tail,DecimalExchange.join lh (relax lt (by omega)) ?_,?_,?_⟩
    · intro p hp q hq cmp
      have a := (ah p hp).2.2.1; have b := (at_ q hq).2.2.2; have le := cmp.2.1; omega
    · rw [List.length_append,sz,len,Nat.succ_mul]; omega
    · intro p hp; rcases List.mem_append.mp hp with a|b
      · obtain ⟨s,ex,ey,_⟩ := ah p a; exact ⟨s,ex,by omega,by omega⟩
      · obtain ⟨s,ex,l,u⟩ := at_ p b; exact ⟨s,ex,l,by omega⟩

private theorem fitsRow {w t x n y j : Nat} (big : 2^999≤w) (wt : w≤t)
    (small : x≤32) (count : n≤w/scale) (limit : y≤x+block*n)
    (width : j<t/block+1) : cost (x,y,x+block*n+j)≤t := by
  have enough : 100000000≤w := Nat.le_trans (by decide +kernel : 100000000≤2^999) big
  dsimp [cost,c,degree,block,scale] at *
  omega

private theorem blocks (x w t n : Nat) (big : 2^999≤w) (start : w≤t) (pos : 1≤x)
    (small : x≤32) (count : n≤w/scale) :
    ∃ xs : List Triple, Play t xs ∧ t*2^n≤t+xs.length ∧
      ∀ p∈xs, sorted p ∧ p.1=x ∧ p.2.1<x+block*n := by
  induction n generalizing t with
  | zero => exact ⟨[],trivial,by simp,by simp⟩
  | succ n ih =>
    let low := x+block*n
    let top := x+block*(n+1)
    let width := t/block+1
    obtain ⟨head,legal,len,where_⟩ := rows x low top block width t pos (by dsimp [low]; omega)
      (by dsimp [low,top]; rw [Nat.mul_succ]; omega) (by
        intro y ly uy j tiny
        apply fitsRow big start small count _ tiny
        dsimp [low] at uy; rw [Nat.mul_succ]; omega)
    have double : 2*t≤t+head.length := by rw [len]; dsimp [width,block,c]; omega
    obtain ⟨tail,after,clock,zone⟩ := ih (t+head.length) (by omega) (by omega)
    refine ⟨head++tail,DecimalExchange.join legal after ?_,?_,?_⟩
    · intro p hp q hq cmp
      have hl := (where_ p hp).2.2.1; have hu := (zone q hq).2.2; have le := cmp.2.1
      dsimp [low] at hl; omega
    · have twice := Nat.mul_le_mul_right (2^n) double
      rw [List.length_append,Nat.pow_succ]
      rw [Nat.mul_comm 2 t,Nat.mul_assoc t 2,Nat.mul_comm 2 (2^n)] at twice
      omega
    · intro p hp
      rcases List.mem_append.mp hp with l|r
      · obtain ⟨s,eq,_,hi⟩ := where_ p l
        exact ⟨s,eq,by dsimp [low] at hi; rw [Nat.mul_succ]; omega⟩
      · obtain ⟨s,eq,hi⟩ := zone p r; exact ⟨s,eq,by rw [Nat.mul_succ]; omega⟩

theorem layer (x w : Nat) (pos : 1≤x) (small : x≤32) (big : 2^999≤w) :
    ∃ xs : List Triple, Play w xs ∧ 2^(w/scale)≤w+xs.length ∧
      ∀ p∈xs, sorted p ∧ p.1=x := by
  obtain ⟨xs,h,b,at_⟩ := blocks x w w (w/scale) big (Nat.le_refl _) pos small (Nat.le_refl _)
  have more := Nat.mul_le_mul_right (2^(w/scale)) (by omega : 1≤w)
  simp only [Nat.one_mul] at more
  exact ⟨xs,h,by omega,fun p hp => ⟨(at_ _ hp).1,(at_ _ hp).2.1⟩⟩

private theorem expDominates (m : Nat) (big : 256≤m) : scale*scale*(m+1)≤2^m := by
  obtain ⟨d,rfl⟩ : ∃ d, m=256+d := ⟨m-256,by omega⟩
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    rw [show 256+(d+1)=(256+d)+1 by omega,Nat.pow_succ]
    dsimp [scale,c] at *; omega

theorem funding (w : Nat) (large : 2^999≤w) : scale*(w+1)≤2^(w/scale) := by
  have low : scale*256≤w := Nat.le_trans (by decide +kernel : scale*256≤2^999) large
  have x : 256≤w/scale := by dsimp [scale,c] at *; omega
  have b := expDominates _ x
  dsimp [scale,c] at *; omega

def E : Nat → Nat → Nat
  | 0,w => w
  | n+1,w => E n (2^w)

theorem monoE {u v : Nat} (le : u≤v) (n : Nat) : E n u≤E n v := by
  induction n generalizing u v with
  | zero => exact le
  | succ n ih => exact ih (Nat.pow_le_pow_right (by decide) le)

private theorem pairs (k w : Nat) (take : 2*k≤32) (big : 2^999≤w) :
    ∃ xs : List Triple, Play w xs ∧ E k w≤w+xs.length ∧ ∀ p∈xs, sorted p ∧ p.1≤2*k := by
  induction k generalizing w with
  | zero => exact ⟨[],trivial,by simp [E],by simp⟩
  | succ k ih =>
    obtain ⟨a,pa,ca,za⟩ := layer (2*k+2) w (by omega) (by omega) big
    obtain ⟨b,pb,cb,zb⟩ := layer (2*k+1) (w+a.length) (by omega) (by omega) (by omega)
    have inc : 2^w≤w+a.length+b.length := by
      have f := funding w big
      have height : w≤(w+a.length)/scale := by dsimp [scale,c] at *; omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) height) cb
    obtain ⟨tail,pt,ct,zt⟩ := ih (w+a.length+b.length) (by omega) (by omega)
    let first := a++b
    have both : Play w first := DecimalExchange.join pa pb (by
      intro p hp q hq cmp
      have ex := (za p hp).2; have ey := (zb q hq).2; have le := cmp.1; omega)
    have pz (p : Triple) (m : p∈first) : sorted p ∧ 2*k<p.1 ∧ p.1≤2*(k+1) := by
      rcases List.mem_append.mp m with ha|hb
      · obtain ⟨s,e⟩ := za p ha; exact ⟨s,by omega,by omega⟩
      · obtain ⟨s,e⟩ := zb p hb; exact ⟨s,by omega,by omega⟩
    have zlen : first.length=a.length+b.length := List.length_append ..
    refine ⟨first++tail,DecimalExchange.join both (by simpa [zlen,Nat.add_assoc] using pt) ?_,?_,?_⟩
    · intro p hp q hq cmp
      have a := (pz p hp).2.1; have b := (zt q hq).2; have le := cmp.1; omega
    · have exp := monoE inc k
      change E k (2^w)≤_
      simp only [List.length_append,zlen]; omega
    · intro p hp; rcases List.mem_append.mp hp with ha|hb
      · exact ⟨(pz p ha).1,(pz p ha).2.2⟩
      · obtain ⟨s,le⟩ := zt p hb; exact ⟨s,by omega⟩

theorem expStep (k w : Nat) : E (k+1) w=2^(E k w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact ih (2^w)

/-- The specific witness promised by the uniform sorted-triple lemma. -/
theorem schedule (w : Nat) (big : 2^999≤w) :
    ∃ xs : List Triple, Play w xs ∧ E 12 w<w+xs.length ∧ ∀ p∈xs, sorted p := by
  obtain ⟨xs,h,clock,rows⟩ := pairs 13 w (by decide) big
  have grow (n : Nat) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have z := grow (E 12 w)
  rw [show 13=12+1 from rfl,expStep] at clock
  exact ⟨xs,h,by omega,fun p hp => (rows p hp).1⟩

#print axioms schedule
end SortedSupply
