import TreeThree.UpperShiftRaw

/-! A certificate consists of a whole list of pairs admissible
before the unrestricted continuation. One unit of root cost leaves
seven units at the first artificial move. -/
namespace TreeThree.UpperShift
open TreeResearch Upper ExtraCap Trim UpperGhost
open GlobalExchange
open OpeningLift (anyTree)
open PayloadCode (Free)

abbrev Two := Raw × Raw
def rel (x y : Two) := Emb x.1 y.1 ∧ Emb x.2 y.2
def fee (x : Two) := cost x.1 + cost x.2
def good (a : Code) (c x : Raw) := Valid (Lang a) x ∧ ¬ Emb (bud (tip c)) x
def allowed (a : Code) (c : Raw) (x : Two) :=
  good a c x.1 ∧ (∃ xs, x.1 = green xs) ∧ good a c x.2

def Paid (a : Code) (c : Raw) (k : Nat) :=
  ∃ ws, Legal rel fee 7 ws ∧ (∀ w∈ws, allowed a c w) ∧ ws.length = k

def emit (f : Raw → Raw) (w : Two) := token (f w.1) (f w.2)

variable {a b : Code} {f : Raw → Raw} {slots : List Code} {c : Raw}
    (h : ∀ z, Valid (Lang a) z → ¬ Emb (bud (tip c)) z →
      MapOK (Lang a) (.tree b slots) (bud (tip c)) f z)

include h in
theorem legal {n ws} (leg : Legal rel fee n ws) (ok : ∀ w∈ws, allowed a c w) :
    Legal Emb cost n (ws.map (emit f)) := by
  induction ws generalizing n with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨⟨v,m⟩,_,g,l⟩ := ok w (.head _)
    have x := h _ v m
    have y := h _ g l
    refine ⟨?_,?_,ih leg.2.2 (fun t k => ok t (.tail _ k))⟩
    · simp only [emit,token,pack,cost,List.map_nil,List.sum_nil,Nat.add_zero]
      exact (Nat.add_le_add x.fee y.fee).trans leg.1
    intro t k e
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp k
    obtain ⟨⟨v',m'⟩,_,g',l'⟩ := ok _ (.tail _ j)
    obtain ⟨d,z⟩ := Emb.pair_iff.mp (Emb.right_iff.mp (Emb.right_iff.mp e))
    have d' := (Emb.pair_iff.mp (Emb.right_iff.mp z)).1
    exact leg.2.1 _ j ⟨x.reflect _ v' m' d,y.reflect _ g' l' d'⟩

include h in
theorem noHit {Y w} (xv : Valid a c) (t : allowed a c w)
    (v : Valid (Lang a) Y) (no : ¬ Emb (bud (bud (tip c))) Y) :
    side (f (tip c)) (f w.1) (strip f Y) := by
  have zv : Valid (Lang a) (tip c) := .node (.inr rfl) xv (by simp)
  have zn : ¬ Emb (bud (tip c)) (tip c) := by
    intro e
    rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction
  rcases root v with ⟨d,rfl,_⟩|⟨ys,rfl,all⟩
  · trivial
  change ∀ y ∈ ys.map f, Emb (f (tip c)) y → ¬ Emb (f w.1) y
  intro y m e r
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
  have un := outside no k
  have hit := (h _ zv zn).reflect _ (all u k) un e
  have g := (h _ t.1.1 t.1.2).reflect _ (all u k) un r
  obtain ⟨d,rfl⟩ := hitIsTip (all u k) un hit
  obtain ⟨xs,eq⟩ := t.2.1
  rw [eq] at g
  rcases Emb.node_iff.mp g with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction

private theorem budget {a b slots x f}
    (h : ∀ z, Valid (Lang a) z → ¬ Emb x z → MapOK (Lang a) (.tree b slots) x f z)
    {n zs} (ok : Legal Emb cost (n+1) zs)
    (adm : ∀ z∈zs, Valid (Lang a) z ∧ ¬ Emb (bud x) z) :
    Legal Emb cost n (zs.map (strip f)) := by
  induction zs generalizing n with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨_,sz,cmp⟩ := stripping h (adm z (.head _)).1 (adm z (.head _)).2
    refine ⟨by have := ok.1; omega,?_,ih ok.2.2 (fun u m => adm u (.tail _ m))⟩
    intro t m e
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,no⟩ := adm u (.tail _ k)
    exact ok.2.1 u k (cmp _ v no e)

theorem early {a c d e ys k} (paid : Paid a c k)
    (vc : Valid a c) (cx : cost (bud (tip c)) ≤ 5)
    (vs : Valid (Lang a) (green [tip c,d,e]))
    (turn : cost (green [tip c,d,e]) ≤ 7)
    (no : ¬ Emb (bud (bud (tip c))) (green [tip c,d,e]))
    (tail : Legal Emb cost (8+k) ys)
    (adm : ∀ T∈ys, Valid (Lang a) T ∧ ¬ Emb (bud (bud (tip c))) T ∧
      ¬ Emb (green [tip c,d,e]) T) :
    8 + k + ys.length ≤ Trim.bound (Lang a) 6 := by
  have tipOK : Valid (Lang a) (tip c) := .node (.inr rfl) vc (by simp)
  have start : Valid (Lang a) (bud (tip c)) :=
    .node (.inl rfl) .unit (List.forall_mem_cons.mpr ⟨tipOK,by simp⟩)
  obtain ⟨b,cs,rep,cap⟩ := rootOne start cx
  obtain ⟨f,h⟩ := code rep
  obtain ⟨v,l,reflect⟩ := stripping h vs no
  have av : Valid (.bag (.tree b cs)) (.bag [f (tip c), f d, f e]) := by
    change Valid (TagTree a b cs) (.right (.bag [f (tip c), f d, f e])) at v
    cases v
    assumption
  have cheap : cost (.bag [f (tip c), f d, f e]) ≤ 6 := by
    change cost (.right (.bag [f (tip c), f d, f e])) + 1 ≤ _ at l
    rw [cost] at l
    omega
  obtain ⟨ws,pre,items,len⟩ := paid
  obtain ⟨s,m,tok,r,rf,code⟩ := grant (a:=a) av cheap
  let q := s.1
  let R (y u : Raw) := r y u ∧ ∀ w∈ws, ¬ Emb (emit f w) u
  have post : Legal Emb cost (7+k) (ys.map (strip f)) := by
    apply budget h _ (fun T k => ⟨(adm T k).1,(adm T k).2.1⟩)
    rwa [show 7+k+1=8+k by omega]
  have lift (y : Raw) (my : y∈ys.map (strip f)) : Represents q R y := by
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp my
    obtain ⟨a,b,c⟩ := adm T k
    obtain ⟨u,g,v,l,avoid⟩ := code _ (stripping h a b).1 (fun sub => c (reflect T a b sub))
    exact ⟨u,⟨g,fun w p => avoid _ _ (noHit h vc (items _ p) a b)⟩,v,l⟩
  obtain ⟨zs,leg,all,eq,orig⟩ := Upper.lift post
    (r:=R) (fun _ _ _ _ a b => rf a.1 b.1) lift
  have after : Legal Emb cost (7+(ws.map (emit f)).length) zs := by
    rwa [List.length_map,len]
  have play := DecimalExchange.join (legal h pre items) after (by
    intro x mx y my
    obtain ⟨w,p,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,_,_,free⟩ := orig y my
    exact free _ p)
  have game : Sequence q 7 (k+ys.length) := by
    refine ⟨_,play,?_,by rw [List.length_append,eq,List.length_map,List.length_map,len]⟩
    intro x mx
    rcases List.mem_append.mp mx with p|p
    · obtain ⟨w,k,rfl⟩ := List.mem_map.mp p
      obtain ⟨⟨x,y⟩,_,u,v⟩ := items _ k
      exact tok _ _ (h _ x y).valid (h _ u v).valid
    exact all x p
  have le := ((Trim.cap game).trans (Trim.step m)).trans (eraseUnit ..)
  change Trim.bound _ 6 + 1 ≤ Trim.bound _ 6 at cap
  unfold Lang
  omega

theorem realRoom {k} (pool : Pool a 4) (paid : Paid a (pool.tag 3) k) :
    8+k + ShiftBounds.value P Y (DPrelude.green 2) (8+k) ≤ Trim.bound (Lang a) 6 := by
  have ord := order.row
  have next := ord.follow
  obtain ⟨v6,_⟩ := SixClass.valid ord (.inl rfl)
  obtain ⟨v7,fee⟩ := Seven.valid ord 0 0
  change SixClass.allowed Small.hit P Y (SixClass.double Z) (Seven.leaves Z 0 0) at v7
  change (Seven.leaves Z 0 0).n = 7 at fee
  rw [←e7] at v7 fee
  obtain ⟨xs,leg,all,len⟩ := (peakSpec (8+k) (Seven.permit anyTree P Y Z 0 0)).1
  obtain ⟨ys,legal,sz,each⟩ := play pool leg all
  change 8+k + peak (8+k) (Seven.permit anyTree P Y Z 0 0) ≤ _
  rw [←len,←sz]
  have p6 : Free P tree6 := v6.1.2
  have q6 : Free Y tree6 := v6.2
  have p7 : Free P tree7 := v7.1.1.2
  have q7 : Free Y tree7 := v7.1.2
  have va := pool.writeValid next p7 q7
  have fc := (pool.size next _ p7 q7).trans fee.le
  have no : ¬ Emb (pool.write tree6) (pool.write tree7) :=
    fun e => v7.2 ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p6 p7 q6 q7 e))
  have cash : cost (bud (tip (pool.tag 3))) ≤ 5 := by
    have h := pool.fee 3 (by decide)
    simp [bud,green,tip,cost]
    omega
  rw [encode6,encode7] at no
  rw [encode7] at va fc
  apply early paid (pool.valid 3 (by decide)) cash va fc no legal
  intro t k
  obtain ⟨T,m,x,⟨_,g,_,u,v⟩,rfl⟩ := each _ k
  rw [←encode6,←encode7]
  have adm := all T m
  unfold Seven.permit at adm
  rw [←e7] at adm
  refine ⟨pool.writeValid next u v,?_,?_⟩
  · intro e
    exact adm.1.2 (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p6 u q6 v e)) g)
  intro e
  exact adm.2 (ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (pool.writeReflect next orderP p7 u q7 v e)) g)

#print axioms realRoom
end TreeThree.UpperShift
