import TreeThree.UpperShiftRoom

/-! Ten preliminary pairs buy room for both coordinates at allowance
eight. The first coordinate contains the terminal labelled two. No
later first coordinate may contain this terminal. -/
namespace TreeThree.UpperShift
open TreeResearch Upper ExtraCap Trim
variable {a : Code} {x y c : Raw} {n m t : Nat}

def line (x : Raw) : Nat → Raw
  | 0 => x
  | j+1 => bud (line x j)

theorem budCost (x : Raw) : cost (bud x) = cost x + 1 := by
  simp [bud,green,cost,Nat.add_comm]

theorem lineCost (x : Raw) (n : Nat) : cost (line x n) = cost x + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,budCost,ih,Nat.add_assoc]

theorem cancel {x y : Raw} (vx : Valid (Lang a) x) (e : Emb (bud x) (bud y)) : Emb x y := by
  rcases Emb.node_iff.mp e with ⟨_,_,f,_,sub⟩|⟨z,m,d⟩
  · have eq : f ⟨0,by simp⟩ = ⟨0,by simp⟩ := Subsingleton.elim (α:=Fin 1) _ _
    have h := sub ⟨0,by simp⟩
    rw [eq] at h
    exact h
  obtain rfl := List.mem_singleton.mp m
  exact ExtraCap.trans (.dive (.head _) (ExtraCap.self vx)) d

theorem grow {q : Raw} (v : Valid (Lang a) q) : Valid (Lang a) (bud q) :=
  .node (.inl rfl) .unit (List.forall_mem_cons.mpr ⟨v,by simp⟩)

def Clear (a : Code) (c x : Raw) := Valid (Lang a) x ∧ ¬ Emb (tip c) x

theorem Clear.good (h : Clear a c x) : good a c x := by
  refine ⟨h.1,?_⟩
  have sub {y} (e : Emb (bud (tip c)) y) : Emb (tip c) y := by
    generalize eq : bud (tip c) = x at e
    induction e with
    | dive m _ ih => exact .dive m (ih eq)
    | node _ f _ t => cases eq; exact .dive (List.get_mem _ (f ⟨0,by simp⟩)) (t ⟨0,by simp⟩)
    | _ => cases eq
  exact fun e => h.2 (sub e)

theorem Clear.bud (h : Clear a c x) : Clear a c (ExtraCap.bud x) := by
  refine ⟨grow h.1,?_⟩
  intro e
  rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,d⟩
  · contradiction
  obtain rfl := List.mem_singleton.mp m
  exact h.2 d

theorem Clear.line (h : Clear a c x) (n : Nat) : Clear a c (UpperShift.line x n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.bud

theorem cleanLeaf (a c) : Clear a c (green []) :=
  ⟨clearLang leafValid a,separate (.tip _) leafValid⟩

theorem cleanTag (pool : Pool a 4) : Clear a (pool.tag 3) (tip (pool.tag 2)) := by
  refine ⟨.node (.inr rfl) (pool.valid 2 (by decide)) (by simp),?_⟩
  intro e
  rcases Emb.node_iff.mp e with ⟨_,k,_⟩|⟨_,m,_⟩
  · exact absurd (pool.reflect _ (by decide) _ (by decide) k) (by decide)
  contradiction

theorem lineOrder (h : Clear a c x) (empty : ∀ z, ¬ Emb (bud z) x)
    (e : Emb (line x n) (line x m)) : n ≤ m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact (empty _ e).elim
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact Nat.succ_le_succ (ih (cancel (h.line n).1 e))

def batch (x : Raw) : Nat → List Two
  | 0 => []
  | k+1 => (x,line (green []) k) :: batch x k

theorem batchLen (x : Raw) (k) : (batch x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [batch,List.length_cons,ih]

theorem batchMem {w} (p : w∈batch x n) : ∃ k<n, w=(x,line (green []) k) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp p with rfl|p
    · exact ⟨n,by omega,rfl⟩
    obtain ⟨k,le,rfl⟩ := ih p
    exact ⟨k,by omega,rfl⟩

theorem batchLeg (fit : cost x+n ≤ t) : Legal rel fee t (batch x n) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_,ih (by omega)⟩
    · change cost x + cost (line (green []) n) ≤ t
      rw [lineCost,show cost (green []) = 1 by simp [green,cost]]
      omega
    intro w m e
    obtain ⟨k,le,rfl⟩ := batchMem m
    have h := lineOrder (cleanLeaf .unit .unit) (by
      intro z h
      rcases Emb.node_iff.mp h with ⟨_,_,f,_⟩|⟨_,m,_⟩
      · exact (f ⟨0,by simp⟩).elim0
      contradiction) (n:=n) (m:=k) e.2
    omega

def rod (p : Pool a 4) (n : Nat) := line (tip (p.tag 2)) n

def warm (p : Pool a 4) :=
  batch (rod p 3) 1 ++ batch (rod p 2) 3 ++ batch (rod p 1) 6

theorem warmSize (p : Pool a 4) : (warm p).length = 10 := rfl

theorem warmMem (p : Pool a 4) {w} (m : w∈warm p) :
    ∃ i j, 0 < i ∧ w=(rod p i,line (green []) j) := by
  rcases List.mem_append.mp m with l|r
  · rcases List.mem_append.mp l with f|g
    · obtain ⟨j,_,rfl⟩ := batchMem f
      exact ⟨3,j,by decide,rfl⟩
    obtain ⟨j,_,rfl⟩ := batchMem g
    exact ⟨2,j,by decide,rfl⟩
  obtain ⟨j,_,rfl⟩ := batchMem r
  exact ⟨1,j,by decide,rfl⟩

theorem warmGood (p : Pool a 4) {w} (m : w∈warm p) : allowed a (p.tag 3) w := by
  obtain ⟨i,j,pos,rfl⟩ := warmMem p m
  refine ⟨((cleanTag p).line i).good,?_,((cleanLeaf _ _).line j).good⟩
  cases i with
  | zero => contradiction
  | succ i => exact ⟨[_],rfl⟩

theorem rodCost (p : Pool a 4) (i) : cost (rod p i) ≤ 3+i := by
  rw [rod,lineCost]
  have h := p.fee 2 (by decide)
  simp [tip,cost]
  omega

theorem down (p : Pool a 4) {i j k l} (lt : j<i) :
    ∀ u∈batch (rod p i) k, ∀ v∈batch (rod p j) l, ¬ rel u v := by
  intro u m v n e
  obtain ⟨_,_,rfl⟩ := batchMem m
  obtain ⟨_,_,rfl⟩ := batchMem n
  exact Nat.not_le_of_gt lt (lineOrder (cleanTag p) (by
    intro z h
    rcases Emb.node_iff.mp h with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction) e.1)

theorem warmLeg (p : Pool a 4) : Legal rel fee 7 (warm p) := by
  have f : Legal rel fee 7 (batch (rod p 3) 1) := batchLeg (by have := rodCost p 3; omega)
  have g : Legal rel fee 8 (batch (rod p 2) 3) := batchLeg (by have := rodCost p 2; omega)
  have h : Legal rel fee 11 (batch (rod p 1) 6) := batchLeg (by have := rodCost p 1; omega)
  have fg := DecimalExchange.join f g (down p (by decide))
  apply DecimalExchange.join fg h
  intro u m
  rcases List.mem_append.mp m with l|l
  · exact down p (by decide : 1<3) _ l
  exact down p (by decide : 1<2) _ l

end TreeThree.UpperShift
