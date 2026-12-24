import TreeThree.SelfPaidBase

/-! A compressed side records every member of the common open game,
including single-colour trees. In the latter case its output contains
no terminal. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap UpperShift
open NativeBranches (real Enters)
open FundingShapes (Bi leaf B C)
open EJ (Has into hasRoot)
open Small (E)
open UpperGhost (P Y order orderP RepOK)
open T5Wide (Open)
open FriedmanOrderBridge (TREE)

variable {a : Code} (p : Pool a 4) {t s n m : Nat} {x y : Raw}
  {X V : Bi} {T S : Small.Bi} {us vs : List Two}

open DModel (Obj raw)
open MultiOrder (Only)

def Represents (T : Small.Bi) (u : Raw) := ∃ z, RepOK T z ∧ u = p.write z

theorem keep (h : Represents p T x) (k : Represents p S y) (e : Emb x y) : E T S := by
  obtain ⟨u,⟨f,_,_,a,b⟩,rfl⟩ := h
  obtain ⟨v,⟨_,g,_,c,d⟩,rfl⟩ := k
  have cmp := (NativeBranches.exact ..).mp (p.writeReflect order.row.follow orderP a c b d e)
  exact ProfileTrees.law.trans f (ProfileTrees.law.trans cmp g)

theorem smallCode (h : Represents p T x) : cost x ≤ T.n := by
  obtain ⟨u,⟨_,_,eq,a,b⟩,rfl⟩ := h
  exact (p.size order.row.follow u a b).trans eq.le

theorem noTerminal {z : Obj} (h : ¬ Has (raw z)) : Valid U (p.write z) := by
  induction z with
  | bare => exact (h (EChain.self _)).elim
  | blue => exact (h (hasRoot _)).elim
  | one xs ih =>
    rw [Pool.write]
    refine .node (.inl rfl) Valid.unit ?_
    intro v m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ih i (fun d => h (EJ.hasNode.mpr ⟨i,d⟩))

theorem encodeGreen (c : Only 1 T) : ∃ x, Represents p T x ∧ Valid U x := by
  have h : ¬ E OpeningHC.D.1 T := fun e =>
    absurd (MultiOrder.ideal _ _ _ e c (0 : Fin 2)) (by decide)
  have k : ¬ E OpeningHC.D.2 T := fun e =>
    absurd (MultiOrder.ideal _ _ _ e c (0 : Fin 3)) (by decide)
  obtain ⟨z,f,g,eq⟩ := DModel.general h k
  refine ⟨p.write z,⟨z,⟨f,g,eq,?_,?_⟩,rfl⟩,noTerminal p ?_⟩
  · intro e
    exact absurd (MultiOrder.ideal _ _ _ (ProfileTrees.law.trans e g) c (0 : Fin 4)) (by decide)
  · intro e
    have sub := ProfileTrees.law.trans hasY (ProfileTrees.law.trans e g)
    exact absurd (MultiOrder.ideal _ _ _ sub c (0 : Fin 4)) (by decide)
  intro e
  have hit := ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) g
  exact absurd (MultiOrder.ideal _ _ _ hit c (0 : Fin 1)) (by decide)

theorem encode (h : Open T) : ∃ x, Represents p T x ∧ good a (p.tag 3) x := by
  rcases h with c|c
  · obtain ⟨f,g⟩ := DModel.original c.1.1
    exact ⟨p.emit T,⟨DModel.view T,⟨f,g,DModel.size c.1.1,ready c⟩,rfl⟩,(protect p c).good⟩
  obtain ⟨x,k,v⟩ := encodeGreen p c
  exact ⟨x,k,Clear.good ⟨clearLang v _,separate (.tip _) v⟩⟩

theorem lineValid (v : Valid U x) (n) : Valid U (line x n) := by
  induction n with
  | zero => exact v
  | succ n ih => exact .node (.inl rfl) .unit (List.forall_mem_cons.mpr ⟨ih,by simp⟩)

theorem lineCancel (v : Valid U x) (e : Emb (line x n) (line y n)) : Emb x y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (cancel (clearLang (lineValid v n) .unit) e)

abbrev flag (n : Nat) := line (green []) n

theorem height (v : Valid U x) (e : Emb (line x n) (flag m)) : n ≤ m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      rcases Emb.node_iff.mp e with ⟨_,_,f,_,_⟩|⟨_,k,_⟩
      · exact (f ⟨0,by simp⟩).elim0
      contradiction
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact Nat.succ_le_succ (ih (cancel (clearLang (lineValid v n) .unit) e))

theorem greenFirst (v : Valid U x) (u : good a (p.tag 3) y) : allowed a (p.tag 3) (x,y) := by
  obtain ⟨xs,g,_⟩ := clear v
  exact ⟨Clear.good ⟨clearLang v _,separate (.tip _) v⟩,⟨xs,g⟩,u⟩

theorem fixed {xs : List Small.Bi} (h : TreeLegal s xs) (all : ∀ T ∈ xs, Open T)
    (fit : s+n+1 ≤ t) :
    ∃ us, Play p t us ∧ us.length = xs.length ∧ ∀ u ∈ us, u.1 = flag n := by
  suffices ∃ us, Play p t us ∧ us.length = xs.length ∧
      ∀ u ∈ us, u.1 = flag n ∧ ∃ T ∈ xs, Represents p T u.2 by
    obtain ⟨us,play,len,rep⟩ := this
    exact ⟨us,play,len,fun u m => (rep _ m).1⟩
  induction xs generalizing s t with
  | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨x,r,v⟩ := encode p (all _ (.head _))
    obtain ⟨us,k,len,rep⟩ := ih h.2.2 (fun _ m => all _ (.tail _ m)) (t:=t+1) (by omega)
    refine ⟨(flag n,x)::us,⟨⟨?_,?_,k.1⟩,List.forall_mem_cons.mpr
      ⟨greenFirst p (lineValid leafValid n) v,k.2⟩⟩,by simp [len],?_⟩
    · change cost (line (green []) n) + cost x ≤ t
      rw [lineCost,show cost (green []) = 1 by simp [green,cost]]
      have := (smallCode p r).trans h.1
      omega
    · intro u m e
      obtain ⟨_,S,l,d⟩ := rep u m
      exact h.2.1 S l (keep p r d e.2)
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨rfl,T,.head _,r⟩
    obtain ⟨g,S,l,d⟩ := rep u m
    exact ⟨g,S,.tail _ l,d⟩

#print axioms fixed
end TreeThree.SelfPaid
