import TreeThree.QuadPhaseReplay

/-! At a sufficiently late first triple, a reserve of t−8 moves
buys a replay by triples. Seven initial padding moves with stems of
length at least three cover the difference in cost. -/
namespace TreeThree.QuadPhase
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open T5 (frame arms pair high)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Quad Triple Target)
open Shift (Payload)
open Small (E)

variable {w X Y Z A D : Bi} {T U V : Small.Bi} {a b c : Fin 3 → Bi}
  {t k n : Nat} {xs : List Small.Bi}

def pad (a : Fin 3 → Bi) (k : Nat) (i : Fin 3) :=
  stem C (if i=0 then k else 0) (unary C (high (a i)))

private theorem stemInfo (c : ¬ Has X) (k : Nat) :
    ¬ Has (stem C k X) ∧ Enters X (stem C k X) ∧
      (stem C k X).nodes.length = X.nodes.length+k := by
  induction k with
  | zero => exact ⟨c,EChain.self _,rfl⟩
  | succ k ih =>
    exact ⟨upGreen ih.1,into ih.2.1 (SevenArms.up _),
      by rw [FundingShapes.stem,T5.unarySize,ih.2.2,Nat.add_assoc]⟩

theorem padPlain (p : Plain a) (k : Nat) : Plain (pad a k) :=
  fun i => (stemInfo (upGreen (highGreen (p i))) _).1

theorem padHigh (p : Plain a) (k i) : Enters (high (a i)) (pad a k i) :=
  into (SevenArms.up _) (stemInfo (upGreen (highGreen (p i))) _).2.1

theorem padFee (p : Plain a) (k i) :
    (pad a k i).nodes.length = (a i).nodes.length + 3 + (if i=0 then k else 0) := by
  rw [pad,(stemInfo (upGreen (highGreen (p i))) _).2.2,T5.unarySize,highSize]

theorem padSize (p : Plain a) (k : Nat) : total (pad a k) = total a + 9 + k := by
  simp only [total,padFee p,if_true,if_neg (by decide : (1:Fin 3) ≠ 0),
    if_neg (by decide : (2:Fin 3) ≠ 0)]
  omega

theorem separate (p : Plain a) (f : First a) (k : Nat) (x : Item a)
    (e : Fits (pad a k) x.out) : False := by
  cases x with
  | three _ _ miss => exact miss (toPut f (padHigh p k) e)
  | four X _ =>
    obtain ⟨g,inj,sub⟩ := e
    obtain ⟨i,u⟩ := (Finite.injective_iff_surjective.mp inj) 0
    have cmp := sub i
    rw [u] at cmp
    have le : (pad a k i).nodes.length ≤ (high (a 0)).nodes.length := EChain.mono cmp
    rw [padFee p,highSize] at le
    have := f i
    omega

noncomputable def entry (w : Bi) (a : Fin 3 → Bi) (k : Nat) := real (root w (pad a k))
noncomputable def front (w : Bi) (a : Fin 3 → Bi) : Nat → List Small.Bi
  | 0 => []
  | k+1 => entry w a k :: front w a k

theorem frontLength (w : Bi) (a) (k : Nat) : (front w a k).length = k := by
  induction k <;> simp_all [front]

theorem frontMem (m : T ∈ front w a k) : ∃ j, j < k ∧ T = entry w a j := by
  induction k with
  | zero => simp [front] at m
  | succ k ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨k,Nat.lt_succ_self _,rfl⟩
    obtain ⟨j,lt,e⟩ := ih m
    exact ⟨j,by omega,e⟩

theorem entrySize (s : Payload w) (p : Plain a) (j : Nat) :
    (entry w a j).n = 5 + total a + 9 + j := by
  change (root w (pad a j)).nodes.length = _
  rw [rootSize s,padSize p]
  omega

theorem frontPlay (s : Payload w) (p : Plain a) (fit : 5 + total a + 8 + k ≤ t) :
    TreeLegal t (front w a k) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    rw [front]
    refine ⟨by rw [entrySize s p]; omega,?_,ih (by omega)⟩
    intro U m e
    obtain ⟨i,lt,rfl⟩ := frontMem m
    have := ProfileTrees.mono e
    rw [entrySize s p,entrySize s p] at this
    omega

theorem padded {rest : List Small.Bi}
    (s : Shift.Payload w) (high : 23 ≤ t) (g : Eleven.Triple w T)
    (ok : TreeLegal t (T::rest))
    (all : ∀ U ∈ rest, Eleven.Triple w U ∨ (Eleven.Quad w U ∧ ¬ Small.E (real (Eleven.Target w)) U)) :
    ∃ after, TreeLegal (t+(t-8)) after ∧ after.length = 7+rest.length ∧
      ∀ V ∈ after, Eleven.Triple w V := by
  obtain ⟨a,p,f,e⟩ := beginAt g
  have fit := e.size.le.trans ok.1
  rw [rootSize s] at fit
  obtain ⟨ys,leg,len,each⟩ := replay s p f ok.2.2 (fun U m => ⟨all U m,
    fun cmp => ok.2.1 _ m (ProfileTrees.law.trans e.2 cmp)⟩)
  have pre : TreeLegal (t+(t-8)) (front w a 7) := frontPlay s p (by omega)
  have post : TreeLegal (t+(t-8)+(front w a 7).length) ys :=
    relax leg (by rw [frontLength]; omega)
  have play := DecimalExchange.join pre post (by
    intro V m U n cmp
    obtain ⟨i,_,rfl⟩ := frontMem m
    obtain ⟨x,_,rfl,_⟩ := each U n
    exact separate p f i x (matchRoot s (clear p x) cmp))
  refine ⟨_,play,by rw [List.length_append,frontLength,len],?_⟩
  intro V m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,_,rfl⟩ := frontMem m
    exact triple w (padPlain p i)
  obtain ⟨x,_,rfl,_⟩ := each V m
  exact triple w (clear p x)

#print axioms padded
end TreeThree.QuadPhase
