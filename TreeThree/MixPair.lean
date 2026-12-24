import TreeThree.BinaryDelay

/-! If the two variable children avoid the marker, the marker occupies
a unique child of the target. A second copy cannot fit there too. -/
noncomputable section
namespace TreeThree.MixPair
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child smaller)

variable {P U V U' V' : Tree 1}

def pack (P U V : Tree 1) := node ![P,U,V]
def double (P : Tree 1) := GuardPair.fork P P

theorem packSize (P U V) : (pack P U V).n = 1 + P.n + U.n + V.n := by
  simp [pack,RayShape.total,Fin.sum_univ_succ,Nat.add_assoc]

theorem doubleSize (P) : (double P).n = 1 + P.n + P.n :=
  GuardPair.forkSize _ _

private theorem fixed (a : ¬ E P U') (b : ¬ E P V') {i : Fin 3}
    (h : E P (![P,U',V'] i)) : i = 0 := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · rfl
  · exact (a h).elim
  exact (b h).elim

private theorem root (a : ¬ E P U') (b : ¬ E P V') {d : Nat} {f : Fin d → Tree 1}
    {i : Fin d} (p : f i = P) (h : E (node f) (pack P U' V')) :
    ∃ g : Fin d → Fin 3, Function.Injective g ∧ ∀ j, E (f j) (![P,U',V'] (g j)) := by
  rcases project h with e|⟨j,hj⟩
  · exact e
  have sub := child f i
  rw [p] at sub
  have eq := fixed a b (ProfileTrees.law.trans sub hj)
  rw [eq] at hj
  have lt := smaller f i
  rw [p] at lt
  exact (not_le_of_gt lt (ProfileTrees.mono hj)).elim

theorem reflect (a : ¬ E P U') (b : ¬ E P V') (h : E (pack P U V) (pack P U' V')) :
    (E U U' ∧ E V V') ∨ (E U V' ∧ E V U') := by
  obtain ⟨g,inj,m⟩ := root a b (f:=![P,U,V]) (i:=0) rfl h
  have z := fixed a b (m 0)
  have n := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have l := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have q := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have u := m 1
  have v := m 2
  rcases (by omega : (g 1 = 1 ∧ g 2 = 2) ∨ (g 1 = 2 ∧ g 2 = 1)) with ⟨i,j⟩|⟨i,j⟩
  · rw [i] at u
    rw [j] at v
    exact .inl ⟨u,v⟩
  rw [i] at u
  rw [j] at v
  exact .inr ⟨u,v⟩

theorem exclude (a : ¬ E P U') (b : ¬ E P V') : ¬ E (double P) (pack P U' V') := by
  intro h
  obtain ⟨g,inj,m⟩ := root a b (f:=![P,P]) (i:=0) rfl h
  exact (by decide : (0:Fin 2) ≠ 1) (inj ((fixed a b (m 0)).trans (fixed a b (m 1)).symm))

#print axioms packSize
#print axioms doubleSize
#print axioms reflect
#print axioms exclude
end TreeThree.MixPair
end
