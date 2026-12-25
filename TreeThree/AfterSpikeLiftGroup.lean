import TreeThree.InsideBase

/-! Partition a variable number of children into two marked groups.
Neither group may absorb the other through a child, but the two
groups may match in either order, and either can be empty. -/
noncomputable section
namespace TreeThree.AfterSpikeLift
open TreeResearch
open ProfileTrees (E)
open RayShape (node child project align up upIn upSize)
open GuardPair (fork forkSize)
open Inside (Safe)
variable {n a b c d m : Nat} {G : Tree 1}

def packet (G : Tree 1) (f : Fin a → Tree 1) := node (Fin.cons G f)

theorem packetSize (G : Tree 1) (f : Fin a → Tree 1) :
    (packet G f).n = 1 + (G.n + ∑ i, (f i).n) := by
  rw [packet,RayShape.total,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem reject {f : Fin a → Tree 1} {g : Fin b → Tree 1}
    (miss : ∀ i, ¬ E G (g i)) (j : Fin (b+1)) :
    ¬ E (packet G f) ((Fin.cons G g : Fin (b+1) → Tree 1) j) := by
  intro e
  cases j using Fin.cases with
  | zero => exact StarWarm.noSmall (RayShape.smaller (Fin.cons G f) 0) e
  | succ j =>
    rw [Fin.cons_succ] at e
    exact miss j (ProfileTrees.law.trans (child (Fin.cons G f) 0) e)

private theorem recover {f : Fin a → Tree 1} {g : Fin b → Tree 1}
    (miss : ∀ i, ¬ E G (g i)) (e : E (packet G f) (packet G g)) :
    ∃ p : Fin a → Fin b, Function.Injective p ∧ ∀ i, E (f i) (g (p i)) := by
  rcases project e with ⟨p,inj,h⟩|⟨j,k⟩
  · have fix : p 0 = 0 := by
      have z := h 0
      cases eq : p 0 using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [eq,Fin.cons_succ] at z
        exact (miss j z).elim
    have ne (i : Fin a) : p i.succ ≠ 0 :=
      fun u => Fin.succ_ne_zero _ (inj (u.trans fix.symm))
    let q (i : Fin a) := (p i.succ).pred (ne i)
    have eq (i) : (q i).succ = p i.succ := Fin.succ_pred ..
    refine ⟨q,?_,?_⟩
    · intro i j u
      apply Fin.succ_injective
      exact inj ((eq i).symm.trans ((congrArg Fin.succ u).trans (eq j)))
    intro i
    have v := h i.succ
    rw [←eq i,Fin.cons_succ,Fin.cons_succ] at v
    exact v
  exact (reject miss j k).elim

def front (a b : Nat) (f : Fin (a+b) → Tree 1) (i : Fin a) := f (i.castAdd b)
def rear (a b : Nat) (f : Fin (a+b) → Tree 1) (i : Fin b) := f (i.natAdd a)

def code (a b : Nat) (G : Tree 1) (f : Fin (a+b) → Tree 1) :=
  fork (packet G (front a b f)) (packet G (rear a b f))

private theorem noDive {f : Fin (a+b) → Tree 1} {g : Fin c → Tree 1}
    (miss : ∀ i, ¬ E G (g i)) : ¬ E (code a b G f) (packet G g) := by
  intro e
  rcases project e with ⟨p,_,h⟩|⟨j,k⟩
  · exact reject (f:=front a b f) miss (p 0) (h 0)
  exact reject (f:=front a b f) miss j (ProfileTrees.law.trans (GuardPair.left _ _) k)

theorem codeSize (a b : Nat) (G : Tree 1) (f : Fin (a+b) → Tree 1) :
    (code a b G f).n = (∑ i, (f i).n) + 2*G.n + 3 := by
  rw [code,forkSize,packetSize,packetSize,Fin.sum_univ_add]
  unfold front rear
  omega

private theorem combine {f : Fin (a+b) → Tree 1} {g : Fin m → Tree 1}
    {s : Fin c → Fin m} {t : Fin d → Fin m}
    (si : Function.Injective s) (ti : Function.Injective t)
    (disjoint : ∀ i j, s i ≠ t j)
    (miss : ∀ i, ¬ E G (g i))
    (l : E (packet G (front a b f)) (packet G (g ∘ s)))
    (r : E (packet G (rear a b f)) (packet G (g ∘ t))) :
    ∃ p : Fin (a+b) → _, Function.Injective p ∧ ∀ i, E (f i) (g (p i)) := by
  obtain ⟨p,ip,hp⟩ := recover (fun i => miss (s i)) l
  obtain ⟨q,iq,hq⟩ := recover (fun i => miss (t i)) r
  refine ⟨Fin.addCases (s ∘ p) (t ∘ q),?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right,Function.comp_apply] <;> intro eq
    · exact congrArg _ (ip (si eq))
    · exact (disjoint _ _ eq).elim
    · exact (disjoint _ _ eq.symm).elim
    exact congrArg _ (iq (ti eq))
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.addCases_left]; exact hp i
  | right i => simp only [Fin.addCases_right]; exact hq i

theorem matchesAtRoot {f : Fin (a+b) → Tree 1} {g : Fin (c+d) → Tree 1}
    (miss : ∀ i, ¬ E G (g i)) (e : E (code a b G f) (code c d G g)) :
    ∃ p : Fin (a+b) → _, Function.Injective p ∧ ∀ i, E (f i) (g (p i)) := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have si := Fin.castAdd_injective c d
  have ti : Function.Injective (Fin.natAdd c : Fin d → _) :=
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have disjoint (i : Fin c) (j : Fin d) : i.castAdd d ≠ j.natAdd c := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val = c + j.val at e
    omega
  rcases project e with ⟨p,ip,h⟩|⟨j,k⟩
  · have both : p 0 ≠ p 1 := fun e => (by decide : (0:Fin 2) ≠ 1) (ip e)
    have l := h 0
    have r := h 1
    rcases two (p 0) with ll|lr
    · have rr := (two (p 1)).resolve_left fun z => both (ll.trans z.symm)
      rw [ll] at l
      rw [rr] at r
      exact combine (a:=a) (b:=b) si ti disjoint miss l r
    have rl := (two (p 1)).resolve_right fun z => both (lr.trans z.symm)
    rw [lr] at l
    rw [rl] at r
    exact combine (a:=a) (b:=b) ti si (fun i j => (disjoint j i).symm) miss l r
  rcases two j with rfl|rfl
  · exact (noDive (g:=front c d g) (fun i => miss _) k).elim
  exact (noDive (g:=rear c d g) (fun i => miss _) k).elim

variable {f : Fin (a+b) → Tree 1}

private theorem packetSafe {h : Fin a → Tree 1}
    (ha : a ≤ n) (safe : Safe n G) (ok : ∀ i, Safe n (h i)) : Safe n (packet G h) := by
  apply Safe.node (by omega)
  intro i
  cases i using Fin.cases with
  | zero => exact safe
  | succ i => simpa using ok i

theorem codeSafe (hn : 5 ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (safe : Safe n G) (ok : ∀ i, Safe n (f i)) : Safe n (code a b G f) := by
  apply Safe.node (by omega)
  intro i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact packetSafe (h:=front a b f) ha safe (fun j => ok _)
  exact packetSafe (h:=rear a b f) hb safe (fun j => ok _)

private theorem packetOmit {h : Fin a → Tree 1} {W : Fin (n+2) → Tree 1}
    (ha : a ≤ n) (safe : ¬ E (node W) G) (ok : ∀ i, ¬ E (node W) (h i)) :
    ¬ E (node W) (packet G h) := by
  intro e
  obtain ⟨i,y⟩ := Inside.down (by omega : a+1 < n+2) e
  cases i using Fin.cases with
  | zero => exact safe y
  | succ i => exact ok i y

theorem codeOmit {W : Fin (n+2) → Tree 1} (hn : 5 ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (safe : ¬ E (node W) G) (ok : ∀ i, ¬ E (node W) (f i)) :
    ¬ E (node W) (code a b G f) := by
  intro e
  obtain ⟨i,y⟩ := Inside.down (by omega : 2 < n+2) e
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact packetOmit (h:=front a b f) ha safe (fun j => ok _) y
  exact packetOmit (h:=rear a b f) hb safe (fun j => ok _) y

theorem codeDepth (a b : Nat) (G : Tree 1) (f : Fin (a+b) → Tree 1) :
    E (up (up G)) (code a b G f) := by
  apply align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
  intro i
  change E (up G) (packet G (front a b f))
  apply align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
  exact fun _ => ProfileTrees.law.refl _

private theorem upMiss {H : Tree 1} {h : Fin a → Tree 1}
    (miss : ∀ i, ¬ E H (h i)) : ¬ E (up H) (node h) := by
  intro e
  rcases project e with ⟨p,_,r⟩|⟨j,k⟩
  · exact miss (p 0) (r 0)
  exact miss j (ProfileTrees.law.trans (upIn H) k)

private theorem packetCeiling {h : Fin a → Tree 1} (miss : ∀ i, ¬ E G (h i)) :
    ¬ E (up (up G)) (packet G h) := by
  apply upMiss
  intro i
  cases i using Fin.cases with
  | zero => exact StarWarm.noSmall (show G.n < (up G).n by rw [upSize]; omega)
  | succ j =>
    intro e
    exact miss j (ProfileTrees.law.trans (upIn G) e)

theorem codeCeiling (miss : ∀ i, ¬ E G (f i)) :
    ¬ E (up (up (up G))) (code a b G f) := by
  apply upMiss
  intro i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact packetCeiling (h:=front a b f) (fun j => miss _)
  exact packetCeiling (h:=rear a b f) (fun j => miss _)

#print axioms packetSize
#print axioms codeSize
#print axioms matchesAtRoot
#print axioms codeSafe
#print axioms codeOmit
#print axioms codeDepth
#print axioms codeCeiling
end TreeThree.AfterSpikeLift
end
