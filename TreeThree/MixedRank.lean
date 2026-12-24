import TreeThree.StarList

/-! Encode an arm missing the height-three tree as a middle arm
containing both nonstar extensions and missing the taller guard. -/
noncomputable section
namespace TreeThree.MixedDelay
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up)
open FullCode (full)
open GuardPair (fork forkSize forkBig)
open ArmReplay (stem stemSize stemIn stemCancel)
open StarWarm (leaves)
open StarSpare (High)
open StarTypes (One Two Large low pad)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixOrder (Both)
variable {M N T U V W L T' U' V' W' : Tree 1} {x y p q : Trio}
  {j k : Nat} {c : Tree 1 → Tree 1}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "D" => (full leaves 2)
local notation "R" => (full leaves 6)

def copies : Nat := 2^600

structure Kit (c : Tree 1 → Tree 1) : Prop where
  big : ∀ T, ¬ E D T → E D (c T)
  miss : ∀ T, ¬ E D T → ¬ E R (c T)
  mid : ∀ T, ¬ E D T → ¬ E B (c T)
  size : ∀ T, ¬ E D T → (c T).n ≤ copies*T.n
  back : ∀ T U, ¬ E D T → ¬ E D U → E (c T) (c U) → E T U

private theorem prices {d b : Nat} (hd : 2 ≤ d) (pay : StarTypes.Funded d 2 b) :
    d*(full d (2*3)).n+2 ≤ b ∧ 2*(full d 6).n+2 ≤ b ∧ 2*(bush (d+1)).n+2 ≤ b ∧
      (full d 2).n+(bush (d+1)).n+2 ≤ b := by
  have h : d*(full d 6).n+2 ≤ b := pay.1
  have a := Nat.mul_le_mul_right (full d 6).n hd
  have l : (full d 2).n ≤ (full d 6).n :=
    ProfileTrees.mono (FullCode.fullIn (by omega : 0 < d) (by decide : 2 ≤ 6))
  have s : 3*(bush (d+1)).n+3+(full d 6).n ≤ b := pay.2
  exact ⟨h,by omega⟩

theorem cap : leaves*(full leaves (2*3)).n+2 ≤ copies :=
  (prices (by decide : 2 ≤ leaves) StarTypes.actualFunds).1

theorem make : ∃ c, Kit c := by
  have hd : 3 ≤ leaves := by decide
  obtain ⟨c,g,h⟩ := FullCode.compile hd (by decide : 1 ≤ 3)
  have up (T) (e : ¬ E D T) : ¬ E (full leaves 3) T := fun s =>
    e (ProfileTrees.law.trans (FullCode.fullIn (by omega) (by decide : 2 ≤ 3)) s)
  refine ⟨c,fun T e => ?_,fun T e => (g T (up T e)).2.1,
    fun T e => (g T (up T e)).2.2.1,fun T e => ?_,fun T U a b => h T U (up T a) (up U b)⟩
  · exact ProfileTrees.law.trans (FullCode.fullIn (by omega : 0 < leaves)
      (by decide : 2 ≤ 2*3-1)) (g T (up T e)).1
  exact (g T (up T e)).2.2.2.trans (Nat.mul_le_mul_right _ cap)

theorem largeD : (A).n < (D).n :=
  FullCode.fullStrict (by decide : 0 < leaves) 1

theorem fromD (h : E D T) : E A T ∧ (A).n < T.n :=
  ⟨ProfileTrees.law.trans (FullCode.fullIn (by decide : 0 < leaves) (by decide : 1 ≤ 2)) h,
   largeD.trans_le (ProfileTrees.mono h)⟩

theorem guard (j) : E D (stem (fork R T) j) :=
  ProfileTrees.law.trans (FullCode.fullIn (by decide : 0 < leaves) (by decide : 2 ≤ 6))
    (ProfileTrees.law.trans (GuardPair.left _ _) (stemIn _ _))

theorem noUpper (a : ¬ E B T) (u : ¬ E B U) (j) :
    ¬ E B (stem (fork T U) j) := by
  induction j with
  | zero =>
    intro h
    change E B (fork T U) at h
    rcases RayShape.project h with ⟨f,inj,_⟩|⟨i,e⟩
    · have small : leaves+1 ≤ 2 := NativeChildren.finiteInjection f (fun _ _ => @inj _ _)
      exact (not_le_of_gt (by decide : 2 < leaves+1)) small
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
    · exact a e
    exact u e
  | succ j ih => exact fun e => ih (SecondLift.branchDive (by decide : 2 ≤ leaves+1) e)

theorem fee : 2*(R).n+2 ≤ copies ∧ 2*(B).n+2 ≤ copies ∧ (D).n+(B).n+2 ≤ copies :=
  (prices (by decide : 2 ≤ leaves) StarTypes.actualFunds).2

def Mark (M : Tree 1) (x : Trio) :=
  ∃ i j, i ≠ j ∧ E B (x i) ∧ E M (x j)

def Want (M : Tree 1) (x : Trio) :=
  High A x ∧ (Two B x ∨ (Large A x ∧ Mark M x))

theorem Mark.map (m : Mark M x) (e : Match x y) : Mark M y := by
  obtain ⟨i,j,ne,b,h⟩ := m
  obtain ⟨f,inj,g⟩ := e
  exact ⟨_,_,inj.ne ne,ProfileTrees.law.trans b (g i),ProfileTrees.law.trans h (g j)⟩

theorem Want.map (m : Want M x) (e : Match x y) : Want M y :=
  ⟨m.1.map e,m.2.imp (fun a => a.map e) (fun p => ⟨p.1.map e,p.2.map e⟩)⟩

theorem mixedCompare (kit : Kit c) (h : ¬ E D T) (g : ¬ E D T')
    (l : Both x ![T,U,V]) (r : Both y ![T',U',V'])
    (e : Match (pad (low R (c T) U V) j) (pad (low R (c T') U' V') k)) : Match x y := by
  obtain ⟨f,inj,s⟩ := e
  have z : f 0 = 0 := by
    obtain ⟨i,h⟩ := Finite.surjective_of_injective inj 0
    have m := s i
    rw [h] at m
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact (kit.miss T' g (ProfileTrees.law.trans (GuardPair.left R U) m)).elim
    exact (kit.miss T' g (ProfileTrees.law.trans (GuardPair.left R V)
      (ProfileTrees.law.trans (stemIn _ j) m))).elim
  have a := s 0
  rw [z] at a
  apply l.wrap r (kit.back T T' h g a)
  have i := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have t := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have w := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have v := s 1
  have q := s 2
  rcases (by omega : (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 1)) with ⟨p,u⟩|⟨p,u⟩
  · rw [p] at v
    rw [u] at q
    exact .inl ⟨GuardPair.cancel v,stemCancel q⟩
  rw [p] at v
  rw [u] at q
  exact .inr ⟨stemCancel (j:=0) (k:=k) («A»:=R) v,stemCancel (j:=j) (k:=0) («A»:=R) q⟩

#print axioms make
#print axioms fee
#print axioms mixedCompare
end TreeThree.MixedDelay
end
