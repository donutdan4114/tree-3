import TreeThree.MixOrder

/-! Reflect two distinct forms of failure to match a given triple.
One tag labels single avoiders. Another labels pairs of avoiders. -/
noncomputable section
namespace TreeThree.MixCode
open TreeResearch
open ProfileTrees (E)
open GuardPair (fork forkSize left right cancel)
open MixReplay (Safe Joined)
open MixOrder (Both orient twoMissing)
open MixPair (pack double)
open QuadPhase (Trio Match cost Play)
variable {A B I J P Q T U V W : Tree 1} {x y p q : Trio} {s t C : Nat}
variable {c : Tree 1 → Tree 1}

structure Kit (A B Q : Tree 1) (c : Tree 1 → Tree 1) (C : Nat) : Prop where
  wide : Q.n+4 ≤ C
  tag : 3 ≤ Q.n ∧ ∀ V, ¬ E (fork A V) Q
  code : ∀ T, ¬ E B T →
    3 ≤ (c T).n ∧ (c T).n ≤ C*T.n+2 ∧
    (∀ V, ¬ E (fork A V) (c T)) ∧ ¬ E Q (c T) ∧ ¬ E (c T) Q
  back : ∀ U V, ¬ E B U → ¬ E B V → E (c U) (c V) → E U V

inductive Recode (B P Q : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) : Trio → Prop
  | one {T U V} : Both x ![T,U,V] → (¬ E B T) → Recode B P Q c x ![c T,U,V]
  | two {W U V} : Both x ![W,U,V] → (¬ E P U) → (¬ E P V) →
      Recode B P Q c x ![Q,pack P U V,fork (double P) W]

theorem choose (h : ¬ Match ![B,I,J] x) :
    ∃ p, Recode B (fork I J) Q c x p := by
  by_cases all : ∀ i, E B (x i)
  · obtain ⟨_,_,_,b,u,v⟩ := twoMissing all h (left _ _) (right _ _)
    exact ⟨_,.two b u v⟩
  push_neg at all
  obtain ⟨i,miss⟩ := all
  obtain ⟨_,_,b⟩ := orient x i
  exact ⟨_,.one b miss⟩

theorem reflect (kit : Kit A B Q c C) (l : Recode B P Q c x p)
    (r : Recode B P Q c y q) (e : Joined p q) : Match x y := by
  cases l with
  | one a h =>
    cases r with
    | one b k => exact a.wrap b (kit.back _ _ h k e.1) e.2
    | two => exact ((kit.code _ h).2.2.2.2 e.1).elim
  | two a _ _ =>
    cases r with
    | one b k => exact ((kit.code _ k).2.2.2.1 e.1).elim
    | two b u v =>
      rcases e.2 with ⟨w,k⟩|⟨_,k⟩
      · exact a.wrap b (cancel k) (MixPair.reflect u v w)
      exact (MixPair.exclude u v (ProfileTrees.law.trans (left _ _) k)).elim

theorem price (kit : Kit A B Q c C) (small : P.n ≤ s) (r : Recode B P Q c x p) :
    Safe A p ∧ cost p ≤ C * max s (cost x) + 7 := by
  have wide := kit.wide
  cases r with
  | @one T U V a miss =>
    obtain ⟨lo,hi,no,_⟩ := kit.code _ miss
    refine ⟨⟨lo,no⟩,?_⟩
    have eq : cost ![c T,U,V] = (c T).n+U.n+V.n := rfl
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left C (le_max_right s (cost x))) 7)
    rw [eq,a.price,Nat.mul_add,Nat.mul_add]
    have := Nat.le_mul_of_pos_left U.n (show 0<C by omega)
    have := Nat.le_mul_of_pos_left V.n (show 0<C by omega)
    omega
  | @two W U V a _ _ =>
    refine ⟨kit.tag,?_⟩
    have eq : cost ![Q,pack P U V,fork (double P) W] =
        Q.n + (pack P U V).n + (fork (double P) W).n := rfl
    rw [eq,MixPair.packSize,forkSize,MixPair.doubleSize]
    have z := Nat.mul_le_mul_right (max s (cost x)) wide
    have pos : 0 < max s (cost x) := by have := P.nonempty; omega
    have lo := Nat.le_mul_of_pos_right Q.n pos
    rw [Nat.add_mul] at z
    have := a.price
    omega

theorem longer {ws pre tail : List Trio}
    (kit : Kit A B Q c C)
    (order : Both x ![B,I,J])
    (opt : TrioNext.Opt t TrioMore.Three (pre++x::tail))
    (ok : Play t ws) (permit : ∀ z ∈ ws, TrioMore.Three z)
    (avoid : ∀ z ∈ ws, ∀ i, ¬ E (z i) Q ∧ ∀ T, ¬ E B T → ¬ E (z i) (c T))
    (fit : C*(t+pre.length+1)+2*C+2*A.n+9 ≤ t+ws.length)
    (beats : pre.length+1 < ws.length) : False := by
  have pos : 0 < C := by have := kit.wide; omega
  have suf := opt.suffix.1
  have small : (fork I J).n ≤ t+pre.length+1 := by
    rw [forkSize]
    have := order.price
    have := suf.1
    omega
  have never : ∀ y ∈ tail, ¬ Match ![B,I,J] y :=
    fun y m h => suf.2.1 y m (TrioNext.law.trans order.1 h)
  obtain ⟨ys,legal,num,seen⟩ := MixReplay.encode
    (R:=Recode B (fork I J) Q c) suf.2.2 never
    (fun _ => choose) (fun _ _ => price kit small) (fun _ _ _ _ => reflect kit) fit
  have all : ∀ y ∈ ys, TrioMore.Three y := by
    intro y m
    obtain ⟨u,_,p,h,j,rfl⟩ := seen _ m
    exact ArmReplay.allow (c:=id) (x:=p) (i:=0) (price kit small h).1.1
  have join : Play t (ws++ys) := by
    apply DecimalExchange.join ok legal
    intro u l v r e
    obtain ⟨f,inj,m⟩ := e
    obtain ⟨j,q⟩ := Finite.surjective_of_injective inj 0
    have h := m j
    rw [q] at h
    obtain ⟨z,_,p,a,k,rfl⟩ := seen _ r
    change E (u j) (p 0) at h
    cases a with
    | one _ miss => exact (avoid _ l j).2 _ miss h
    | two => exact (avoid _ l j).1 h
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨permit,all⟩)
  rw [List.length_append,List.length_append,List.length_cons,num] at cap
  have := Nat.le_mul_of_pos_left tail.length pos
  omega


#print axioms choose
#print axioms reflect
#print axioms price
#print axioms longer
end TreeThree.MixCode
end
