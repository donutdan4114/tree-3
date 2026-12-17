import TreeThree.Deficit

/-!
A pivot of sum two forces two zero coordinates in every surviving
longer word. Removing these two coordinates reflects comparison and
also detects embeddings from the lower layer after deleting a defect.
-/
namespace TreeThree.Survivor
open CombReplay (fits)
open Classes (defect)

def Enter (x y : List Nat) : Prop :=
  ∃ (pre : List Nat) (i j : Nat) (post : List Nat),
    y = pre ++ i::j::post ∧ fits x (pre ++ (i+1+j)::post)

private theorem merge {x i j : Nat} {xs ys : List Nat}
    (head : x ≤ i+1+j) (tail : fits xs ys) : Enter (x::xs) (i::j::ys) :=
  ⟨[],i,j,ys,rfl,head,tail⟩

private theorem keep {x y : Nat} {xs ys : List Nat}
    (head : x ≤ y) (tail : Enter xs ys) : Enter (x::xs) (y::ys) := by
  obtain ⟨p,i,j,q,rfl,h⟩ := tail
  exact ⟨y::p,i,j,q,rfl,head,h⟩

private theorem splitList {v : List Nat} {n : Nat} (len : v.length = n+1) :
    ∃ i w, v=i::w ∧ w.length=n := by
  cases v with
  | nil => simp at len
  | cons i w => exact ⟨i,w,rfl,Nat.succ.inj len⟩

private theorem allZero {b y : List Nat} (zero : b.sum = 0) (len : y.length = b.length) :
    fits b y := by
  induction b generalizing y with
  | nil => cases y <;> simp_all [fits]
  | cons a b ih =>
    obtain ⟨i,w,rfl,n⟩ := splitList len
    rw [List.sum_cons] at zero
    exact ⟨by omega,ih (by omega) n⟩

private theorem oneEnters {b v : List Nat} (one : b.sum = 1)
    (len : v.length = b.length+1) : Enter b v := by
  induction b generalizing v with
  | nil => simp at one
  | cons a b ih =>
    obtain ⟨i,w,rfl,n⟩ := splitList len
    rw [List.sum_cons] at one
    by_cases z : a = 0
    · exact keep (by omega) (ih (by omega) n)
    · obtain ⟨j,u,rfl,m⟩ := splitList n
      exact merge (by omega) (allZero (by omega) m)

private def lift (g : List Nat → List Nat) : List Nat → List Nat
  | [] => []
  | i::v => i::g v

/-- If b has one unit, the shifted copy in the tail of v forces one
zero. The projection omits that zero. The final two implications
distinguish which defect of the original sum-two pivot is being used. -/
private theorem projectOne {b : List Nat} (one : b.sum = 1) :
    ∃ g : List Nat → List Nat,
    (∀ v, v.length = b.length+1 → ¬fits b v.tail →
      (g v).length = b.length ∧ (g v).sum ≤ v.sum) ∧
    (∀ v w, v.length = b.length+1 → w.length = b.length+1 →
      ¬fits b v.tail → ¬fits b w.tail → fits (g v) (g w) → fits v w) ∧
    (∀ x v, x.length = b.length → v.length = b.length+1 →
      ¬fits b v.tail → fits x (g v) → Enter x v) ∧
    (∀ p x v, x.length = b.length → v.length = b.length+1 →
      ¬fits b x → ¬fits b v.tail → fits (p::(defect b x).vec) (g v) → fits (p::x) v) := by
  induction b with
  | nil => simp at one
  | cons a b ih =>
    rw [List.sum_cons] at one
    by_cases z : a = 0
    · subst a
      obtain ⟨g,size,reflect,enter,matchDef⟩ := ih (by omega)
      have drop {i : Nat} {v : List Nat} (n : v.length = b.length+1)
          (avoid : ¬fits (0::b) (i::v).tail) : ¬fits b v.tail := by
        obtain ⟨j,w,rfl,_⟩ := splitList n
        exact fun e => avoid ⟨Nat.zero_le _,e⟩
      refine ⟨lift g,?_,?_,?_,?_⟩
      · intro v hv av
        obtain ⟨i,w,rfl,n⟩ := splitList hv
        obtain ⟨l,s⟩ := size w n (drop n av)
        exact ⟨congrArg Nat.succ l,Nat.add_le_add_left s i⟩
      · intro v w hv hw av aw cmp
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        obtain ⟨j,w,rfl,m⟩ := splitList hw
        exact ⟨cmp.1,reflect _ _ n m (drop n av) (drop m aw) cmp.2⟩
      · intro x v hx hv av cmp
        obtain ⟨a,x,rfl,l⟩ := splitList hx
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        exact keep cmp.1 (enter _ _ l n (drop n av) cmp.2)
      · intro p x v hx hv ax av cmp
        obtain ⟨a,x,rfl,l⟩ := splitList hx
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        simp only [defect,Nat.not_lt_zero,if_false] at cmp
        exact ⟨cmp.1,matchDef a x v l n (fun e => ax ⟨Nat.zero_le _,e⟩) (drop n av) cmp.2⟩
    · have unit : a = 1 := by omega
      subst a
      have forced {x : List Nat} (len : x.length = b.length+1)
          (avoid : ¬fits (1::b) x) : ∃ xs, x=0::xs := by
        obtain ⟨a,x,rfl,l⟩ := splitList len
        have low : ¬1≤a := fun le => avoid ⟨le,allZero (by omega) l⟩
        exact ⟨x,by rw [show a=0 by omega]⟩
      refine ⟨lift List.tail,?_,?_,?_,?_⟩
      · intro v hv av
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        obtain ⟨w,rfl⟩ := forced n av
        simp only [List.length_cons,Nat.succ.injEq] at n
        simp [lift,n]
      · intro v w hv hw av aw cmp
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        obtain ⟨j,w,rfl,m⟩ := splitList hw
        obtain ⟨v,rfl⟩ := forced n av
        obtain ⟨w,rfl⟩ := forced m aw
        exact ⟨cmp.1,Nat.zero_le _,cmp.2⟩
      · intro x v hx hv av cmp
        obtain ⟨a,x,rfl,_⟩ := splitList hx
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        obtain ⟨v,rfl⟩ := forced n av
        exact merge (Nat.le_trans cmp.1 (by omega)) cmp.2
      · intro p x v hx hv ax av cmp
        obtain ⟨x,rfl⟩ := forced hx ax
        obtain ⟨i,v,rfl,n⟩ := splitList hv
        obtain ⟨v,rfl⟩ := forced n av
        exact ⟨cmp.1,Nat.zero_le _,cmp.2⟩

/-- The projection of a surviving higher term has the same dimension
as the defect vector of any surviving lower term. -/
theorem project {a : List Nat} (two : a.sum = 2) :
    ∃ f : List Nat → List Nat,
    (∀ y, y.length = a.length+1 → ¬Enter a y →
      (f y).length+1 = a.length ∧ (f y).sum ≤ y.sum) ∧
    (∀ y z, y.length = a.length+1 → z.length = a.length+1 → ¬Enter a y → ¬Enter a z →
      fits (f y) (f z) → fits y z) ∧
    (∀ x y, x.length = a.length → y.length = a.length+1 → ¬fits a x → ¬Enter a y →
      fits (defect a x).vec (f y) → Enter x y) := by
  induction a with
  | nil => simp at two
  | cons a b ih =>
    rw [List.sum_cons] at two
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
    · obtain ⟨g,size,reflect,enter⟩ := ih (by omega)
      have drop {i : Nat} {v : List Nat} (av : ¬Enter (0::b) (i::v)) :
          ¬Enter b v := fun e => av (keep (Nat.zero_le _) e)
      refine ⟨lift g,?_,?_,?_⟩
      · intro y hy ay
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        obtain ⟨l,s⟩ := size v n (drop ay)
        exact ⟨congrArg Nat.succ l,Nat.add_le_add_left s i⟩
      · intro y z hy hz ay az cmp
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        obtain ⟨j,w,rfl,m⟩ := splitList hz
        exact ⟨cmp.1,reflect _ _ n m (drop ay) (drop az) cmp.2⟩
      · intro x y hx hy ax ay cmp
        obtain ⟨a,x,rfl,l⟩ := splitList hx
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        simp only [defect,Nat.not_lt_zero,if_false] at cmp
        exact keep cmp.1 (enter _ _ l n (fun e => ax ⟨Nat.zero_le _,e⟩) (drop ay) cmp.2)
    · have one : b.sum = 1 := by omega
      obtain ⟨g,size,reflect,enter,matchDef⟩ := projectOne one
      have forced {i : Nat} {v : List Nat} (n : v.length = b.length+1)
          (av : ¬Enter (1::b) (i::v)) : i=0 ∧ ¬fits b v.tail := by
        constructor
        · have low : ¬1≤i := fun le => av (keep le (oneEnters one n))
          omega
        · obtain ⟨j,v,rfl,_⟩ := splitList n
          exact fun e => av (merge (by omega) e)
      refine ⟨fun y => g y.tail,?_,?_,?_⟩
      · intro y hy ay
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        obtain ⟨l,s⟩ := size v n (forced n ay).2
        exact ⟨congrArg Nat.succ l,Nat.le_trans s (Nat.le_add_left _ _)⟩
      · intro y z hy hz ay az cmp
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        obtain ⟨j,w,rfl,m⟩ := splitList hz
        obtain ⟨rfl,hv⟩ := forced n ay
        exact ⟨Nat.zero_le _,reflect _ _ n m hv (forced m az).2 cmp⟩
      · intro x y hx hy ax ay cmp
        obtain ⟨a,x,rfl,l⟩ := splitList hx
        obtain ⟨i,v,rfl,n⟩ := splitList hy
        have hv := (forced n ay).2
        by_cases small : a < 1
        · simp only [defect,if_pos small] at cmp
          exact keep (by omega) (enter _ _ l n hv cmp)
        · simp only [defect,if_neg small] at cmp
          obtain ⟨j,v,rfl,_⟩ := splitList n
          have aligned := matchDef a x (j::v) l n (fun e => ax ⟨by omega,e⟩) hv cmp
          exact merge (Nat.le_trans aligned.1 (by omega)) aligned.2
    · have zero : b.sum = 0 := by omega
      have forced {y : List Nat} (n : y.length = (2::b).length+1)
          (avoid : ¬Enter (2::b) y) : ∃ v, y=0::0::v ∧ v.length=b.length := by
        obtain ⟨i,v,rfl,m⟩ := splitList n
        obtain ⟨j,w,rfl,l⟩ := splitList m
        have low : ¬2≤i+1+j := fun le => avoid (merge le (allZero zero l))
        exact ⟨w,by rw [show i=0 by omega,show j=0 by omega],l⟩
      refine ⟨fun y => y.tail.tail,?_,?_,?_⟩
      · intro y hy ay
        obtain ⟨v,rfl,l⟩ := forced hy ay
        simp [l]
      · intro y z hy hz ay az cmp
        obtain ⟨v,rfl,_⟩ := forced hy ay
        obtain ⟨w,rfl,_⟩ := forced hz az
        exact ⟨Nat.zero_le _,Nat.zero_le _,cmp⟩
      · intro x y hx hy ax ay cmp
        obtain ⟨i,x,rfl,l⟩ := splitList hx
        obtain ⟨v,rfl,_⟩ := forced hy ay
        have small : i<2 := Nat.lt_of_not_ge (fun h => ax ⟨h,allZero zero l⟩)
        simp only [defect,if_pos small] at cmp
        exact merge (by omega) cmp

#print axioms project
end TreeThree.Survivor
