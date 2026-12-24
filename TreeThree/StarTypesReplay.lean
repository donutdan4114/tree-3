import TreeThree.StarTypes
import TreeThree.StarWarm

/-! Pay for a linear code with descending copies in the three classes.
The preliminary play covers the whole first group. -/
noncomputable section
namespace TreeThree.StarTypes
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixPair (pack)
open GuardPair (fork forkSize forkBig)
open ArmReplay (stem stemSize)
open FullCode (full)
variable {C D : Tree 1} {x y p q : Trio}
variable {d n i j k b s t : Nat} {c : Tree 1 → Tree 1} {xs ws : List Trio}

private theorem threeMap (ok : Three x) (e : Match x y) : Three y := by
  obtain ⟨f,inj,h⟩ := e
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact (ok i).trans (ProfileTrees.mono (h i))

theorem Recode.eligible (r : Recode d n c x p) (hd : 3 ≤ d) (ok : Three x) : Three p := by
  cases r with
  | low a _ =>
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact threeMap ok a.1 0
    · exact forkBig _ _
    exact forkBig _ _
  | plain _ => exact fun _ => forkBig _ _
  | @pair W U V _ _ _ =>
    have h : 3 ≤ (bush d).n := by rw [bushSize]; omega
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact h.trans (packLarge (n:=n) hd (c U) (c V)).le
    exact forkBig _ _

theorem padThree (h : Three p) (j) : Three (pad p j) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact h 0
  · exact h 1
  change 3 ≤ (stem (p 2) j).n
  rw [stemSize]
  exact (h 2).trans (Nat.le_add_right _ _)

def Funded (d n b : Nat) := factor d n ≤ b ∧ 3*(bush (d+1)).n+3+(full d (2*(n+1))).n ≤ b

theorem Funded.pos (f : Funded d n b) : 0 < b := by have := f.2; omega

theorem Recode.bound (r : Recode d n c x p) (kit : Kit d n c) (f : Funded d n b) :
    cost p ≤ b*cost x + b := by
  have small := f.2
  have lead := Nat.le_mul_of_pos_left (cost x) f.pos
  cases r with
  | @low L U V a m =>
    change L.n+(fork (bush (d+1)) U).n+(fork (bush (d+1)) V).n ≤ _
    rw [forkSize,forkSize]
    have := a.price
    omega
  | plain m =>
    rw [StarTypes.plain,GuardPrefix.price]
    rw [bushSize] at small ⊢
    omega
  | @pair W U V a u v =>
    have lo := Nat.le_mul_of_pos_left W.n f.pos
    have hu := (kit.code U u).2.2.trans (Nat.mul_le_mul_right U.n f.1)
    have hv := (kit.code V v).2.2.trans (Nat.mul_le_mul_right V.n f.1)
    change (bush d).n+(pack (full d (2*(n+1))) (c U) (c V)).n+(fork (bush (d+1)) W).n ≤ _
    rw [a.price,MixPair.packSize,forkSize,Nat.mul_add b,Nat.mul_add b,bushSize,bushSize]
    rw [bushSize] at small
    omega

def copies (p : Trio) : Nat → List Trio
  | 0 => []
  | j+1 => pad p j :: copies p j

theorem length (p k) : (copies p k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.length_cons,ih]

theorem member (m : y ∈ copies p k) : ∃ j < k, y = pad p j := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [copies,List.mem_cons] at m
    rcases m with e|m
    · exact ⟨k,by omega,e⟩
    obtain ⟨j,w,e⟩ := ih m
    exact ⟨j,by omega,e⟩

theorem play (small : cost p ≤ b*s+b)
    (fit : b*s+2*b ≤ t) (le : k ≤ b) : Play t (copies p k) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    rw [copies]
    refine ⟨?_,?_,ih (by omega) (by omega)⟩
    · rw [price]
      omega
    intro y m e
    obtain ⟨j,h,rfl⟩ := member m
    have bound := TrioNext.mono e
    rw [price,price] at bound
    omega

theorem replay (a : E C (full d (n+1))) (g : E D (full d (n+1)) ∨ E D (bush (d+1)))
    (kit : Kit d n c) (f : Funded d n b) (ok : Play s xs)
    (miss : ∀ x ∈ xs, ¬ Match ![bush d,C,D] x) (fit : b*s+2*b ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = b*xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ p, Recode d n c x p ∧ ∃ j, y = pad p j := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,h⟩ := choose (c:=c) a g (miss x List.mem_cons_self)
    have small := (h.bound kit f).trans (Nat.add_le_add_right (Nat.mul_le_mul_left b ok.1) b)
    have first := play small fit le_rfl
    obtain ⟨ys,after,len,seen⟩ := ih (t:=t+(copies p b).length) ok.2.2
      (fun u m => miss u (List.mem_cons_of_mem _ m)) (by rw [length,Nat.mul_succ]; omega)
    refine ⟨_,DecimalExchange.join first after ?_,?_,?_⟩
    · intro u m v n e
      obtain ⟨j,_,rfl⟩ := member m
      obtain ⟨y,l,q,r,k,rfl⟩ := seen v n
      exact ok.2.1 y l (h.reflect kit r e)
    · rw [List.length_append,length,len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    intro y m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨j,_,e⟩ := member l
      exact ⟨x,List.mem_cons_self,p,h,j,e⟩
    obtain ⟨u,h,w⟩ := seen _ r
    exact ⟨u,List.mem_cons_of_mem _ h,w⟩

theorem excludeAt {pre : List Trio} (hd : 3 ≤ d) (a : E C (full d (n+1))) (g : E D (full d (n+1)) ∨ E D (bush (d+1)))
    (f : Funded d n b) (start : Play t ws) (allowed : ∀ y ∈ ws, Three y)
    (many : b*(t+pre.length+1)+2*b ≤ t+ws.length) (long : pre.length+1 < ws.length)
    (stay : ∀ y ∈ ws, Warm (bush d) (bush (d+1)) y)
    (opt : TrioNext.Opt t Three (pre++x::xs)) : ¬ Match x ![bush d,C,D] := by
  intro h
  obtain ⟨c,kit⟩ := kitExists (n:=n) hd
  have avoid : ∀ y ∈ xs, ¬ Match ![bush d,C,D] y :=
    fun y m e => opt.suffix.1.2.1 y m (TrioNext.law.trans h e)
  obtain ⟨ys,ok,len,seen⟩ := replay a g kit f opt.suffix.1.2.2 avoid many
  have join : Play t (ws++ys) := by
    apply DecimalExchange.join start ok
    intro y m u l e
    obtain ⟨z,_,p,r,j,rfl⟩ := seen u l
    exact r.separate kit j ((stay y m).map e)
  have permit : ∀ y ∈ ys, Three y := by
    intro y m
    obtain ⟨z,l,p,r,j,rfl⟩ := seen y m
    exact padThree (r.eligible hd (opt.suffix.2.1 _ (List.mem_cons_of_mem _ l)).1) j
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_append,List.length_cons,len] at cap
  have := Nat.le_mul_of_pos_left xs.length f.pos
  omega

theorem exclude (hd : 3 ≤ d) (a : E C (full d 2)) (g : E D (full d 2) ∨ E D (bush (d+1)))
    (f : Funded d 2 b) (start : Play t ws) (allowed : ∀ y ∈ ws, Three y)
    (many : b*(t+1)+2*b ≤ t+ws.length) (long : 1 < ws.length)
    (stay : ∀ y ∈ ws, Warm (bush d) (bush (d+1)) y)
    (opt : TrioNext.Opt t Three (x::xs)) : ¬ Match x ![bush d,C,D] := by
  have raise : E (full d 2) (full d (2+1)) := FullCode.fullIn (by omega) (by decide)
  apply excludeAt (pre:=[]) hd (ProfileTrees.law.trans a raise)
    (g.imp_left fun h => ProfileTrees.law.trans h raise) f start allowed many long stay opt

open StarWarm (leaves)

set_option exponentiation.threshold 1000

theorem actualFunds : Funded leaves 2 (2^600) := by
  have steps (d : Nat) :
      (full d 6).n = 1+d*(1+d*(1+d*(1+d*(1+d*(1+d*1))))) := by
    rw [FullCode.fullSize,FullCode.fullSize,FullCode.fullSize,FullCode.fullSize,
      FullCode.fullSize,FullCode.fullSize,full,RayShape.tipSize]
  rw [Funded,factor,show 2*(2+1) = 6 by rfl,steps,bushSize]
  decide

theorem actual (a : E C (full leaves 2)) (g : E D (full leaves 2) ∨ E D (bush (leaves+1)))
    (opt : TrioNext.Opt Trio.initial Three (x::xs)) : ¬ Match x ![bush leaves,C,D] := by
  obtain ⟨ws,start,allowed,length,stay⟩ := StarWarm.actual
  have enough : 2^1000 ≤ ws.length :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1000 ≤ 1000*Trio.initial)).trans length
  apply exclude (by decide : 3 ≤ leaves) a g actualFunds start allowed _ _
    (fun y m => ⟨(stay y m).1,(stay y m).2.2⟩) opt
  · exact le_trans (by decide : 2^600*(Trio.initial+1)+2*2^600 ≤ 2^1000)
      (enough.trans (Nat.le_add_left _ _))
  exact lt_of_lt_of_le (by decide : 1 < 2^1000) enough

theorem actualFull (a : E C (full leaves 2))
    (g : E D (full leaves 2) ∨ E D (bush (leaves+1)))
    (size : cost ![bush leaves,C,D] = Trio.initial)
    (opt : TrioNext.Opt Trio.initial Three (x::xs)) : ¬ Match ![bush leaves,C,D] x := by
  intro h
  exact actual a g opt (TagTail.reverseMatch h
    (le_antisymm (TrioNext.mono h) (opt.1.1.trans size.ge)))

#print axioms Recode.eligible
#print axioms Recode.bound
#print axioms play
#print axioms replay
#print axioms excludeAt
#print axioms exclude
#print axioms actualFunds
#print axioms actual
#print axioms actualFull
end TreeThree.StarTypes
end
