import TreeThree.SlotImage

/-! A single copy per move suffices. Each output uses the original
three arms only once, with a fixed additive cost paid by the prefix. -/
noncomputable section
namespace TreeThree.Slot
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up bushSize upSize child)
open StarWarm (A B X J graft leaves more)
open QuadPhase (Trio Match cost Play)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low pair)
open GuardPair (fork)
open TrioMore (Three)
variable {k s t n : Nat} {C F L T U V W T' U' V' W' : Tree 1}
variable {x y p q : Trio} {xs : List Trio}
open TrioNext (Opt)
open PrefixReplay (Delayed Warm)

theorem Image.price (cs : C.n ≤ n) (fs : F.n ≤ n) (a : Image k C F x p) :
    cost p ≤ cost x + (3*k+8) + n := by
  cases a with
  | @low L U V g _ =>
    change L.n+(fork (B k) U).n+(fork (B k) V).n ≤ _
    rw [GuardPair.forkSize,GuardPair.forkSize,B,bushSize,g.price]
    omega
  | whole _ =>
    change (X k).n+(X k).n+(pack F x).n ≤ _
    rw [X,upSize,A,bushSize,StarSpare.packSize]
    omega
  | @pair W U V g _ _ _ _ =>
    change (A k).n+(MixPair.pack C U V).n+(fork (B k) W).n ≤ _
    rw [MixPair.packSize,GuardPair.forkSize,A,B,bushSize,bushSize,g.price]
    omega

variable {I : Trio → Trio → Prop} {u : Trio} {P : Trio → Prop}

theorem replay (price : ∀ {x p}, I x p → cost p ≤ cost x + n)
    (back : ∀ {x p y q}, I x p → I y q → Match p q → Match x y)
    (ok : Play s xs) (has : ∀ x ∈ xs, ∃ p, I x p) (fit : s+n ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ p ∈ ys, ∃ x ∈ xs, I x p := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,h⟩ := has x List.mem_cons_self
    obtain ⟨ys,play,len,all⟩ := ih (t:=t+1) ok.2.2
      (fun z m => has z (List.mem_cons_of_mem _ m)) (by omega)
    refine ⟨p::ys,⟨?_,?_,play⟩,by rw [List.length_cons,List.length_cons,len],?_⟩
    · exact (price h).trans ((Nat.add_le_add_right ok.1 _).trans fit)
    · intro q m e
      obtain ⟨y,l,g⟩ := all q m
      exact ok.2.1 y l (back h g e)
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,l,g⟩ := all q m
    exact ⟨y,List.mem_cons_of_mem _ l,g⟩

theorem exchange (warm : Warm P)
    (choose : ∀ x, ¬ Match StarChoice.candidate x → ¬ Match u x → ∃ p, I x p)
    (price : ∀ {x p}, I x p →
      cost p ≤ cost x + (2*Trio.initial+StarDelay.cut Trio.initial))
    (legal : ∀ {x p}, I x p → Three x → Three p)
    (separate : ∀ {x p y}, I x p → P y → ¬ Match y p)
    (back : ∀ {x p y q}, I x p → I y q → Match p q → Match x y) :
    Delayed u := by
  intro pre x xs opt k h
  obtain ⟨ws,start,allowed,len,stay⟩ := warm
  have long := (StarDelay.room (by decide : 4 ≤ Trio.initial) len).2
  have avoid : ∀ y ∈ xs, ¬ Match StarChoice.candidate y := by
    intro y m e
    cases pre with
    | nil => exact opt.1.2.1 y m (TrioNext.law.trans (StarOpening.first opt).1 e)
    | cons z zs =>
      exact opt.1.2.1 y (List.mem_append_right _ (List.mem_cons_of_mem _ m))
        (TrioNext.law.trans (StarOpening.first opt).1 e)
  have has : ∀ y ∈ xs, ∃ p, I y p := by
    intro y m
    exact choose y (avoid y m)
      (fun e => opt.suffix.1.2.1 y m (TrioNext.law.trans h e))
  obtain ⟨ys,ok,size,seen⟩ := replay (t:=Trio.initial+ws.length) price back
    opt.suffix.1.2.2 has (by omega)
  have join : Play Trio.initial (ws++ys) := by
    apply DecimalExchange.join start ok
    intro y m u l
    obtain ⟨z,_,g⟩ := seen u l
    exact separate g (stay y m)
  have permit : ∀ y ∈ ys, Three y := by
    intro y m
    obtain ⟨z,l,g⟩ := seen y m
    exact legal g (opt.suffix.2.1 _ (List.mem_cons_of_mem _ l)).1
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_append,List.length_cons,size] at cap
  omega

theorem delayed (c : E (bush leaves) C) (ban : ¬ E (bush (leaves+1)) C)
    (f : E (bush (leaves+1)) F)
    (cs : C.n ≤ Trio.initial+StarDelay.cut Trio.initial)
    (fs : F.n ≤ Trio.initial+StarDelay.cut Trio.initial) :
    Delayed ![bush leaves,C,F] := by
  let k := leaves-1
  have big : 6 ≤ k := by decide
  have eq : 3*k+8 = Trio.initial := by decide
  apply exchange (I:=Image k C F) UnaryWarm.actual
  · exact fun _ a b => choose (k:=k) f a b
  · intro x p g
    have := g.price cs fs
    omega
  · exact fun g => Image.legal big c ban f g
  · exact fun g => Image.separate big c ban f g
  exact fun g => Image.reflect big c ban f g

theorem forced (c : E (bush leaves) C) (ban : ¬ E (bush (leaves+1)) C)
    (f : E (bush (leaves+1)) F)
    (small : cost ![bush leaves,C,F] ≤ Trio.initial+StarDelay.cut Trio.initial)
    (opt : Opt Trio.initial Three xs) (ok : Three x)
    (into : Match x ![bush leaves,C,F]) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) x := by
  have size : (bush leaves).n+C.n+F.n ≤ Trio.initial+StarDelay.cut Trio.initial := small
  apply (delayed c ban f (by omega) (by omega)).forced opt small ok into

theorem both (choice : C = up (bush leaves) ∨ C = StarForms.Elong leaves) :
    Delayed ![bush leaves,C,bush (leaves+2)] := by
  let k := leaves-1
  have kit := MixedWarm.kitX (by decide : 6 ≤ k)
  have mid : E (bush leaves) C ∧ ¬ E (bush (leaves+1)) C ∧ C.n = k+3 := by
    rcases choice with h|h <;> rw [h]
    · exact ⟨kit.mh,kit.bm,kit.ms⟩
    exact ⟨kit.nh,kit.bn,kit.ns⟩
  apply delayed mid.1 mid.2.1 (more (Nat.le_succ _))
  · exact mid.2.2.le.trans ((by decide : k+3 ≤ Trio.initial).trans (Nat.le_add_right _ _))
  rw [bushSize]
  exact (by decide : leaves+2+1 ≤ Trio.initial).trans (Nat.le_add_right _ _)

#print axioms Image.price
#print axioms replay
#print axioms exchange
#print axioms delayed
#print axioms forced
#print axioms both
end TreeThree.Slot
end
