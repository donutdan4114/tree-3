import FinalCover

namespace FinalReserve
open TreeResearch FinalLines FinalCover TerminalAssembly GlobalExchange
open ControlledTriple (Triple degree below)
open OneFork (Shape)

def Alive (pre : List (Tree 1)) (T : Tree 1) := ∀ p∈pre, ¬ E p T
def Pool (pre : List (Tree 1)) (T : Tree 1) := TwoForks T ∧ Alive pre T

theorem smallerAlive {pre : List (Tree 1)} {T U : Tree 1} (a : Alive pre U) (e : E T U) : Alive pre T :=
  fun p hp q => a p hp (comp q e)

theorem genuine (t : Triple) : TwoForks (two t) :=
  ⟨t,rfl,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩

private theorem eqDegree {a b : Triple} (up : below a b) (down : degree b≤degree a) : a=b := by
  obtain ⟨h,i,j⟩ := up
  rcases a with ⟨x,y,z⟩; rcases b with ⟨p,q,r⟩
  dsimp [degree] at *
  have : x=p := by omega
  have : y=q := by omega
  have : z=r := by omega
  simp_all

private theorem fromSorted {j : Nat} {xs : List Triple}
    (fit : ∀ x∈xs, 5+degree x≤j) (nd : xs.Nodup) (desc : xs.Pairwise (fun x y => degree y≤degree x)) :
    ControlledTriple.Play 5 j xs := by
  induction xs generalizing j with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨bad,nod⟩ := List.pairwise_cons.mp nd
    obtain ⟨le,des⟩ := List.pairwise_cons.mp desc
    refine ⟨fit x (by simp),fun y hy cmp => bad y hy (eqDegree cmp (le y hy)),
      ih (fun y hy => Nat.le_trans (fit y (List.mem_cons_of_mem _ hy)) (by omega)) nod des⟩

/-- All distinct currently affordable two-fork triples can be played, in
decreasing degree. The clock and the surviving prefix are both explicit. -/
theorem countReserve (pre : List (Tree 1)) (j : Nat) (xs : List Triple) (nd : xs.Nodup)
    (fit : ∀ x∈xs, 5+degree x≤j) (ok : ∀ x∈xs, Alive pre (two x)) :
    xs.length≤peak j (Pool pre) := by
  let less (x y : Triple) := decide (degree y≤degree x)
  let ys := xs.mergeSort less
  have perm : ys.Perm xs := List.mergeSort_perm ..
  have sorted := List.sorted_mergeSort (le:=less) (fun _ _ _ u v => by simpa [less] using Nat.le_trans (of_decide_eq_true v) (of_decide_eq_true u))
    (fun x y => by simp [less]; omega) xs
  have seq := fromSorted (j:=j) (xs:=ys) (fun x h => fit _ (perm.mem_iff.mp h)) (perm.nodup_iff.mpr nd)
    (List.Pairwise.imp (fun h => of_decide_eq_true h) sorted)
  have native : TreeLegal j (ys.map two) := TreeResearch.transfer two (fun e => (TerminalAssembly.order _ _).mp e)
    (fun x => Nat.le_of_eq (TerminalAssembly.cost x)) seq
  have length := (peakSpec j (Pool pre)).2 (ys.map two) native (by
    intro T h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨genuine _,ok _ (perm.mem_iff.mp hx)⟩)
  simpa [List.length_map,perm.length_eq] using length

/-- The two remainders discarded by division are recorded in the long
coordinate, as well as four bits selecting sixteen disjoint competitors. -/
def compress (j : Nat) (l : Line) (i : Nat) :=
  let slot := j/3+16*(4*(l.a%4)+l.b%4)+i
  (⟨l.axis,l.a/4,l.b/4⟩ : Line).point slot

private theorem compressedCost {j : Nat} (big : 4096≤j) (l : Line) (a : l.a≤j) (b : l.b≤j)
    {i : Nat} (k : i<16) : 5+degree (compress j l i)≤j := by
  rcases l with ⟨ax,a,b⟩; cases ax <;> dsimp [compress,Line.point,degree] at * <;> omega

private theorem compressedBelow {j : Nat} (big : 4096≤j) (l : Line) {v i : Nat}
    (tall : j<v) (k : i<16) : below (compress j l i) (l.point v) := by
  rcases l with ⟨ax,a,b⟩; cases ax <;> dsimp [compress,Line.point,below,OrdinaryQuadrant.below] at * <;> omega

theorem compressInj {j : Nat} (big : 4096≤j) {l m : Line} {i k : Nat}
    (la : l.a≤j) (lb : l.b≤j) (ma : m.a≤j) (mb : m.b≤j) (it : i<16) (kt : k<16)
    (e : compress j l i=compress j m k) : l=m ∧ i=k := by
  rcases l with ⟨ax,a,b⟩; rcases m with ⟨bx,c,d⟩
  cases ax <;> cases bx <;> simp [compress,Line.point] at e ⊢ <;> dsimp at la lb ma mb <;> omega

def batch (j : Nat) (l : Line) := (List.range 16).map (compress j l)
def eligible (j : Nat) (ls : List Line) := ls.flatMap (batch j)

theorem batchMem {j l x} : x∈batch j l ↔ ∃ i<16, compress j l i=x := by simp [batch]

theorem eligibleCount (j : Nat) (ls : List Line) : (eligible j ls).length=16*ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (batch j l++eligible j ls).length=_
    rw [List.length_append,ih]
    simp [batch,Nat.mul_succ,Nat.add_comm]

theorem eligibleNodup {j : Nat} (big : 4096≤j) (ls : List Line) (nd : ls.Nodup)
    (bounded : ∀ l∈ls, l.a≤j ∧ l.b≤j) : (eligible j ls).Nodup := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih =>
    obtain ⟨diff,nod⟩ := List.pairwise_cons.mp nd
    obtain ⟨la,lb⟩ := bounded l (by simp)
    have rest := fun m (hm : m∈ls) => bounded m (List.mem_cons_of_mem _ hm)
    apply List.pairwise_append.mpr
    refine ⟨?_,ih nod rest,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro a b ha hb lt e
      change ((List.range 16).map _)[a]=((List.range 16).map _)[b] at e
      have ib : a<16 := by simpa [batch] using ha
      have kb : b<16 := by simpa [batch] using hb
      simp only [List.getElem_map,List.getElem_range] at e
      exact Nat.ne_of_lt lt (compressInj big la lb la lb ib kb e).2
    · intro x hx y hy eq
      obtain ⟨i,it,xi⟩ := batchMem.mp hx
      obtain ⟨m,hm,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨k,kt,yk⟩ := batchMem.mp hy
      exact diff m hm (compressInj big la lb (rest m hm).1 (rest m hm).2 it kt (xi.trans (eq.trans yk.symm))).1

noncomputable def historyLines (s : Shape) (j : Nat) (xs : List (Tree 1)) := used ((xs.map kind).map (token s j))

theorem recover {s j xs l} (inUse : l∈historyLines s j xs) :
    ∃ T∈xs, ∃ t v, kind T=.outside t ∧ locate j t=.line l v := by
  obtain ⟨v,h⟩ := usedSpec.mp inUse
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
  obtain ⟨T,hT,hkind⟩ := List.mem_map.mp hk
  cases k with
  | inside z =>
    simp only [token] at eq; split at eq <;> contradiction
  | outside t =>
    simp only [token] at eq
    split at eq <;> cases eq
    rename_i found
    exact ⟨T,hT,t,v,hkind,found⟩

/-- Every line used in the actual suffix yields sixteen disjoint, affordable
two-fork trees that were legal after the *actual* prefix before the C1 cut. -/
theorem linesFund {pre xs : List (Tree 1)} {cut : Tree 1} {s : Shape} {j : Nat}
    (big : 4096≤j) (rep : NativeEndgame.Represents cut s) (play : TreeLegal j (cut::xs))
    (allowed : StandardTree.Permit AtMostTwo xs) (live : ∀ T∈xs, Alive pre T) :
    16*(historyLines s j xs).length≤peak j (Pool pre) := by
  let ls := historyLines s j xs
  have cutSize : OneFork.weight s≤j := by rw [←NativeEndgame.cost,←rep.1]; exact play.1
  have witness (l : Line) (hl : l∈ls) :
      l.a≤j ∧ l.b≤j ∧ ∃ v, j<v ∧ Alive pre (two (l.point v)) := by
    obtain ⟨T,hT,t,v,cl,loc⟩ := recover hl
    obtain ⟨_,f,g⟩ := represents (allowed T hT)
    rw [cl] at f g
    have av : Available s (.outside t) := fun e => play.2.1 T hT (comp rep.2.1 (comp e g))
    obtain ⟨eq,la,lb,high⟩ := lineSpec loc (narrow cutSize av)
    exact ⟨la,lb,v,high,eq ▸ smallerAlive (live T hT) g⟩
  have both := fun l (hl : l∈ls) => And.intro (witness l hl).1 (witness l hl).2.1
  rw [←eligibleCount]
  apply countReserve _ _ _ (eligibleNodup big ls (usedNodup _) both)
  · intro x hx; obtain ⟨l,hl,hb⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,it,rfl⟩ := batchMem.mp hb
    exact compressedCost big l (both _ hl).1 (both _ hl).2 it
  · intro x hx; obtain ⟨l,hl,hb⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,it,rfl⟩ := batchMem.mp hb
    obtain ⟨v,tall,legal⟩ := (witness l hl).2.2
    exact smallerAlive legal ((TerminalAssembly.order _ _).mpr (compressedBelow big l tall it))

def clip (x : Triple) (k : Nat) : Triple := (min k x.1,min (k-x.1) x.2.1, k-x.1-x.2.1)

theorem clipSize (x : Triple) (k : Nat) : degree (clip x k)=k := by
  dsimp [clip,degree]; omega

theorem clipBelow {x : Triple} {k : Nat} (size : k≤degree x) : below (clip x k) x := by
  dsimp [clip,degree,below,OrdinaryQuadrant.below] at *; omega

/-- Interpolate the three actual run lengths of a later oversized native
survivor. Each affordable total weight from five through j occurs once. -/
theorem sizeFund {pre : List (Tree 1)} {T : Tree 1} {j : Nat} (big : 5≤j)
    (type : TwoForks T) (later : j<T.n) (live : Alive pre T) :
    j-4≤peak j (Pool pre) := by
  obtain ⟨t,rep⟩ := type
  let zs := (List.range (j-4)).map (clip t)
  have nd : zs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt eq
    change ((List.range (j-4)).map (clip t))[i]=((List.range (j-4)).map (clip t))[k] at eq
    have same := congrArg degree eq
    simp [clipSize] at same; omega
  have n := countReserve pre j zs nd (by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi; rw [clipSize]; omega) (by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    have size := rep.1.trans (TerminalAssembly.cost t)
    exact smallerAlive live (comp ((TerminalAssembly.order _ _).mpr (clipBelow (by omega))) rep.2.2))
  simpa [zs] using n

#print axioms linesFund
#print axioms sizeFund
end FinalReserve
