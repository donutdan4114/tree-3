import OuterReserveBudget
import CombLevels

namespace OuterReserve
open TreeResearch CombLevels FinalLines
open ControlledTriple (Triple degree below)
open SortedSupply (E)

def word (d : Nat) (x : Triple) : Word :=
  ⟨x.1,x.2.1::x.2.2::List.replicate d 0⟩

theorem width (d : Nat) (x : Triple) : forks (word d x)=d+2 := by
  simp [forks,word]

theorem size (d : Nat) (x : Triple) : weight (word d x)=2*d+5+degree x := by
  simp [weight,word,forks,degree,List.sum_replicate_nat]; omega

theorem reflect (d : Nat) {x y : Triple} (emb : FinalLines.E (tree (word d x)) (tree (word d y))) :
    below x y := by
  have h := (coordOrder ((width d x).trans (width d y).symm)).mp emb
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def codeWord (i K : Nat) (xs : List Nat) : Word := ⟨i,(K-1-i)::xs⟩

theorem code_eq (i K : Nat) (xs : List Nat) : tree (codeWord i K xs)=ChartCore.code i K xs := rfl

theorem reserve_disjoint (x : Triple) (i K : Nat) (xs : List Nat) (w : xs.length=d) :
    ¬FinalLines.E (tree (word d x)) (ChartCore.code i K xs) := by
  intro emb
  have bad := forkMono (s:=word d x) (t:=codeWord i K xs) emb
  rw [width] at bad; simp [codeWord,forks,w] at bad

theorem code_full (i K : Nat) (xs : List Nat) : Full (ChartCore.code i K xs) :=
  ⟨codeWord i K xs, canonical (codeWord i K xs)⟩

/-- A native legal reserve before every refined chart code. The inequality
is a bound on the actual next turn reached by the complete witness. -/
theorem schedule {v g d K : Nat} (big : 4096≤v) (outside : v-4≤g)
    (w : 2*d+1≤v) (labels : K≤SortedSupply.E 7 v) :
    ∃ xs : List (Tree 1), TreeLegal (v+g) xs ∧ v+2+K+2*d+2≤v+g+xs.length ∧
      ∀ T∈xs, Full T ∧ ∀ i K' ys, ys.length=d → ¬FinalLines.E T (ChartCore.code i K' ys) := by
  let c := 2*d+5
  let u := v+g-c
  have start : c+u=v+g := by dsimp [c,u]; omega
  obtain ⟨ws,legal,len⟩ := ControlledTriple.candidate c u
  let xs := ws.map (fun x => tree (word d x))
  have play : TreeLegal (c+u) xs := TreeResearch.transfer (fun x : Triple => tree (word d x)) (fun h => reflect d h)
    (fun x => Nat.le_of_eq ((cost _).trans (size d x))) legal
  rw [start] at play len
  have clock := OuterReserveBudget.clock big outside w labels
  refine ⟨xs,play,?_,?_⟩
  · simp only [xs,List.length_map]; dsimp [c,u] at len; omega
  · intro T ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨⟨_,canonical _⟩,reserve_disjoint x⟩

/-- A one-for-one replay of an arbitrary native suffix, strictly improving
the original endpoint, even for the empty suffix. The list produced here
consists entirely of actual comb trees. -/
theorem replay {v g d K : Nat} {ys : List (Tree 1)}
    (big : 4096≤v) (outside : v-4≤g) (w : 2*d+1≤v) (labels : K≤SortedSupply.E 7 v)
    (play : TreeLegal (v+1) ys) (tag : Tree 1 → Nat) (coords : Tree 1 → List Nat)
    (tags : ∀ T∈ys, tag T<K) (dim_ : ∀ T∈ys, (coords T).length=d)
    (size_ : ∀ T∈ys, (coords T).sum≤T.n)
    (sound : ∀ S∈ys, ∀ T∈ys, tag S=tag T → CombReplay.fits (coords S) (coords T) → FinalLines.E S T) :
    ∃ after : List (Tree 1), TreeLegal (v+g) after ∧ (∀ T∈after, Full T) ∧
      v+1+ys.length<v+g+after.length := by
  obtain ⟨xs,legal,paid,good⟩ := schedule big outside w labels
  let codes := ys.map (fun T => ChartCore.code (tag T) K (coords T))
  have later : TreeLegal (v+g+xs.length) codes := relax
    (ChartCore.replay tag coords K d _ play tags dim_ size_ sound) (by omega)
  refine ⟨xs++codes,DecimalExchange.join legal later ?_,?_,?_⟩
  · intro T ht U hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact (good _ ht).2 _ _ _ (dim_ _ ha)
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact (good _ h).1
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact code_full ..
  · simp [codes]; omega

#print axioms replay
end OuterReserve
