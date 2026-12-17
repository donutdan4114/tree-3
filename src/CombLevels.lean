import FinalReserve
import Higman
import OneFork
namespace CombLevels
open TreeResearch FinalLines TerminalAssembly
open ControlledTriple (Triple)
open OneFork (Shape)

structure Word where
  initial : Nat
  runs : List Nat
  deriving DecidableEq

def coords (s : Word) := s.initial::s.runs
def forks (s : Word) := s.runs.length
def weight (s : Word) := 1+s.initial+s.runs.sum+2*forks s
def letters (s : Word) := ChartCore.spine s.initial s.runs
def numeric (s : Word) := CombReplay.word s.initial s.runs
noncomputable def tree (s : Word) := NativeBranches.real (NativeComb.tree (letters s))

theorem native (s t : Word) :
    E (tree s) (tree t) ↔ CombFrontier.native (numeric s) (numeric t)=true := by
  unfold E tree letters numeric; rw [NativeComb.nativeWords,ChartCore.spineWord,ChartCore.spineWord]

theorem cost (s : Word) : (tree s).n=weight s := by
  change (NativeComb.tree _).nodes.length=_
  rw [NativeComb.sizeTree,letters,ChartCore.spineWord]
  exact CombReplay.wordCost _ _

theorem forkMono {s t : Word} (e : E (tree s) (tree t)) : forks s≤forks t := by
  have h := (native s t).mp e; rw [←CombFrontier.greedy_exact] at h
  simpa [numeric,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix,forks] using CombReplay.countBound h

theorem coordOrder {s t : Word} (h : forks s=forks t) :
    E (tree s) (tree t) ↔ CombReplay.fits (coords s) (coords t) := by
  rw [native,←CombFrontier.greedy_exact]
  exact ⟨CombReplay.runsReflect h,fun cmp => CombReplay.runsGraft cmp.1 cmp.2⟩

def Represents (T : Tree 1) (s : Word) := T.n=weight s ∧ E T (tree s) ∧ E (tree s) T
def Full (T : Tree 1) := ∃ s, Represents T s
def ThreeOrMore (T : Tree 1) := ∃ s, Represents T s ∧ 3≤forks s

theorem canonical (s : Word) : Represents (tree s) s :=
  ⟨cost s,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩

def read : List Bool → Word
  | [] => ⟨0,[]⟩
  | false::xs => ⟨(read xs).initial+1,(read xs).runs⟩
  | true::xs => ⟨0,coords (read xs)⟩

theorem reconstruct (xs : List Bool) : letters (read xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [read,letters,coords,ChartCore.spine,List.replicate_succ,List.flatMap_cons] at ih ⊢ <;> exact ih

theorem allWords (T : Tree 1) : Full T ↔ ∃ xs : List Bool,
    let U := NativeBranches.real (NativeComb.tree xs)
    T.n=U.n ∧ E T U ∧ E U T := by
  constructor
  · rintro ⟨s,size,a,b⟩; exact ⟨letters s,size.trans (cost s).symm,a,b⟩
  · rintro ⟨xs,size,a,b⟩; refine ⟨read xs,?_,?_,?_⟩
    · rw [←cost]; simpa only [tree,reconstruct] using size
    · simpa only [tree,reconstruct] using a
    · simpa only [tree,reconstruct] using b

def single : Shape → Word
  | .path a => ⟨a,[]⟩
  | .fork a b => ⟨a,[b]⟩
def double (t : Triple) : Word := ⟨t.1,[t.2.1,t.2.2]⟩

theorem singleNative (s : Shape) : tree (single s)=NativeEndgame.realize s := by
  unfold tree NativeEndgame.realize
  cases s <;> simp [letters,single,ChartCore.spine,NativeEndgame.letters]

theorem doubleNative (t : Triple) : tree (double t)=two t := rfl

theorem smallFull {T : Tree 1} (h : AtMostTwo T) : ∃ s, Represents T s ∧ forks s≤2 := by
  rcases h with ⟨t,size,a,b⟩|⟨z,size,a,b⟩
  · exact ⟨double t,⟨size.trans (cost (double t)),a,b⟩,by simp [forks,double]⟩
  · refine ⟨single z,?_,by cases z <;> simp [forks,single]⟩
    exact ⟨size.trans ((congrArg Tree.n (singleNative z)).symm.trans (cost _)),
      singleNative z ▸ a,singleNative z ▸ b⟩

theorem smallMember {T : Tree 1} {s : Word} (rep : Represents T s) (h : forks s≤2) : AtMostTwo T := by
  rcases s with ⟨a,rs⟩
  cases rs with
  | nil =>
    apply Or.inr; refine ⟨.path a,?_,?_,?_⟩
    all_goals rw [←singleNative]
    exact rep.1.trans (cost _).symm
    exact rep.2.1
    exact rep.2.2
  | cons b bs =>
    cases bs with
    | nil =>
      apply Or.inr; refine ⟨.fork a b,?_,?_,?_⟩
      all_goals rw [←singleNative]
      exact rep.1.trans (cost _).symm
      exact rep.2.1
      exact rep.2.2
    | cons c cs =>
      cases cs with
      | cons => simp [forks] at h
      | nil =>
        exact Or.inl ⟨(a,b,c),rep.1.trans (cost _).symm,rep.2.1,rep.2.2⟩

theorem disjoint {T U : Tree 1} (big : ThreeOrMore T) (small : AtMostTwo U) : ¬E T U := by
  obtain ⟨s,rep,hs⟩ := big; obtain ⟨t,repr,ht⟩ := smallFull small
  intro e; have := forkMono (comp rep.2.2 (comp e repr.2.1)); omega

private theorem sparse {xs ys : List Nat}
    (cap : ∀ n∈xs, n≤2) (len : xs.length≤CombReplay.tall ys) :
    CombFrontier.native xs ys=true := by
  induction ys generalizing xs with
  | nil => cases xs with
           | nil => rfl
           | cons => simp [CombReplay.tall] at len
  | cons b ys ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [CombFrontier.native,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      by_cases pos : 2≤b
      · left; refine ⟨Nat.le_trans (cap _ (by simp)) pos,ih (fun n hn => cap n (List.mem_cons_of_mem _ hn)) ?_⟩
        simpa [CombReplay.tall,pos,Nat.add_comm] using len
      · right; exact ih cap (by simpa [CombReplay.tall,pos] using len)

theorem firstCut {T U : Tree 1} {s t : Word} {u : Nat} (a : Represents T s) (b : Represents U t)
    (fits : T.n≤u) (avoid : ¬E T U) : forks t<u := by
  apply Nat.lt_of_not_ge; intro large
  apply avoid (comp a.2.1 (comp ((native _ _).mpr ?_) b.2.2))
  apply sparse
  · have eq : numeric s=(letters s).map NativeComb.arity := (ChartCore.spineWord ..).symm
    rw [eq]; intro n hn; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn; cases v <;> decide
  · have len : (numeric s).length≤weight s := by
      have eq : numeric s=(letters s).map NativeComb.arity := (ChartCore.spineWord ..).symm
      have bound (xs : List Bool) : xs.length≤(xs.map NativeComb.arity).sum := by
        induction xs with
        | nil => simp
        | cons b xs ih => cases b <;> simp [NativeComb.arity] <;> omega
      rw [←cost]; change _≤(NativeComb.tree _).nodes.length
      rw [NativeComb.sizeTree,eq,List.length_map]; have := bound (letters s); omega
    have lim := Nat.le_trans len (Nat.le_trans (a.1 ▸ fits) large)
    simpa [numeric,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix,forks] using lim

private theorem subNative {u v : List Nat} (h : u.Sublist v) : CombFrontier.native u v=true := by
  induction h with
  | slnil => rfl
  | @cons u v b _ ih => cases u with
    | nil => rfl
    | cons a u => simp [CombFrontier.native,ih]
  | cons₂ _ _ ih => simp [CombFrontier.native,ih]

theorem subRuns {s t : Word} (h : NativeWQO.Sub (·≤·) (coords s) (coords t)) : E (tree s) (tree t) := by
  have mono {x y : List Nat} (m : NativeWQO.Sub (·≤·) x y) : (CombReplay.suffix x).Sublist (CombReplay.suffix y) := by
    induction m with
    | nil => exact .slnil
    | skip h ih =>
      apply List.Sublist.cons
      exact List.sublist_append_of_sublist_right ih
    | take le h ih =>
      apply List.Sublist.cons₂
      exact ((List.replicate_sublist_replicate 1).mpr le).append ih
  apply (native ..).mpr
  have k := subNative (mono h)
  change CombFrontier.native ([2]++numeric s) ([2]++numeric t)=true at k
  simpa only [CombFrontier.cancel] using k

def high (j : Nat) (xs : List Nat) := xs.filter (j<·)

private theorem allSum {n : Nat} {xs : List Nat} (h : n∈xs) : n≤xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases List.mem_cons.mp h with
    | inl e => simp [e]
    | inr hz => have := ih hz; simp; omega

theorem atMostTwoHigh {cut T : Tree 1} {x t : Word} {j : Nat} (a : Represents cut x)
    (b : Represents T t) (forkCap : forks x≤2) (fits : cut.n≤j) (avoid : ¬E cut T) :
    (high j (coords t)).length≤2 := by
  apply Nat.le_of_not_gt; intro many
  have thin {us vs : List Nat} (bound : ∀ n∈us, n≤j) (w : us.length≤(high j vs).length) :
      NativeWQO.Sub (·≤·) us vs := by
    induction vs generalizing us with
    | nil => cases us with
             | nil => exact .nil
             | cons => simp [high] at w
    | cons v vs ih =>
      cases us with
      | nil => exact NativeWQO.nilSub _
      | cons u us =>
        by_cases active : j<v
        · apply NativeWQO.Sub.take (Nat.le_trans (bound _ (by simp)) (Nat.le_of_lt active))
          apply ih (fun n hn => bound n (List.mem_cons_of_mem _ hn))
          simpa [high,active] using w
        · exact .skip (ih bound (by simpa [high,active] using w))
  have cap : (coords x).length≤(high j (coords t)).length := by
    change x.runs.length≤2 at forkCap
    change x.runs.length+1≤(high j (coords t)).length; omega
  apply avoid (comp a.2.1 (comp (subRuns (thin (vs:=coords t) (us:=coords x) ?_ cap)) b.2.2))
  intro n hn; have := allSum hn; have := a.1; simp [coords,weight] at *; omega

#print axioms firstCut
#print axioms atMostTwoHigh
end CombLevels
