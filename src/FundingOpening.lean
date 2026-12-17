import FundingPaths
import MarkedPruning

namespace FundingOpening
open FundingShapes NativeBranches

def side (x z : Nat) : Bi := stem C x (fork C (leaf B) (stem C z (leaf C)))
def initial : List Bi :=
  [unary B (leaf B),fork C (leaf B) (leaf B),side 1 0,side 0 2,side 0 1,side 0 0]
noncomputable def pref : List (TreeResearch.Tree 2) := initial.map real

private theorem ancestorIff {S T : Bi} (e : MapAt S T [] []) {u v : Address}
    (hu : u∈S.nodes) (hv : v∈S.nodes) :
    meet (e.f u) (e.f v)=e.f u ↔ meet u v=u := by
  have hm : meet u v∈S.nodes := meetAt (T:=S) (p:=[]) v hu
  rw [←e.infimum hu hv]
  exact ⟨fun h => e.injective hm hu h,congrArg e.f⟩

/-- Necessary finite search for colour- and ancestry-preserving images of a
list of vertices. Every genuine meet embedding produces a successful branch. -/
private def consistent (u v : Address) (p : Address × Address) : Bool :=
  decide ((meet u p.1=u ↔ meet v p.2=v) ∧ (meet p.1 u=p.1 ↔ meet p.2 v=p.2))

private def search (S T : Bi) (paired : List (Address × Address)) : List Address → Bool
  | [] => true
  | u::us => T.nodes.any fun v =>
    decide (T.colour v=S.colour u) && paired.all (consistent u v) && search S T ((u,v)::paired) us

private theorem sound (S T : Bi) (e : MapAt S T [] []) (ps : List (Address × Address))
    (used : ∀ p∈ps, p.1∈S.nodes ∧ p.2=e.f p.1) (us : List Address)
    (valid : ∀ u∈us, u∈S.nodes) : search S T ps us=true := by
  induction us generalizing ps with
  | nil => rfl
  | cons u us ih =>
    have hu := valid u (by simp)
    have lab : T.colour (e.f u)=S.colour u := e.label hu
    apply List.any_eq_true.mpr
    refine ⟨e.f u,e.valid hu,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨lab,?_⟩,ih ((u,e.f u)::ps) ?_ (fun z hz => valid z (List.mem_cons_of_mem _ hz))⟩
    · intro p hp; obtain ⟨hy,eq⟩ := used p hp
      simp only [consistent,decide_eq_true_eq,eq]
      exact ⟨(ancestorIff e hu hy).symm,(ancestorIff e hy hu).symm⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|mem
      · exact ⟨hu,rfl⟩
      · exact used p mem

private def checkList : Nat → List Bi → Bool
  | _,[] => true
  | n,s::ss => decide (s.nodes.length≤n) &&
    ss.all (fun t => !(search s t [] s.nodes)) && checkList (n+1) ss

private theorem reflectPlay {xs : List Bi} (h : checkList n xs=true) :
    TreeResearch.TreeLegal n (xs.map real) := by
  induction xs generalizing n with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨⟨fit,rows⟩,tail⟩ : (s.nodes.length≤n ∧
        ∀ t∈ss, (!(search s t [] s.nodes))=true) ∧ checkList (n+1) ss=true := by
      simpa only [checkList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h
    refine ⟨fit,?_,ih tail⟩
    intro t ht emb; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨e⟩ := (NativeBranches.exact s z).mpr emb
    have yes := sound s z e [] (by simp) s.nodes (fun _ h => h)
    have no := rows z hz
    rw [yes] at no; contradiction

theorem legal : TreeResearch.TreeLegal 2 pref := reflectPlay (xs:=initial) (by decide +kernel)
theorem length : pref.length=6 := by simp [pref,initial]

private def hasB (s : Bi) := s.nodes.any (fun v => decide (s.colour v=B))

theorem containsB {T : TreeResearch.Tree 2} (h : T∈pref) : MarkedPruning.Contains B T := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  have all : initial.all hasB=true := by decide +kernel
  obtain ⟨v,hv,lab⟩ := List.any_eq_true.mp (List.all_eq_true.mp all s hs)
  refine ⟨number s v hv,?_⟩
  change s.colour (address s (number s v hv))=B
  rw [numberSpec]; exact of_decide_eq_true lab


private def badPath (s : Bi) : Bool := s.nodes.any fun u => s.nodes.any fun v =>
  decide ((u≠v ∧ s.colour u=B ∧ s.colour v=B) ∨ (meet u v≠u ∧ meet u v≠v))

/-- Each of the six prefix terms either needs two B vertices or has
a pair of incomparable vertices. This covers arbitrary marked path lengths. -/
theorem avoidsLinear {S : TreeResearch.Tree 2} (mem : S∈pref) (t : Bi)
    (one : ∀ u v, u∈t.nodes → v∈t.nodes → t.colour u=B → t.colour v=B → u=v)
    (lin : ∀ u v, u∈t.nodes → v∈t.nodes → meet u v=u ∨ meet u v=v) :
    ¬Nonempty (TreeResearch.Embedding S (real t)) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have all : initial.all badPath=true := by decide +kernel
  obtain ⟨u,hu,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all s hs)
  obtain ⟨v,hv,ob⟩ := List.any_eq_true.mp h
  intro emb; obtain ⟨e⟩ := (NativeBranches.exact s t).mpr emb
  rcases of_decide_eq_true ob with ⟨ne,ub,vb⟩|⟨nu,nv⟩
  · exact ne (e.injective hu hv (one _ _ (e.valid hu) (e.valid hv)
      ((e.label hu).trans ub) ((e.label hv).trans vb)))
  · rcases lin _ _ (e.valid hu) (e.valid hv) with left|right
    · exact nu ((ancestorIff e hu hv).mp left)
    · rw [meetComm] at right
      exact nv ((meetComm u v).trans ((ancestorIff e hv hu).mp right))

private theorem wrapBroot (t : NativeBranches.Tree 1) {v : Address} (h : v∈(wrap t).nodes)
    (lab : (wrap t).colour v=B) : v=[] := by
  cases v with
  | nil => rfl
  | cons i u =>
    simp [wrap,unary,graft,childAddresses,List.finRange,List.ofFn_succ] at h
    rcases h with ⟨_,rfl⟩
    change C=B at lab
    exact False.elim ((by decide : C≠B) lab)

private def hasProperB (s : Bi) := s.nodes.any (fun u => decide (u≠[] ∧ s.colour u=B))

theorem avoidsWrap {S : TreeResearch.Tree 2} (mem : S∈pref) (t : NativeBranches.Tree 1) :
    ¬Nonempty (TreeResearch.Embedding S (real (wrap t))) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have all : initial.all hasProperB=true := by decide +kernel
  obtain ⟨u,hu,prop⟩ := List.any_eq_true.mp (List.all_eq_true.mp all s hs)
  obtain ⟨ne,lab⟩ := of_decide_eq_true prop
  intro emb; obtain ⟨e⟩ := (NativeBranches.exact s _).mpr emb
  have atRoot : e.f u=[] := wrapBroot t (e.valid hu) ((e.label hu).trans lab)
  have anc := (ancestorIff e s.root hu).mpr (nil_meet u)
  rw [atRoot,meet_nil] at anc
  exact ne (e.injective hu s.root (atRoot.trans anc))

theorem avoidsMarked {S : TreeResearch.Tree 2} (mem : S∈pref) (a b : Nat) :
    ¬Nonempty (TreeResearch.Embedding S (real (marked a b))) :=
  avoidsLinear mem _ (FundingPaths.markedUniqueB a b) (FundingPaths.markedLinear a b)

#print axioms avoidsMarked
#print axioms legal
#print axioms avoidsWrap
end FundingOpening
