import MarkedShape

/-! Equal numbers of genuine branching points force a branch-to-branch match.
The incoming unary runs compare exactly, even though an arbitrary native
embedding may move the source root. -/
namespace MarkedComparison
open MarkedShape MarkedWeights
open NativeBranches (Enters graft constructorLaw forcedDive)
open NativeComb (Mono compose ident)
open MarkerRank (stem)
open CompilerMarkers (embSize)

def core (xs : List Plan) := graft 0 (fun i : Fin xs.length => tree (xs.get i))
def Match (xs ys : List Plan) := ∃ f : Fin xs.length → Fin ys.length,
  (∀i j, f i=f j → i=j) ∧ ∀i, Enters (tree (xs.get i)) (tree (ys.get (f i)))

theorem coreEq (xs : List Plan) : core xs=tree (.node 0 xs) := (treeNode 0 xs).symm

theorem anchor {xs ys : List Plan} (size : 2≤xs.length)
    (guard : ∀j, ¬Enters (core xs) (tree (ys.get j))) (a b : Nat)
    (h : Enters (stem a (core xs)) (stem b (core ys))) : a≤b ∧ Match xs ys := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero =>
      rcases (constructorLaw ..).mp h with ⟨_,f,inj,children⟩|⟨j,dive⟩
      · exact ⟨Nat.le_refl _,f,inj,children⟩
      · exact (guard j dive).elim
    | succ a =>
      rcases (constructorLaw ..).mp h with ⟨_,f,_,children⟩|⟨j,dive⟩
      · exact (guard (f 0) (compose (MarkerRank.intoStem a _) (children 0))).elim
      · exact (guard j (compose (MarkerRank.intoStem (a+1) _) dive)).elim
  | succ b ih =>
    cases a with
    | zero =>
      obtain ⟨_,dive⟩ := forcedDive 0 0 _ (fun _ : Fin 1 => stem b (core ys)) (by omega) h
      exact ⟨Nat.zero_le _,(ih 0 dive).2⟩
    | succ a =>
      rcases (constructorLaw ..).mp h with ⟨_,_,_,children⟩|⟨_,dive⟩
      · obtain ⟨le,match_⟩ := ih a (children 0)
        exact ⟨by omega,match_⟩
      · obtain ⟨le,match_⟩ := ih (a+1) dive
        exact ⟨by omega,match_⟩

def nonleaf (c : Plan) := flag (2≤(tree c).nodes.length)

def score (K : Nat) : Plan → Nat
  | .node r cs => flag (K≤r) + flag (K≤cs.length) + flag (K≤(cs.map nonleaf).sum) +
      (cs.map (score K)).sum

theorem monotone {s t : Plan} (e : Enters (tree s) (tree t)) : mass s≤mass t :=
  branchMono _ _ e

private theorem lengthMono {xs ys : List Plan} {f : Fin xs.length → Fin ys.length}
    (inj : ∀i j,f i=f j → i=j) (children : ∀i, Enters (tree (xs.get i)) (tree (ys.get (f i)))) :
    (xs.map nonleaf).sum≤(ys.map nonleaf).sum := by
  have bound := mapBound (a:=fun i => nonleaf (xs.get i)) (b:=fun i => nonleaf (ys.get i)) inj
    (fun i => flagMono (fun h => Nat.le_trans h (embSize (children i))))
  rwa [totalGet,totalGet] at bound

theorem scoreMono (K : Nat) (s t : Plan) (rs : Regular s) (rt : Regular t)
    (same : mass s=mass t) (e : Enters (tree s) (tree t)) : score K s≤score K t := by
  cases s with
  | node a xs =>
    cases t with
    | node b ys =>
      rw [Regular] at rs rt
      have original := same
      rw [massNode,massNode] at same
      rw [treeNode,treeNode] at e
      by_cases empty : xs=[]
      · subst xs
        have ey : ys=[] := by
          by_cases z : ys.length=0
          · exact List.length_eq_zero_iff.mp z
          · have pos : 2≤ys.length := by have := rt.1; omega
            simp [flag,pos] at same; omega
        subst ys
        have cap := embSize e
        rw [MarkerRank.stemSize,MarkerRank.stemSize] at cap
        have ab : a≤b := by omega
        simp only [score,List.length_nil,List.map_nil,List.sum_nil]
        have := flagMono (P:=K≤a) (Q:=K≤b) (fun z => Nat.le_trans z ab); omega
      · have many : 2≤xs.length := by have := rs.1; have ne := List.length_pos_iff.mpr empty; omega
        have target : 2≤ys.length := by
          by_cases ey : ys=[]
          · subst ys; simp [flag,many] at same
          · have := rt.1; have ne := List.length_pos_iff.mpr ey; omega
        have balanced : (xs.map mass).sum=(ys.map mass).sum := by simpa [flag,many,target] using same
        have guard (j : Fin ys.length) : ¬Enters (core xs) (tree (ys.get j)) := by
          intro sub; rw [coreEq] at sub
          have m := monotone sub; rw [massNode] at m
          have h := NativeChildren.memberBound (List.mem_map_of_mem (f:=mass) (ys.get_mem j))
          simp only [List.get_eq_getElem] at m h; simp [flag,many] at m; omega
        obtain ⟨run,f,inj,maps⟩ := anchor many guard a b e
        have norm : ∀i, mass (xs.get i)≤mass (ys.get (f i)) := fun i => monotone (maps i)
        have sums : total (fun i => mass (xs.get i))=total (fun j => mass (ys.get j)) := by
          rwa [totalGet,totalGet]
        have eq := tight inj norm sums
        have sumScore := mapBound (a:=fun i => score K (xs.get i)) (b:=fun j => score K (ys.get j))
          inj (fun i => scoreMono K _ _ (rs.2 _ (xs.get_mem i)) (rt.2 _ (ys.get_mem (f i))) (eq i) (maps i))
        rw [totalGet,totalGet] at sumScore
        have ur := flagMono (P:=K≤a) (Q:=K≤b) (fun k => Nat.le_trans k run)
        have de := flagMono (P:=K≤xs.length) (Q:=K≤ys.length)
          (fun k => Nat.le_trans k (NativeChildren.finiteInjection f inj))
        have ed := flagMono (P:=K≤(xs.map nonleaf).sum) (Q:=K≤(ys.map nonleaf).sum)
          (fun k => Nat.le_trans k (lengthMono inj maps))
        simp only [score]; omega
termination_by sizeOf t
decreasing_by
  subst t
  have h := List.sizeOf_lt_of_mem (ys.get_mem (f i))
  simp only [List.get_eq_getElem] at h
  simp_wf; omega

#print axioms scoreMono
end MarkedComparison
