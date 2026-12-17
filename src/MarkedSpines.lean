import NativeCharts
import CombLevels

/-! Counting comparable large unary coordinates in the actual finite native chart.
A continuing chart arm at a nonunary centre has a distinct spare branch, which
realizes one fork of the cut even when its original embedding can move the root. -/
namespace MarkedSpines
open NativeCharts (Form build base WellFormed)
open NativeBranches (Enters graft constructorLaw)
open NativeComb (Mono leaf ident compose leafAt push)
open CompilerMarkers (enterChild)
open MarkerRank (unary stem)
open CombLevels (Word forks weight letters)

inductive RunChain (v : Nat) : Nat → Form → Prop
  | last {k l e kids} (large : v≤k) : RunChain v 1 (.node k l e kids)
  | skip {k l e kids n s} (child : s∈kids) (rest : RunChain v n s) :
      RunChain v n (.node k l e kids)
  | take {k l e kids n s} (large : v≤k) (child : s∈kids) (rest : RunChain v n s) :
      RunChain v (n+1) (.node k l e kids)

theorem stemMap {a b : Nat} {s t : Mono} (le : a≤b) (h : Enters s t) :
    Enters (stem a s) (stem b t) := by
  induction a generalizing b with
  | zero => exact compose h (MarkerRank.intoStem b t)
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      exact (constructorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ e => e,fun _ => ih (by omega)⟩)

theorem childBase {s : Mono} {kids : List Mono} (h : s∈kids) (l e : Nat) :
    Enters s (base l e kids) := by
  have mem : s∈NativeCharts.arms l e kids := by simp [NativeCharts.arms,h]
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  exact enterChild _ _ i (eq ▸ ident _)

theorem forkBase {s t : Mono} {kids : List Mono} (mem : t∈kids) (h : Enters s t)
    {l e : Nat} (branch : 2≤l+e+kids.length) : Enters (push true s) (base l e kids) := by
  let arms := NativeCharts.arms l e kids
  have enough : 2≤arms.length := by simpa [arms,NativeCharts.arms,Nat.add_assoc] using branch
  have ht : t∈arms := by simp [arms,NativeCharts.arms,mem]
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp ht
  let j : Fin arms.length := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : i≠j := by intro z; have := congrArg Fin.val z; dsimp [j] at this; split at this <;> simp only [Fin.val_mk] at this <;> omega
  let f (d : Fin (NativeComb.arity true)) := if d.val=0 then i else j
  apply (constructorLaw ..).mpr
  apply Or.inl
  refine ⟨rfl,f,?_,?_⟩
  · intro a b ab; apply Fin.ext
    have ha : a.val<2 := a.isLt
    have hb : b.val<2 := b.isLt
    by_cases az : a.val=0 <;> by_cases bz : b.val=0
    · omega
    · exact (ne (by simpa [f,az,bz] using ab)).elim
    · exact (ne (by simpa [f,az,bz] using ab.symm)).elim
    · omega
  · intro a
    by_cases az : a.val=0
    · simpa [NativeComb.arms,f,az,←eq] using h
    · simpa [NativeComb.arms,f,az] using leafAt (arms.get j)

private theorem unaryPush (s : Mono) : push false s=unary s := by
  apply congrArg (graft 0); funext i
  have h : i.val=0 := by have := i.isLt; change i.val<1 at this; omega
  simp [NativeComb.arms,h]

private theorem prepend (a : Nat) (rest : List Bool) :
    NativeComb.tree (List.replicate a false++rest)=stem a (NativeComb.tree rest) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [List.replicate_succ,List.cons_append,NativeComb.tree,stem,unaryPush,ih]

private theorem lastWord (a : Nat) : NativeComb.tree (letters ⟨a,[]⟩)=stem a leaf := by
  simpa [letters,ChartCore.spine] using prepend a []
private theorem moreWord (a b : Nat) (bs : List Nat) :
    NativeComb.tree (letters ⟨a,b::bs⟩)=stem a (push true (NativeComb.tree (letters ⟨b,bs⟩))) := by
  simpa [letters,ChartCore.spine,List.flatMap_cons,NativeComb.tree] using
    prepend a (true::letters ⟨b,bs⟩)

/-- Every comb of weight at most v with fewer forks than the number of long
comparable runs enters the actual chart realization. -/
theorem assemble {v n : Nat} {F : Form} (h : RunChain v n F) (wf : WellFormed F)
    (s : Word) (budget : weight s≤v) (count : forks s<n) :
    Enters (NativeComb.tree (letters s)) (build F) := by
  induction h generalizing s with
  | last large =>
    rw [build]
    obtain ⟨a,rs⟩ := s
    cases rs with
    | nil =>
      rw [lastWord]; apply stemMap _ (leafAt _)
      simp [weight,forks] at budget; omega
    | cons => simp [forks] at count
  | @skip k l e kids n child mem rest ih =>
    rw [WellFormed] at wf; rw [build]
    have target := childBase (List.mem_map_of_mem (f:=build) mem) l e
    exact compose (ih (wf.2 child mem) s budget count) (compose target (MarkerRank.intoStem k _))
  | @take k l e kids n child large mem rest ih =>
    rw [WellFormed] at wf; rw [build]
    obtain ⟨a,rs⟩ := s
    cases rs with
    | nil =>
      rw [lastWord]; apply stemMap _ (leafAt _)
      simp [weight,forks] at budget; omega
    | cons b bs =>
      rw [moreWord]
      have enough : 2≤l+e+kids.length := by
        have pos := List.length_pos_of_mem mem
        have := wf.1; omega
      have cost : weight ⟨b,bs⟩≤v := by
        simp [weight,forks] at budget ⊢; omega
      have cnt : forks ⟨b,bs⟩<n := by
        simp [forks] at count ⊢; omega
      apply stemMap _ (forkBase (List.mem_map_of_mem (f:=build) mem)
        (ih (wf.2 child mem) _ cost cnt) (by simpa using enough))
      simp [weight,forks] at budget; omega

theorem cap {v n : Nat} {F : Form} {s : Word} (h : RunChain v n F) (wf : WellFormed F)
    (budget : weight s≤v)
    (survives : ¬Nonempty (TreeResearch.Embedding (CombLevels.tree s) (NativeBranches.real (build F)))) :
    n≤forks s := by
  apply Nat.le_of_not_gt
  intro bad; exact survives ((NativeBranches.exact ..).mp (assemble h wf s budget bad))

#print axioms cap
end MarkedSpines
