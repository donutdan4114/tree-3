import SortedSupply
import BinaryNative
namespace SortedFans
open NativeBranches NativeComb CompilerMarkers NativeChildren ControlledTriple BinaryBudget

def edgeTree := MarkerRank.unary leaf
def cherry := pair leaf leaf
def path3 := MarkerRank.unary edgeTree

theorem edgeSize : edgeTree.nodes.length=2 := rfl
theorem cherrySize : cherry.nodes.length=3 := rfl
theorem path3Size : path3.nodes.length=3 := rfl
theorem binaryCherry : BinaryCode cherry := binaryPair binaryLeaf binaryLeaf
theorem binaryPath : BinaryCode path3 := binaryStem 2 binaryLeaf

theorem edgeCherry : Enters edgeTree cherry := by
  apply (constructorLaw ..).mpr; left
  exact ⟨rfl,fun _ => 0,fun i j _ => Subsingleton.elim _ _,fun _ => ident _⟩
theorem edgePath : Enters edgeTree path3 :=
  enterChild _ (fun _ : Fin 1 => edgeTree) 0 (ident _)

def arms (Q : Mono) (t : Triple) (i : Fin (3+t.2.2)) :=
  if i.val<3+t.1 then Q else if i.val<3+t.2.1 then edgeTree else leaf

def member (Q : Mono) (t : Triple) := graft 0 (arms Q t)
def uniform (Q : Mono) (n : Nat) := graft 0 (fun _ : Fin n => Q)

def Ideal (Q : Mono) (S : TreeResearch.Tree 1) := ∃ n, Nonempty (TreeResearch.Embedding S (real (uniform Q n)))

theorem inside (Q : Mono) (edge : Enters edgeTree Q) (t : Triple) : Ideal Q (real (member Q t)) := by
  refine ⟨3+t.2.2,(NativeBranches.exact ..).mp ((constructorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ h => h,?_⟩))⟩
  intro i; unfold arms
  split; exact ident _
  split; exact edge; exact leafAt _

theorem downward {X Y : TreeResearch.Tree 1} (emb : TreeResearch.Embedding X Y) {Q : Mono} :
    Ideal Q Y → Ideal Q X := fun ⟨n,⟨f⟩⟩ => ⟨n,⟨f.comp emb⟩⟩

theorem containsStar (Q : Mono) (t : Triple) : Enters (marker 3 1) (member Q t) := by
  apply (constructorLaw ..).mpr; left
  exact ⟨rfl,fun i => ⟨i.val,by have := i.isLt; omega⟩,
    fun i j eq => Fin.ext (congrArg (fun z : Fin (3+t.2.2) => z.val) eq),fun _ => leafAt _⟩

theorem nonbinary (Q : Mono) (t : Triple) : ¬BinaryClassification.IsBinary (BinaryNative.top (real (member Q t))) :=
  fun b => (BinaryNative.binaryIff _).mp b (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp (containsStar ..)))

private theorem noDive {Q : Mono} (bin : BinaryCode Q) (t u : Triple) (j : Fin (3+u.2.2)) :
    ¬Enters (member Q t) (arms Q u j) := by
  intro d; have a := compose (containsStar ..) d
  unfold arms at a
  split at a; exact bin a
  split at a; exact binaryStem 1 binaryLeaf a; exact binaryLeaf a

theorem order {Q : Mono} (sz : Q.nodes.length=3) (b : BinaryCode Q) {t u : Triple}
    (st : SortedSupply.sorted t) (su : SortedSupply.sorted u)
    (emb : Nonempty (TreeResearch.Embedding (real (member Q t)) (real (member Q u)))) : below t u := by
  obtain ⟨tx,ty,tk⟩ := st
  obtain ⟨ux,uy,uk⟩ := su
  rcases (constructorLaw ..).mp ((NativeBranches.exact ..).mpr emb) with ⟨_,f,inj,cmp⟩|⟨j,d⟩
  · have total := finiteInjection f inj
    have first (i : Fin (3+t.1)) : i.val<3+t.2.2 := by have := i.isLt; omega
    have second (i : Fin (3+t.2.1)) : i.val<3+t.2.2 := by have := i.isLt; omega
    have lands3 (i : Fin (3+t.1)) : (f ⟨i.val,first i⟩).val<3+u.1 := by
      have ar := embSize (cmp ⟨i.val,first i⟩)
      simp only [arms,i.isLt,if_pos] at ar
      apply Classical.byContradiction; intro falsehood
      rw [if_neg falsehood] at ar
      split at ar <;> simp only [edgeSize,show leaf.nodes.length=1 from rfl,sz] at ar <;> omega
    have lands2 (i : Fin (3+t.2.1)) : (f ⟨i.val,second i⟩).val<3+u.2.1 := by
      have ar := embSize (cmp ⟨i.val,second i⟩)
      simp only [arms,i.isLt,if_pos] at ar
      apply Classical.byContradiction; intro falsehood
      have no3 : ¬(f ⟨i.val,second i⟩).val<3+u.1 := by omega
      rw [if_neg no3,if_neg falsehood] at ar
      split at ar <;> simp only [edgeSize,show leaf.nodes.length=1 from rfl,sz] at ar <;> omega
    have c3 := finiteInjection (fun i => (⟨(f ⟨i.val,first i⟩).val,lands3 i⟩ : Fin (3+u.1))) (by
      intro i j eq; apply Fin.ext
      have hval := congrArg Fin.val eq
      have e := inj _ _ (Fin.ext hval)
      exact congrArg (fun z : Fin (3+t.2.2) => z.val) e)
    have c2 := finiteInjection (fun i => (⟨(f ⟨i.val,second i⟩).val,lands2 i⟩ : Fin (3+u.2.1))) (by
      intro i j eq; apply Fin.ext
      have hval := congrArg Fin.val eq
      have e := inj _ _ (Fin.ext hval)
      exact congrArg (fun z : Fin (3+t.2.2) => z.val) e)
    exact ⟨by omega,by omega,by omega⟩
  · exact False.elim (noDive b t u j d)

theorem fits {Q : Mono} (sz : Q.nodes.length=3) (t : Triple) :
    (real (member Q t)).n≤SortedSupply.cost t := by
  have unit (i : Fin (3+t.2.2)) : (arms Q t i).nodes.length≤3 := by
    unfold arms; split; omega; split; decide; decide
  have count (l : List (Fin (3+t.2.2))) :
      (l.map (fun i => (arms Q t i).nodes.length)).sum≤3*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := unit i; omega
  have cap := count (List.finRange (3+t.2.2))
  simp only [List.length_finRange] at cap
  change (graft 0 (arms Q t)).nodes.length≤_
  rw [MarkerRank.sizeGraft]
  dsimp [SortedSupply.cost,SortedSupply.c,degree]; omega

private theorem transferSorted {α : Type} {t : Nat} {xs : List Triple} {R : α → α → Prop} {w : α → Nat}
    (f : Triple → α) (cost : ∀ x, SortedSupply.sorted x → w (f x)≤SortedSupply.cost x)
    (inverse : ∀ x y, SortedSupply.sorted x → SortedSupply.sorted y → R (f x) (f y) → below x y)
    (h : SortedSupply.Play t xs) (ordered : ∀ x∈xs, SortedSupply.sorted x) :
    TreeResearch.Legal R w t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    have valid := ordered x (by simp)
    refine ⟨Nat.le_trans (cost x valid) h.1,?_,ih h.2.2 (fun y hy => ordered y (List.mem_cons_of_mem _ hy))⟩
    rintro y hy cmp; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    exact h.2.1 _ hk (inverse _ _ valid (ordered _ (List.mem_cons_of_mem x hk)) cmp)

theorem funded {Q : Mono} (sz : Q.nodes.length=3) (bin : BinaryCode Q) (edge : Enters edgeTree Q)
    (t : Nat) (big : 2^999≤t) :
    ∃ xs : List (TreeResearch.Tree 1), TreeResearch.TreeLegal t xs ∧ SortedSupply.E 12 t<t+xs.length ∧
      ∀ x∈xs, Ideal Q x ∧ ¬BinaryClassification.IsBinary (BinaryNative.top x) := by
  obtain ⟨ys,play,clock,all⟩ := SortedSupply.schedule t big
  refine ⟨ys.map (fun x => real (member Q x)),transferSorted _ (fun x _ => fits sz x)
    (fun _ _ => order sz bin) play all,by simpa using clock,?_⟩
  intro y hy; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨inside Q edge x,nonbinary Q x⟩

#print axioms order
#print axioms funded
end SortedFans
