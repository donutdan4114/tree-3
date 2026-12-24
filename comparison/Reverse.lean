import FriedmanOrderBridge
import TreeBounds.GameMaximum

/-! Give each vertex of a finite meet table its address in the rooted
tree. Reading back any address embedding gives an embedding of tables.
This direction therefore transports bad sequences to the address model. -/

noncomputable section
namespace TreeBounds.Reverse

open NativeAddresses (name nameInj lookup lookupName present)
variable {k : ℕ}

theorem common (p q : Address) : meet p q = NativeBranches.meet p q := by
  induction p generalizing q with
  | nil => rfl
  | cons i p ih =>
    cases q with
    | nil => rfl
    | cons j q => simp only [meet, NativeBranches.meet, ih]

def tag (T : TreeResearch.Tree k) (i : Fin T.n) : Point k :=
  (name T i, T.colour i)

def points (T : TreeResearch.Tree k) := (List.finRange T.n).map (tag T)

theorem labels (T : TreeResearch.Tree k) :
    (points T).map Prod.fst = (present T).nodes := by
  rw [points,List.map_map]
  rfl

def encode (T : TreeResearch.Tree k) : Tree k where
  vertices := points T
  distinct := by rw [labels]; exact (present T).distinct
  root := by rw [labels]; exact (present T).root
  parent := by
    rw [labels]
    intro p h
    obtain ⟨tail, eq⟩ := List.dropLast_prefix p
    exact (present T).prefixClosed (s:=tail) (eq.symm ▸ h)
  meet_mem := by
    rw [labels]
    intro p hp q _
    rw [common]
    obtain ⟨tail, eq⟩ := NativeBranches.meet_left p q
    exact (present T).prefixClosed (s:=tail) (eq.symm ▸ hp)

theorem mass (T : TreeResearch.Tree k) : size (encode T) = T.n := by
  simp [size,encode,points]

def vertex (T : TreeResearch.Tree k) (i : Fin T.n) : Vertex (encode T) :=
  ⟨tag T i, List.mem_map.2 ⟨i, StandardTree.memAll _, rfl⟩⟩

def index (T : TreeResearch.Tree k) (v : Vertex (encode T)) : Fin T.n :=
  lookup T v.val.1

theorem recover (T : TreeResearch.Tree k) (v : Vertex (encode T)) :
    tag T (index T v) = v.val := by
  obtain ⟨i, _, eq⟩ := List.mem_map.1 (show v.val ∈ points T from v.property)
  unfold index
  rw [←eq]
  change tag T (lookup T (name T i)) = tag T i
  rw [lookupName]

theorem meet_name (T : TreeResearch.Tree k) (i j : Fin T.n) :
    meet (name T i) (name T j) = name T (T.meet i j) := by
  rw [common]
  exact (NativeAddresses.meetAt _ _ _ (NativeAddresses.above T i)
    (NativeAddresses.above T j)).symm

theorem reflect {S T : TreeResearch.Tree k} (e : Embeds (encode S) (encode T)) :
    Nonempty (TreeResearch.Embedding S T) := by
  obtain ⟨f, colour, one, preserve⟩ := e
  let g (i : Fin S.n) := index T (f (vertex S i))
  have path (i : Fin S.n) : name T (g i) = (f (vertex S i)).val.1 :=
    congrArg Prod.fst (recover T (f (vertex S i)))
  refine ⟨⟨g, ?_, ?_, ?_⟩⟩
  · intro i j h
    apply nameInj (T:=S)
    apply (one (vertex S i) (vertex S j)).2
    rw [←path,←path,h]
  · intro i
    exact (congrArg Prod.snd (recover T (f (vertex S i)))).trans (colour (vertex S i)).symm
  · intro i j
    apply nameInj (T:=T)
    rw [←meet_name, path, path, path]
    exact (preserve (vertex S i) (vertex S j) (vertex S (S.meet i j)) (meet_name S i j)).symm

theorem history {t : ℕ} {xs : List (TreeResearch.Tree k)} (good : TreeResearch.TreeLegal t xs) :
    FitsFrom t (xs.map encode) ∧
      (xs.map encode).Pairwise (fun u v => ¬ Embeds u v) := by
  induction xs generalizing t with
  | nil => exact ⟨trivial,List.Pairwise.nil⟩
  | cons x xs ih =>
    obtain ⟨fit, separate, rest⟩ := good
    obtain ⟨future, bad⟩ := ih rest
    rw [List.map_cons,FitsFrom,List.pairwise_cons,mass]
    refine ⟨⟨fit, future⟩, ?_, bad⟩
    intro v hv e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact separate y hy (reflect e)

theorem le (k : ℕ) : FriedmanOrderBridge.TREE k ≤ TreeBounds.TREE k := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  obtain ⟨xs, good, length⟩ := (StandardTree.specification k).1
  exact (TREE_spec k).2 _ ⟨xs.map encode, history good, by rw [List.length_map, length]⟩

#print axioms le
end TreeBounds.Reverse
