import TreeBounds.GameMaximum
import FriedmanOrderBridge

/-! Transfer lower bounds from the address-based game in TreeBounds to the
indexed finite partial orders of FriedmanOrderBridge. Equality of colours
and preservation of binary meets suffice. No embedding has to fix the root. -/
noncomputable section
namespace TreeBounds.Transfer
open FriedmanOrderBridge (Rooted Emb IsInf table tableEmbedding uniqueInf)
variable {k : ℕ}

/-- Index the entries of an external tree by their positions in its list.
The list order is used only to name the vertices. -/
def enumeration (t : Tree k) : Fin (size t) ≃ Vertex t := by
  refine Equiv.ofBijective
    (fun i => ⟨t.vertices.get i, t.vertices.get_mem i⟩) ⟨?_, ?_⟩
  · intro i j eq
    exact (List.nodup_iff_injective_get.mp (List.Nodup.of_map Prod.fst t.distinct))
      (congrArg Subtype.val eq)
  · intro p
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp p.property
    exact ⟨i, Subtype.ext hi⟩

def rooted (t : Tree k) : Rooted k where
  n := size t
  colour i := (enumeration t i).val.2
  anc i j := addr (enumeration t i) <+: addr (enumeration t j)
  refl _ := List.prefix_rfl
  trans h g := h.trans g
  anti h g := (enumeration t).injective (addr_injective t
    (h.eq_of_length (Nat.le_antisymm h.length_le g.length_le)))
  root := (enumeration t).symm (t.vertexAt t.root)
  least := by
    intro i
    rw [Equiv.apply_symm_apply, Tree.addr_vertexAt]
    exact List.nil_prefix
  linear := List.prefix_or_prefix_of_prefix

/-- The external longest common prefix is the infimum for ancestry. -/
theorem meet_isInf (t : Tree k) (i j : Fin (size t)) :
    IsInf (rooted t) i j
      ((enumeration t).symm (meetVertex (enumeration t i) (enumeration t j))) := by
  simp only [IsInf, rooted, Equiv.apply_symm_apply, addr_meet]
  refine ⟨meet_prefix_left _ _, ?_, ?_⟩
  · rw [meet_comm]
    exact meet_prefix_left _ _
  · intro r il ir
    obtain ⟨u, hu⟩ := il
    obtain ⟨v, hv⟩ := ir
    rw [← hu, ← hv, meet_common]
    exact List.prefix_append _ _

/-- Any embedding of the enumerated orders induces an external meet map. -/
theorem reflect {s t : Tree k} (e : Emb (rooted s) (rooted t)) : Embeds s t := by
  let f : Vertex s → Vertex t := fun v => enumeration t (e.map ((enumeration s).symm v))
  apply (embeds_iff_meetEmbedding s t).2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b eq
    exact (enumeration s).symm.injective (e.one ((enumeration t).injective eq))
  · intro a
    have h := (e.colour ((enumeration s).symm a)).symm
    change (enumeration s ((enumeration s).symm a)).val.2 = (f a).val.2 at h
    rwa [Equiv.apply_symm_apply] at h
  · intro a b
    have u := e.preserves (meet_isInf s ((enumeration s).symm a) ((enumeration s).symm b))
    have eq := congrArg (enumeration t) (uniqueInf u (meet_isInf t _ _))
    simpa only [Equiv.apply_symm_apply, f] using eq

/-- Transfer every legal list at the same starting budget and same length. -/
theorem legal {n : ℕ} {xs : List (Tree k)} (fits : FitsFrom n xs)
    (bad : xs.Pairwise (fun a b => ¬ Embeds a b)) :
    TreeResearch.TreeLegal n (xs.map (fun t => table (rooted t))) := by
  induction xs generalizing n with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨safe, tail⟩ := List.pairwise_cons.mp bad
    refine ⟨fits.1, ?_, ih fits.2 tail⟩
    intro b hb hit
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e⟩ := (tableEmbedding (rooted a) (rooted t)).2 hit
    exact safe t ht (reflect e)

theorem le (k : ℕ) : TreeBounds.TREE k ≤ FriedmanOrderBridge.TREE k := by
  obtain ⟨xs, ⟨fit, bad⟩, len⟩ := (TREE_spec k).1
  have bound := (FriedmanOrderBridge.existsUniqueLength k).choose_spec.1
  have cap := ((FriedmanOrderBridge.maximumIff ..).mp bound).2 _ (legal fit bad)
  rwa [List.length_map, len] at cap

#print axioms reflect
#print axioms legal
#print axioms le
end TreeBounds.Transfer
end
