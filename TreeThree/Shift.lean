import TreeThree.Bars
import AdjacentShift

/-!
Transport homogeneous families to squarefree families via reverse stars
and bars. A vacant position just below a bar corresponds exactly to a
unit transfer from one coordinate to the previous coordinate.
-/
namespace GeneralLex.Bars
open MonomialShadow Finset
open Finset.Colex (toColex)
attribute [-instance] instDecidableEqFin
variable {k d : ℕ}

theorem gap (x : Exps (k+1)) {i : ℕ} (h : i+1 = k + degree x)
    (vacant : i ∉ bars x) : 0 < x 0 := by
  rw [split] at h
  cases k with
  | zero =>
    have z : degree (rest x) = 0 := deg_zero.mpr (fun i => i.elim0)
    omega
  | succ k =>
    have ne : i ≠ k + degree (rest x) := by
      intro e
      apply vacant
      rw [bars,e]
      exact mem_insert_self ..
    omega

theorem same_rest {x y : Exps (k+1)} (e : rest x = rest y) :
    bars x = bars y := by
  cases k with
  | zero => rfl
  | succ => rw [bars,bars,e]

theorem next_move (x : Exps (k+1)) {i : ℕ} (hit : i+1 ∈ bars x) (free : i ∉ bars x) :
    ∃ a b : Fin (k+1), a < b ∧ 0 < x b ∧
      bars (move x b a) = insert i ((bars x).erase (i+1)) := by
  induction k with
  | zero => simp [bars] at hit
  | succ k ih =>
    rw [bars] at hit free
    have free' : i ∉ bars (rest x) := fun h => free (mem_insert_of_mem h)
    rcases mem_insert.mp hit with eq | mem
    · have pos := gap (rest x) eq free'
      let j := (0 : Fin (k+1)).succ
      refine ⟨0,j,Fin.succ_pos _,pos,?_⟩
      let y := move x j 0
      have first : y 0 = x 0 + 1 := by simp [y,move,j]
      have dy : degree y = degree x := deg_move x (Fin.succ_pos _) pos
      rw [split y,split x,first] at dy
      have inner : rest (rest y) = rest (rest x) := by
        funext t; simp only [rest,y,move,j,Fin.succ_inj,Fin.succ_ne_zero,ite_false,Nat.sub_zero,Nat.add_zero]
      change bars y = _
      rw [bars,bars,same_rest inner,show k + degree (rest y) = i by omega,
        ← eq,erase_insert (by rw [eq]; exact fresh (rest x))]
    · obtain ⟨a,b,lt,p,low⟩ := ih (rest x) mem free'
      refine ⟨a.succ,b.succ,Fin.succ_lt_succ_iff.mpr lt,p,?_⟩
      have hm : rest (move x b.succ a.succ) = move (rest x) b a := by
        funext j; simp [rest,move]
      have ne := (bound _ _ mem).ne
      rw [bars,bars,hm,deg_move (rest x) lt p,low,erase_insert_of_ne ne.symm]
      exact insert_comm ..

def bits (x : Exps (k+1)) (h : degree x = d) : Finset (Fin (k+d)) :=
  (bars x).attachFin (by rw [← h]; exact bound x)

theorem project (x : Exps (k+1)) (h : degree x = d) :
    (bits x h).map Fin.valEmbedding = bars x := map_valEmbedding_attachFin _

theorem project_mem (s : Finset (Fin d)) (i : Fin d) :
    i.val ∈ s.map Fin.valEmbedding ↔ i ∈ s := mem_map' Fin.valEmbedding

theorem bit_mem {x : Exps (k+1)} {h : degree x = d} {i : Fin (k+d)} :
    i ∈ bits x h ↔ i.val ∈ bars x := mem_attachFin _

theorem bits_inj {x y : Exps (k+1)} {h : degree x = d} {g : degree y = d}
    (eq : bits x h = bits y g) : x = y := by
  have e : bars x = bars y := by rw [← project x h,← project y g,eq]
  exact List.ofFn_inj.mp (le_antisymm (reverse (g.trans h.symm) (by rw [e]))
    (reverse (h.trans g.symm) (by rw [e])))

noncomputable def family (F : Family (k+1)) (hom : Homogeneous d F) :
    FourShadow.Family (k+d) :=
  F.attach.image (fun x => bits x.val (hom _ x.property))

theorem family_mem {F : Family (k+1)} (hom : Homogeneous d F) {s} :
    s ∈ family F hom ↔ ∃ x, ∃ h : x ∈ F, bits x (hom x h) = s := by
  classical
  simp only [family,mem_image,mem_attach,true_and]
  exact ⟨fun ⟨x,e⟩ => ⟨x,x.property,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

theorem family_card (F : Family (k+1)) (hom : Homogeneous d F) :
    (family F hom).card = F.card := by
  classical
  rw [family,card_image_of_injOn,card_attach]
  exact fun _ _ _ _ e => Subtype.ext (bits_inj e)

theorem family_rank (F : Family (k+1)) (hom : Homogeneous d F) :
    (family F hom : Set (Finset (Fin (k+d)))).Sized k := by
  intro s hs
  obtain ⟨x,hx,rfl⟩ := (family_mem hom).mp hs
  rw [bits,card_attachFin,card]

theorem shifted {F : Family (k+1)} (h : Homogeneous d F) (stable : Stable F) :
    FourShadow.Shifted (family F h) := by
  classical
  apply AdjacentShift.complete
  intro s hs j hj i next vacant
  obtain ⟨x,hx,rfl⟩ := (family_mem h).mp hs
  have hit := bit_mem.mp hj
  rw [← next] at hit
  obtain ⟨a,b,lt,p,e⟩ := next_move x hit (mt bit_mem.mpr vacant)
  refine (family_mem h).mpr ⟨_,stable x hx a b lt p,?_⟩
  apply map_injective Fin.valEmbedding
  rw [map_insert,map_erase,project,project,e]
  change insert i.val ((bars x).erase (i.val+1)) = insert i.val ((bars x).erase j.val)
  rw [next]

theorem colex_map {s t : Finset (Fin d)} (h : toColex s ≤ toColex t) :
    toColex (s.map Fin.valEmbedding) ≤ toColex (t.map Fin.valEmbedding) := by
  intro i hi ni
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨b,hb,nb,ab⟩ := h ha (mt (project_mem _ _).mpr ni)
  exact ⟨b.val,(project_mem _ _).mpr hb,mt (project_mem _ _).mp nb,ab⟩

theorem family_colex (F : Family (k+1)) (t : Top d F) : Colex.IsInitSeg (family F t.1) k := by
  refine ⟨family_rank F t.1,?_⟩
  intro s u hs hu
  obtain ⟨x,hx,rfl⟩ := (family_mem t.1).mp hs
  obtain ⟨y,deg,e⟩ := decode (d:=d) (u.map Fin.valEmbedding) (by rw [card_map,hu.2]) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact i.isLt)
  have cmp := colex_map hu.1.le
  rw [project,← e] at cmp
  have lex := reverse (deg.trans (t.1 x hx).symm) cmp
  refine (family_mem t.1).mpr ⟨y,t.2 x hx y deg lex,?_⟩
  apply map_injective Fin.valEmbedding
  rw [project,e]

#print axioms shifted
#print axioms family_colex
end GeneralLex.Bars
