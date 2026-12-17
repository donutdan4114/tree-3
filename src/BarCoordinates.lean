import LexDegree
import FourShadow
import Mathlib.Data.Finset.Sort

namespace BarCoordinates
open Finset MonomialShadow LexDegree
open Finset.Colex (toColex)
attribute [-instance] instDecidableEqFin

@[ext] structure Bars (d : ℕ) where
  a : Fin (d+3)
  b : Fin (d+3)
  c : Fin (d+3)
  ab : a<b
  bc : b<c

def Bars.set (s : Bars d) : Finset (Fin (d+3)) := {s.a,s.b,s.c}

theorem mem_set {s : Bars d} {i : Fin (d+3)} :
    i∈s.set ↔ i=s.a ∨ i=s.b ∨ i=s.c := by simp [Bars.set]

theorem set_card (s : Bars d) : s.set.card=3 := by
  simp [Bars.set,s.ab.ne,s.bc.ne,(s.ab.trans s.bc).ne]

noncomputable def ofSet (s : Finset (Fin (d+3))) (h : s.card=3) : Bars d where
  a := s.orderEmbOfFin h 0
  b := s.orderEmbOfFin h 1
  c := s.orderEmbOfFin h 2
  ab := (s.orderEmbOfFin h).strictMono (by decide)
  bc := (s.orderEmbOfFin h).strictMono (by decide)

theorem ofSet_set (s : Finset (Fin (d+3))) (h : s.card=3) : (ofSet s h).set=s := by
  apply eq_of_subset_of_card_le _ (by rw [set_card,h])
  intro i hi
  rcases mem_set.mp hi with rfl|rfl|rfl <;> exact s.orderEmbOfFin_mem h _

def encode (x : Exps 4) (h : degree x=d) : Bars d where
  a := ⟨x 3,by unfold degree at h; omega⟩
  b := ⟨x 3+1+x 2,by unfold degree at h; omega⟩
  c := ⟨x 3+1+x 2+1+x 1,by unfold degree at h; omega⟩
  ab := by change x 3<x 3+1+x 2; omega
  bc := by change x 3+1+x 2<x 3+1+x 2+1+x 1; omega

def decode (s : Bars d) : Exps 4 :=
  fun i => if i=0 then d+2-s.c.val else if i=1 then s.c.val-s.b.val-1
    else if i=2 then s.b.val-s.a.val-1 else s.a.val

@[simp] theorem decode0 (s : Bars d) : decode s 0 = d+2-s.c.val := rfl
@[simp] theorem decode1 (s : Bars d) : decode s 1 = s.c.val-s.b.val-1 := rfl
@[simp] theorem decode2 (s : Bars d) : decode s 2 = s.b.val-s.a.val-1 := rfl
@[simp] theorem decode3 (s : Bars d) : decode s 3 = s.a.val := rfl

theorem degree_decode (s : Bars d) : degree (decode s)=d := by
  have ab := s.ab; have bc := s.bc; have hc := s.c.isLt
  simp [degree]; omega

theorem decode_encode (x : Exps 4) (h : degree x=d) : decode (encode x h)=x := by
  funext i; rcases fin4 i with rfl|rfl|rfl|rfl <;> simp [encode] <;> unfold degree at h <;> omega

theorem encode_decode (s : Bars d) : encode (decode s) (degree_decode s)=s := by
  have ab := s.ab; have bc := s.bc; have hc := s.c.isLt
  apply Bars.ext <;> apply Fin.ext <;> simp [encode] <;> omega

/-- Lexicographically greater monomials are earlier in colex on reversed
stars-and-bars coordinates. -/
theorem decode_colex {s t : Bars d} (h : toColex s.set≤toColex t.set) :
    leLex (decode t) (decode s) := by
  classical
  have sab := s.ab; have sbc := s.bc; have tab := t.ab; have tbc := t.bc
  have sc := s.c.isLt; have tc := t.c.isLt
  have pre {k} (ks : k∈s.set) (kt : k∉t.set) :
      ∃ z, (z=t.a ∨ z=t.b ∨ z=t.c) ∧ ¬(z=s.a ∨ z=s.b ∨ z=s.c) ∧ k≤z := by
    obtain ⟨z,zt,zs,cmp⟩ := h ks kt
    exact ⟨z,mem_set.mp zt,fun sz => zs (mem_set.mpr sz),cmp⟩
  have cc : s.c≤t.c := by
    by_contra! lt
    have kt : s.c∉t.set := by rw [mem_set]; omega
    obtain ⟨z,hz,_,le⟩ := pre (mem_set.mpr (Or.inr (Or.inr rfl))) kt
    omega
  have bb (eq : s.c=t.c) : s.b≤t.b := by
    by_contra! lt
    have kt : s.b∉t.set := by rw [mem_set]; omega
    obtain ⟨z,hz,ns,le⟩ := pre (mem_set.mpr (Or.inr (Or.inl rfl))) kt
    omega
  have aa (eq : s.c=t.c) (eb : s.b=t.b) : s.a≤t.a := by
    by_contra! lt
    have kt : s.a∉t.set := by rw [mem_set]; omega
    obtain ⟨z,hz,ns,le⟩ := pre (mem_set.mpr (Or.inl rfl)) kt
    omega
  simp [leLex]
  rcases cc.lt_or_eq with less|eq
  · omega
  rcases (bb eq).lt_or_eq with less|eb
  · omega
  have := aa eq eb; omega

/-- Encode every monomial of an entire homogeneous level family. -/
noncomputable def family (F : Family 4) (hom : Homogeneous d F) : FourShadow.Family (d+3) :=
  F.attach.image (fun x => (encode x.val (hom _ x.property)).set)

theorem family_mem {F : Family 4} (hom : Homogeneous d F) {s} :
    s∈family F hom ↔ ∃ x, ∃ h : x∈F, (encode x (hom x h)).set=s := by
  classical
  simp only [family,mem_image,mem_attach,true_and]
  exact ⟨fun ⟨x,e⟩ => ⟨x,x.property,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

theorem set_inj {s t : Bars d} (h : s.set=t.set) : s=t := by
  have sa := s.ab; have sb := s.bc; have ta := t.ab; have tb := t.bc
  have eq {x} : (x=s.a ∨ x=s.b ∨ x=s.c) ↔ (x=t.a ∨ x=t.b ∨ x=t.c) := by
    rw [←mem_set,←mem_set,h]
  have ha := eq.mp (Or.inl (rfl : s.a=s.a))
  have hc := eq.mp (Or.inr (Or.inr (rfl : s.c=s.c)))
  have hb := eq.mp (Or.inr (Or.inl (rfl : s.b=s.b)))
  apply Bars.ext <;> omega

theorem family_card (F : Family 4) (hom : Homogeneous d F) : (family F hom).card=F.card := by
  classical
  rw [family,card_image_of_injOn,card_attach]
  intro x hx y hy e
  exact Subtype.ext ((decode_encode _ (hom _ x.property)).symm.trans
    ((congrArg decode (set_inj e)).trans (decode_encode _ (hom _ y.property))))

theorem family_rank (F : Family 4) (hom : Homogeneous d F) :
    (family F hom : Set (Finset (Fin (d+3)))).Sized 3 := by
  intro s hs; obtain ⟨x,hx,rfl⟩ := (family_mem hom).mp hs; exact set_card _

theorem family_colex (L : Family 4) (top : Top d L) : Colex.IsInitSeg (family L top.1) 3 := by
  refine ⟨family_rank L top.1,?_⟩
  intro s t hs h
  obtain ⟨x,hx,rfl⟩ := (family_mem top.1).mp hs
  let b := ofSet t h.2
  have sb : b.set=t := ofSet_set _ _
  have cmp := decode_colex (s:=b) (t:=encode x (top.1 x hx)) (by rw [sb]; exact h.1.le)
  rw [decode_encode] at cmp
  have good := top.2 x hx (decode b) (degree_decode b) cmp
  exact (family_mem top.1).mpr ⟨decode b,good,(congrArg Bars.set (encode_decode b)).trans sb⟩

#print axioms family_card
#print axioms family_colex
end BarCoordinates
