import FramePrune
import DoubleMarksWitness
namespace FramePruneMixed
open MarkedFrame MarkedSelection FramePrune DoubleMarksWitness

theorem marked (F : Frame) (pos : 0<F.marks.length) : HasRun F ∨ HasFan F := by
  classical
  cases F with
  | node r f kids =>
    cases r with
    | some i => exact Or.inl .here
    | none =>
      by_cases fan : f=.none
      · subst f
        simp only [Frame.marks,Option.toList,Fan.marks,List.nil_append] at pos
        obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
        obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp hi
        rcases marked x (List.length_pos_of_mem inside) with a|b
        · exact Or.inl (.under hx a)
        · exact Or.inr (.under hx b)
      · exact Or.inr (.here fan)
termination_by sizeOf F
decreasing_by subst F; exact Nat.lt_trans (List.sizeOf_lt_of_mem hx) (by simp_wf; omega)

theorem under {r f kids c} (mem : c∈kids) (m : Mixed c) : Mixed (.node r f kids) := by
  rcases m with a|b
  · exact Or.inl (.under mem a)
  · exact Or.inr (.under mem b)

theorem noneUnder {r cs c} (mem : c∈cs) (m : Mixed c) : Mixed (noFan r cs) := by
  cases cs with
  | nil => contradiction
  | cons a tail => cases tail with
    | nil =>
      have : c=a := by simpa using mem
      subst c; cases r with
      | none => exact m
      | some i => simp only [noFan,Option.isSome_some,if_true]; exact under (by simp) m
    | cons b xs => rw [noFan]; exact under mem m

theorem quietLinear (p : Pick) (empty : labels p=[]) : Linear p := by
  cases p with
  | node k l e r a b kids =>
    rw [labels] at empty
    obtain ⟨local_,others⟩ := List.append_eq_nil_iff.mp empty
    obtain ⟨ra,bz⟩ := List.append_eq_nil_iff.mp local_
    obtain ⟨_,az⟩ := List.append_eq_nil_iff.mp ra
    have emptyChild (c) (hc : c∈kids) : labels c=[] := by
      cases eq : labels c with
      | nil => rfl
      | cons x rest =>
        have h := List.mem_flatMap.mpr ⟨c,hc,eq ▸ List.mem_cons_self⟩
        rw [others] at h; contradiction
    rw [Linear]
    refine ⟨by cases a <;> simp_all,by cases b <;> simp_all,?_,fun c hc => quietLinear c (emptyChild c hc)⟩
    have filtered : kids.filter busy=[] := List.filter_eq_nil_iff.mpr (fun c hc => by simp [busy,emptyChild c hc])
    simp [filtered]
termination_by sizeOf p
decreasing_by subst p; exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf; omega)

theorem forked {r : Option (Fin 3)} {x y : Frame} {tail : List Frame}
    (mx : HasRun x ∨ HasFan x) (my : HasRun y ∨ HasFan y) : Mixed (noFan r (x::y::tail)) := by
  rw [noFan]
  rcases mx with xx|xx
  · rcases my with yy|yy
    · exact Or.inr (.here ⟨0,by simp⟩ ⟨1,by simp⟩ (by intro h; have := congrArg Fin.val h; contradiction) xx yy)
    · exact Or.inl (.under (by simp) yy)
  · exact Or.inl (.under (by simp) xx)

theorem linear (p : Pick) (safe : ¬Mixed (prune p)) : Linear p := by
  classical
  cases p with
  | node k l e r a b kids =>
    rw [prune] at safe
    have fanFree : fan a b=.none := by
      apply Classical.byContradiction; intro bad
      apply safe; rw [join,if_neg bad]; exact Or.inl (.here bad)
    have zero : a=none ∧ b=none := by
      cases a <;> cases b <;> simp_all [fan] <;> split at fanFree <;> contradiction
    rw [join,if_pos fanFree] at safe
    rw [Linear]
    refine ⟨zero.1,zero.2,?_,?_⟩
    · cases e : kids.filter busy with
      | nil => simp
      | cons x xs => cases xs with
        | nil => simp
        | cons y tail =>
          have markedChild (c : Pick) (m : c∈kids.filter busy) : HasRun (prune c) ∨ HasFan (prune c) := by
            apply marked
            rw [(doMarks c).length_eq]
            exact isBusy.mp (List.mem_filter.mp m).2
          have xh := markedChild x (by rw [e]; simp)
          have yh := markedChild y (by rw [e]; simp)
          exact False.elim (safe (by rw [e,List.map_cons,List.map_cons]; exact forked xh yh))
    · intro c hc
      by_cases bc : busy c=true
      · have incl : prune c∈(kids.filter busy).map prune := List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,bc⟩,rfl⟩
        exact linear c (fun m => safe (noneUnder incl m))
      · exact quietLinear c (unbusy (by cases e : busy c <;> simp_all))
termination_by sizeOf p
decreasing_by subst p; exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf; omega)

theorem mixed {p : Pick} (conflict : ¬Linear p) : Mixed (prune p) :=
  Classical.byContradiction (fun safe => conflict (linear p safe))

#print axioms mixed
end FramePruneMixed
