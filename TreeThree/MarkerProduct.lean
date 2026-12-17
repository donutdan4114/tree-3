import TreeThree.Marker
import TreeThree.Cascade

/-! A product of two bad histories protected by a marker. Each block
restarts its second history at the new, larger turn. -/
namespace TreeThree.MarkerProduct
open NativeBranches NativeComb TreeResearch Marker
open Amplify (series)

def mass (X : Mono) := X.nodes.length
abbrev Good := Legal Enters mass

theorem physical {k : Nat} {xs : List Mono} :
    TreeLegal k (xs.map real) ↔ Good k xs := by
  induction xs generalizing k with
  | nil => exact Iff.rfl
  | cons X xs ih =>
    constructor
    · intro h
      exact ⟨h.1,fun y hy e => h.2.1 _ (List.mem_map_of_mem hy) ((NativeBranches.exact ..).mp e),
        ih.mp h.2.2⟩
    · intro h
      refine ⟨h.1,?_,ih.mpr h.2.2⟩
      intro T ht e
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
      exact h.2.1 _ hy ((NativeBranches.exact ..).mpr e)

def Safe (ms : List Mono) (T : Mono) :=
  ∀ Y, (∀ X ∈ ms, ¬Enters Y X) → ¬Enters (flag Y) T

def Marked (ms : List Mono) (T : Mono) :=
  ∀ X xs, ms=X::xs → Enters (flag X) T

def Plan (ms : List Mono) (a : Nat) (g : Nat → Nat) :=
  ∀ t, a ≤ t → ∃ xs, Good t xs ∧ xs.length=g t ∧
    ∀ T ∈ xs, Safe ms T ∧ Marked ms T

theorem safeTwo {X A B : Mono} {ms : List Mono} (a : Safe ms A) (b : Safe ms B) :
    Safe (X::ms) (two X A B) ∧ Marked (X::ms) (two X A B) := by
  constructor
  · intro Y h
    have ok : ∀ Z∈ms, ¬Enters Y Z := fun _ hZ => h _ (.tail _ hZ)
    exact avoidTwo (h _ (.head _)) (a Y ok) (b Y ok)
  · rintro Y ys e
    cases e
    exact inTwo X A B

private theorem block {X A : Mono} {ms ys : List Mono} {s t : Nat}
    (apart : ∀ Z∈ms, ¬Enters X Z) (fit : mass X + mass A + 6 ≤ s)
    (a : Safe ms A) (b : ∀ Y∈ys, Safe ms Y) (h : Good t ys) :
    Good (s+t) (ys.map (two X A)) := by
  induction ys generalizing t with
  | nil => trivial
  | cons y ys ih =>
    refine ⟨?_,?_,?_⟩
    · change (two X A y).nodes.length ≤ _
      rw [sizeTwo]
      have hy := h.1
      unfold mass at fit hy
      omega
    · intro T ht e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact h.2.1 _ hz (Marker.reflect (a X apart) (b z (.tail _ hz) X apart) e).2
    · rw [Nat.add_assoc]
      exact ih (fun _ hz => b _ (.tail _ hz)) h.2.2

private theorem combine {X : Mono} {ms heads : List Mono} {n k a : Nat} {g : Nat → Nat}
    (fit : mass X ≤ n) (apart : ∀ Z∈ms, ¬Enters X Z)
    (plan : Plan ms a g) (pos : ∀ t, a ≤ t → 1 ≤ g t)
    (good : Good k heads) (safe : ∀ A∈heads, Safe ms A) (l : Nat) (hl : a ≤ l) :
    ∃ xs, Good (n+k+6+l) xs ∧ xs.length = series g heads.length l ∧
      ∀ T ∈ xs, ∃ A∈heads, ∃ B, Safe ms B ∧ T = two X A B := by
  induction heads generalizing k l with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons A heads ih =>
    obtain ⟨ys,ok,len,meta⟩ := plan l hl
    have plus := pos l hl
    have hA := safe A (.head _)
    have tail : ∀ C∈heads, Safe ms C := fun C hc => safe C (.tail _ hc)
    obtain ⟨zs,hz,lz,form⟩ := ih good.2.2 tail (l+g l-1) (by omega)
    have size := good.1
    have first := block (s:=n+k+6) apart (by omega : mass X + mass A + 6 ≤ n+k+6) hA
      (fun Y hY => (meta Y hY).1) ok
    refine ⟨ys.map (two X A) ++ zs,DecimalExchange.join first ?_ ?_,?_,?_⟩
    · rw [List.length_map,len,show n+k+6+l+g l=n+(k+1)+6+(l+g l-1) by omega]
      exact hz
    · intro U hu V hv cmp
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨C,hc,B,hb,rfl⟩ := form _ hv
      exact good.2.1 C hc (Marker.reflect (tail C hc X apart) (hb X apart) cmp).1
    · rw [List.length_append,List.length_map,len,lz,List.length_cons,series]
    · intro U hu
      rcases List.mem_append.mp hu with h|h
      · obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp h
        exact ⟨A,.head _,Y,(meta _ hy).1,rfl⟩
      · obtain ⟨C,hc,B,hb,rfl⟩ := form _ h
        exact ⟨C,.tail _ hc,B,hb,rfl⟩

theorem product {X : Mono} {ms : List Mono} {n a : Nat} {g : Nat → Nat}
    (fit : mass X ≤ n) (apart : ∀ Z∈ms, ¬Enters X Z)
    (plan : Plan ms a g) (pos : ∀ t, a ≤ t → 1 ≤ g t)
    (k l : Nat) (hk : a ≤ k) (hl : a ≤ l) :
    ∃ xs, Good (n+k+6+l) xs ∧ xs.length = series g (g k) l ∧
      ∀ T ∈ xs, Safe (X::ms) T ∧ Marked (X::ms) T := by
  obtain ⟨heads,h,len,meta⟩ := plan k hk
  obtain ⟨xs,ok,lx,info⟩ := combine fit apart plan pos h (fun A ha => (meta A ha).1) l hl
  refine ⟨xs,ok,by rwa [len] at lx,?_⟩
  intro T ht
  obtain ⟨A,ha,B,hb,rfl⟩ := info T ht
  exact safeTwo (meta A ha).1 hb

theorem plain (t : Nat) :
    ∃ xs, Good t xs ∧ xs.length=Cascade.close t-t ∧ ∀ X∈xs, ∀ Y, ¬Enters (flag Y) X := by
  obtain ⟨ws,ok,_,len⟩ := Layers.blocks 0 (Layers.top t+1) t
  refine ⟨ws.map Amplify.data,physical.mp ?_,?_,?_⟩
  · rw [List.map_map]
    exact ok
  · rw [List.length_map]
    unfold Cascade.close
    omega
  · intro X hx Y
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact noComb Y w

theorem fallback {X : Mono} (ms : List Mono) {n : Nat} (fit : mass X ≤ n) (t : Nat) :
    ∃ xs, Good (n+5+t) xs ∧ xs.length=Cascade.close t-t ∧
      ∀ T ∈ xs, Safe (X::ms) T ∧ Marked (X::ms) T := by
  obtain ⟨ys,ok,len,avoid⟩ := plain t
  refine ⟨ys.map (one X),?_,by rwa [List.length_map],?_⟩
  · clear len
    induction ys generalizing t with
    | nil => trivial
    | cons y ys ih =>
      refine ⟨?_,?_,?_⟩
      · change (one X y).nodes.length ≤ _
        rw [sizeOne]
        have := ok.1
        unfold mass at this fit
        omega
      · intro T ht cmp
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
        exact ok.2.1 _ hz (oneReflect (avoid z (.tail _ hz) X) cmp)
      · rw [Nat.add_assoc]
        exact ih (t+1) ok.2.2 (fun _ h => avoid _ (.tail _ h))
  · intro T ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    refine ⟨fun Y h => avoidOne (h X (.head _)) (avoid y hy Y),?_⟩
    rintro Z zs e
    cases e
    exact inOne X y

#print axioms product
#print axioms fallback
end TreeThree.MarkerProduct
