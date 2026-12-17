import NativeComb
import OneFork
import StandardMaximum
namespace NativeEndgame
open TreeResearch
open NativeBranches (real)
open NativeComb (tree)
open OneFork (Shape)

def letters : Shape → List Bool
  | .path n => List.replicate n false
  | .fork i j => List.replicate i false ++ true :: List.replicate j false
noncomputable def realize (x : Shape) := real (tree (letters x))

theorem word (x : Shape) : (letters x).map NativeComb.arity=OneFork.word x := by
  cases x <;> simp [letters,OneFork.word,CombReplay.word,CombReplay.ones,CombReplay.suffix,NativeComb.arity]

private theorem sumAppend (x y : List Nat) : (x++y).sum=x.sum+y.sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih,Nat.add_assoc]

theorem cost (x : Shape) : (realize x).n=OneFork.weight x := by
  change (tree (letters x)).nodes.length=_
  rw [NativeComb.sizeTree,word]
  cases x <;> simp [OneFork.weight,OneFork.word,CombReplay.word,CombReplay.ones,CombReplay.suffix,
    sumAppend] <;> omega

theorem order (a b : Shape) : Nonempty (Embedding (realize a) (realize b)) ↔ OneFork.rel a b := by
  rw [realize,realize,NativeComb.nativeWords,word,word,OneFork.nativeEq]

/-- This includes every renumbering of every path and one-fork shape. -/
def Represents (x : Tree 1) (a : Shape) := x.n=(realize a).n ∧
  Nonempty (Embedding x (realize a)) ∧ Nonempty (Embedding (realize a) x)
def member (x : Tree 1) := ∃ a, Represents x a

def idEmb (t : Tree q) : Embedding t t where
  f := id
  inj h := h
  label _ := rfl
  infimum _ _ := rfl

private theorem reflect {x y : Tree 1} {a b : Shape} (u : Represents x a) (v : Represents y b)
    (ab : OneFork.rel a b) : Nonempty (Embedding x y) := by
  obtain ⟨f⟩ := (order _ _).mpr ab
  obtain ⟨g⟩ := u.2.1; obtain ⟨h⟩ := v.2.2
  exact ⟨h.comp (f.comp g)⟩

private theorem classify {xs : List (Tree 1)} {s : Nat} (legal : TreeLegal s xs)
    (covered : ∀ x∈xs, member x) :
    ∃ ys, OneFork.Play s ys ∧ ys.length=xs.length ∧
      ∀ b∈ys, ∃ x∈xs, Represents x b := by
  induction xs generalizing s with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := covered x (by simp)
    obtain ⟨ys,play,len,orig⟩ := ih legal.2.2 (fun z hz => covered z (List.mem_cons_of_mem _ hz))
    refine ⟨a::ys,⟨by rw [←cost,←ha.1]; exact legal.1,?_,play⟩,by simp [len],?_⟩
    · intro b hb cmp
      obtain ⟨y,hy,rep⟩ := orig b hb
      exact legal.2.1 y hy (reflect ha rep cmp)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact ⟨x,by simp,ha⟩
      · obtain ⟨y,hy,rep⟩ := orig b mem
        exact ⟨y,List.mem_cons_of_mem _ hy,rep⟩

theorem exactEndgame (u : Nat) :
    (∃ xs : List (Tree 1), TreeLegal (u+2) xs ∧
      (∀ t∈xs, member t) ∧ u+2+xs.length=2^(u+2)) ∧
    (∀ xs : List (Tree 1), TreeLegal (u+2) xs → (∀ t∈xs, member t) →
      u+2+xs.length≤2^(u+2)) := by
  obtain ⟨⟨ys,h,len⟩,cap⟩ := OneFork.exactClock u
  constructor
  · refine ⟨ys.map realize,TreeResearch.transfer realize (fun emb => (order _ _).mp emb)
      (fun a => Nat.le_of_eq (cost a)) h,?_,by simpa using len⟩
    intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨a,rfl,⟨idEmb _⟩,⟨idEmb _⟩⟩
  · intro xs legal allowed
    obtain ⟨ys,ok,eq,_⟩ := classify legal allowed
    rw [←eq]; exact cap _ ok
#print axioms exactEndgame
end NativeEndgame
