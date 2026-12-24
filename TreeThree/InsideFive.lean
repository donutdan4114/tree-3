import TreeThree.InsideFull

noncomputable section
namespace TreeThree.InsideDepth
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open TrioNext (Opt)
open MiddleCut (Pairs)
open MiddleSingle (Single line lineCost lineOK)
open MarkedCut (mid top)
open LeastUpper (Fixed)
open Profile (Present)
variable {s r : Nat} {xs : List Trio}

def cap (n : Nat) := n+4+5+2^(1000*Trio.initial)

def covers (n : Nat) (W : Tree 1) (xs : List Trio) : Prop :=
  ∀ T, mid (n+1) T → T.n ≤ cap n → Present Match xs ![W,J (n+1),T]

theorem middle (eq : n+1 = leaves-1) (lo : 2 ≤ r)
    (opt : Opt (3*(n+4)+r) (Pairs (n+1)) xs) :
    covers n (B (n+1)) xs := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨pre,tail,rfl,p,q⟩ := PairStart.split eq (by omega) opt
  have long := enough hn lo (s:=pre.length) ⟨⟨pre,p.1,p.2.1,rfl⟩,p.2.2⟩
  intro T m fit
  unfold cap at fit
  obtain ⟨y,i,h⟩ := q.maxed.initial TrioNext.law (lineOK (by omega) m) (by rw [lineCost]; omega)
  exact ⟨y,List.mem_append_right _ i,h⟩

theorem fixed (eq : n+1 = leaves-1) (w : top (n+1) W) (lo : 2 ≤ r)
    (fee : s+(n+4) = 3*(n+4)+r+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    covers n W xs := by
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have mx := SideSteps.pairRow hk w opt (r:=r) fee
  have u := MiddleCut.bTop hk
  obtain ⟨ys,p,h,l,m⟩ := LeastUpper.fixedTransfer (t:=3*(n+4)+r) u opt.1 opt.2.1
    (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  intro T t f
  obtain ⟨y,i,a,b⟩ := middle eq lo (TrioNext.ofMaximum mx p h l) T t f
  obtain ⟨x,c,V,U,g,v,j,rfl⟩ := m _ i
  exact ⟨x,c,TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order u v j).mp a).2) g.2,
    TrioNext.law.trans g.1
    (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order u (JointWarm.mid hk) t).mp b).2)⟩

open SingleSide (label)
open UpperSteps (branch)
def uppers (k : Nat) (b : Bool) : List (Tree 1) :=
  [label k b 3,UpperSteps.edge k,branch k,up (B k),B k]

theorem five (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b, ∀ W ∈ uppers (n+1) b, covers n W (x::y::xs) := by
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have h : Trio.initial = 3*(n+4)-1 := by unfold Trio.initial; unfold leaves at eq; omega
  obtain ⟨b,d,e,f,g,z,a,c,l,u,p,t,rfl,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,_⟩ :=
    SingleSide.rows eq opt
  have sz := UpperSteps.sizes (n+1)
  have ab := SingleSide.price (n+1) b 3 (by decide)
  have A := fixed eq (SingleSide.classOf hk b).top (r:=2) le_rfl (by omega) h₁
  have C := fixed eq (SingleSide.domain hk).top (r:=3+a.length) (by omega) (by omega) h₂
  have L := fixed eq (SideSteps.branchDomain hk).top (r:=4+a.length+c.length)
    (by omega) (by omega) h₃
  have U := fixed eq (SideSteps.shallowDomain hk).top (r:=5+a.length+c.length+l.length)
    (by omega) (by omega) h₄
  rw [show Trio.initial+7+a.length+c.length+l.length+u.length =
    3*(n+4)+(6+a.length+c.length+l.length+u.length) by omega] at h₅
  have P := middle eq (by omega) h₅
  refine ⟨b,?_⟩
  intro W i T hT fit
  simp only [uppers,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨v,m,k⟩ := A T hT fit
    exact ⟨v,by simp only [List.mem_cons,List.mem_append,m,or_true,true_or],k⟩
  · obtain ⟨v,m,k⟩ := C T hT fit
    exact ⟨v,by simp only [List.mem_cons,List.mem_append,m,or_true,true_or],k⟩
  · obtain ⟨v,m,k⟩ := L T hT fit
    exact ⟨v,by simp only [List.mem_cons,List.mem_append,m,or_true,true_or],k⟩
  · obtain ⟨v,m,k⟩ := U T hT fit
    exact ⟨v,by simp only [List.mem_cons,List.mem_append,m,or_true,true_or],k⟩
  · obtain ⟨v,m,k⟩ := P T hT fit
    exact ⟨v,by simp only [List.mem_cons,List.mem_append,m,or_true,true_or],k⟩

#print axioms middle
#print axioms fixed
#print axioms five
end TreeThree.InsideDepth
end
