import TreeThree.ExtraCapUnary

/-! All positions of the first branching root, with arbitrary terminal
and unary moves before it. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper

private theorem dyeFirst {z} (h : First z) (f) : First (dye f z) := by
  rcases h with ⟨u,rfl⟩|⟨p,ps,rfl,r⟩
  · exact .inl ⟨_,dye_tip ..⟩
  rw [dye_green]
  exact .inr ⟨_,_,rfl,r.dyeRed f⟩

theorem history {b n xs ys}
    (ok : Legal Emb cost n xs) (tail : Legal Emb cost (n+xs.length+1) ys)
    (adm : ∀ z∈xs, Valid (Lang b) z ∧ First z)
    (wide : ∃ z∈xs, Wide z)
    (pure : ∀ z∈ys, Valid U z) :
    n + xs.length + 1 + ys.length ≤ Trim.bound (Lang b) n := by
  induction sz : xs.length generalizing b n xs with
  | zero =>
    have := List.eq_nil_of_length_eq_zero sz
    simp [this] at wide
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons z xs =>
      obtain ⟨v,first⟩ := adm z (.head _)
      have cheap := ok.1
      cases n with
      | zero => have := v.tree_pos; omega
      | succ n =>
        rcases first with ⟨x,rfl⟩|⟨p,ps,rfl,red⟩
        · have vx : Valid b x := by cases v with | node _ h _ => exact h
          have fee : cost x ≤ n := by simp [tip,cost] at cheap; omega
          obtain ⟨s,m,cov,_⟩ := Trim.descent vx fee
          obtain ⟨f,h⟩ := code cov
          have info (y) (my : y∈xs) :=
            And.intro (adm y (.tail _ my)).1 (ok.2.1 y my)
          apply Nat.le_trans _ (terminal (a:=.unit) m)
          have bound := ih (b:=s.1) (relegal (repaint h) ok.2.2 info)
            (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)
          apply Nat.le_trans _ (bound ?_ ?_ (by rw [List.length_map]; exact Nat.succ.inj sz))
          · omega
          · intro z mz
            obtain ⟨y,my,rfl⟩ := List.mem_map.mp mz
            exact ⟨(repaint h _ (info y my).1 (info y my).2).valid,
              dyeFirst (adm y (.tail _ my)).2 f⟩
          obtain ⟨u,mu,p,t,ps,rfl⟩ := wide
          rcases List.mem_cons.mp mu with e|l
          · cases e
          exact ⟨_,List.mem_map_of_mem l,_,_,_,dye_green ..⟩
        cases ps with
        | nil =>
          have vp : Valid (Lang b) p := by cases v with | node _ _ a => exact a _ (.head _)
          have fee : cost p ≤ n := by simp [green,cost] at cheap; omega
          have more : ∃ y∈xs, Wide y := by
            obtain ⟨u,mu,r,t,ps,rfl⟩ := wide
            rcases List.mem_cons.mp mu with e|l
            · cases e
            exact ⟨_,l,r,t,ps,rfl⟩
          have h := unary red vp fee ok.2.2
            (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)
            (fun y my => ⟨(adm y (.tail _ my)).1,ok.2.1 y my,(adm y (.tail _ my)).2⟩) more pure
          have len := Nat.succ.inj sz
          omega
        | cons t ts =>
          have h := branching v cheap
          apply Nat.le_trans _ (jump h (xs:=xs) (ys:=ys) ok.2.2
            (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail) ?_ ?_ ?_ ?_)
          · have len := Nat.succ.inj sz; omega
          · exact fun u mu z mz => separate (adm u (.tail _ mu)).2.red (pure _ mz)
          · intro u mu
            rcases List.mem_append.mp mu with m|m
            · exact ⟨(adm u (.tail _ m)).1,ok.2.1 u m⟩
            exact ⟨clearLang (pure u m) b,separate (.green (.head _) red) (pure u m)⟩
          · intro u mu
            exact separate (adm u (.tail _ mu)).2.red
              (.node (.inl rfl) Valid.unit (List.forall_mem_cons.mpr ⟨leafValid,by simp⟩))
          · intro u m
            obtain ⟨zs,rfl,g⟩ := clear (pure u m)
            exact ⟨zs,rfl,fun z mz => separate red (g _ mz)⟩

theorem self {x b} (v : Valid b x) : Emb x x := by
  induction v with
  | unit => exact .unit
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | pair _ _ a b => exact .pair a b
  | @bag _ xs _ ih => exact .bag id (fun _ _ h => h) (fun i => ih _ (xs.get_mem i))
  | @node _ _ _ _ xs _ _ _ ih sub =>
    exact .node ih id (fun _ _ h => h) (fun i => sub _ (xs.get_mem i))

private theorem ordered {b z} (g : Valid (Lang b) z) (r : Red z) :
    ∃ u, Valid (Lang b) u ∧ First u ∧ cost u = cost z ∧ Emb u z ∧ Emb z u ∧ (Wide z → Wide u) := by
  classical
  cases r with
  | tip x => exact ⟨_,g,.inl ⟨_,rfl⟩,rfl,self g,self g,id⟩
  | @green xs p m hp =>
    have all : ∀ u∈xs, Valid (Lang b) u := by cases g with | node _ _ all => exact all
    have e := List.perm_cons_erase m
    have v : Valid (Lang b) (green (p :: xs.erase p)) :=
      .node (.inl rfl) Valid.unit (fun u mu => all u (e.mem_iff.mpr mu))
    have f : Match Emb xs xs := ⟨id,fun _ _ h => h,fun i => self (all _ (xs.get_mem i))⟩
    refine ⟨_,v,.inr ⟨_,_,rfl,hp⟩,by simp only [green,cost,perm_sum e],
      Emb.node_iff.mpr (.inl ⟨rfl,.unit,Match.reorder e.symm .rfl f⟩),
      Emb.node_iff.mpr (.inl ⟨rfl,.unit,Match.reorder .rfl e.symm f⟩),?_⟩
    rintro ⟨x,y,ys,eq⟩
    cases eq
    have len := e.length_eq
    cases h : (x::y::ys).erase p with
    | nil => simp [h] at len
    | cons => exact ⟨_,_,_,rfl⟩

theorem raw {b n xs ys}
    (ok : Legal Emb cost n xs) (tail : Legal Emb cost (n+xs.length+1) ys)
    (adm : ∀ z∈xs, Valid (Lang b) z ∧ Red z)
    (wide : ∃ z∈xs, Wide z)
    (pure : ∀ z∈ys, Valid U z) :
    n + xs.length + 1 + ys.length ≤ Trim.bound (Lang b) n := by
  have orderedList {s zs} (leg : Legal Emb cost s zs) (valid : ∀ z∈zs, Valid (Lang b) z ∧ Red z) :
      ∃ ws, Legal Emb cost s ws ∧ ws.length = zs.length ∧
        (∀ u∈ws, Valid (Lang b) u ∧ First u ∧ ∃ z∈zs, Emb u z) ∧
        (∀ z∈zs, Wide z → ∃ u∈ws, Wide u) := by
    induction zs generalizing s with
    | nil => exact ⟨[],trivial,rfl,by simp⟩
    | cons z zs ih =>
      obtain ⟨u,g,h,c,d,e,f⟩ := ordered (valid z (.head _)).1 (valid z (.head _)).2
      obtain ⟨ws,l,k,a,w⟩ := ih leg.2.2 (fun t m => valid t (.tail _ m))
      refine ⟨u::ws,⟨c.le.trans leg.1,?_,l⟩,by simp [k],?_,?_⟩
      · intro t m hit
        obtain ⟨v,j,b⟩ := (a t m).2.2
        exact leg.2.1 _ j (trans e (trans hit b))
      · intro t m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨g,h,z,.head _,d⟩
        obtain ⟨q,r,y,my,b⟩ := a t m
        exact ⟨q,r,y,.tail _ my,b⟩
      intro t m wide
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,.head _,f wide⟩
      obtain ⟨v,j,b⟩ := w t m wide
      exact ⟨_,.tail _ j,b⟩
  obtain ⟨ws,l,k,a,w⟩ := orderedList ok adm
  obtain ⟨z,m,v⟩ := wide
  rw [←k] at tail ⊢
  exact history l tail (fun t j => ⟨(a t j).1,(a t j).2.1⟩) (w z m v) pure

#print axioms raw
end TreeThree.ExtraCap
