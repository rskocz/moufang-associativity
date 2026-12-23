import GraphOverlap

/-! # Local rules for the degree-three graph -/
namespace MoufangAssoc.Research
open scoped Classical

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w a b c : Vertex x y}

theorem two_iff : Share 2 u v ↔
    ∃ i j, i ≠ j ∧ Edge u i ∧ Edge v i ∧ Edge u j ∧ Edge v j := by
  change 1 < (nb u ∩ nb v).card ↔ _
  rw [Finset.one_lt_card_iff]
  simp only [Finset.mem_inter,mem_nb]
  exact ⟨fun ⟨i,j,⟨p,q⟩,⟨s,t⟩,r⟩ => ⟨i,j,r,p,q,s,t⟩,
    fun ⟨i,j,r,p,q,s,t⟩ => ⟨i,j,⟨p,q⟩,⟨s,t⟩,r⟩⟩

theorem share_one (h : Edge u a) (k : Edge v a) : Share 1 u v :=
  Finset.card_pos.mpr ⟨a,Finset.mem_inter.mpr ⟨(mem_nb _ _).mpr h,(mem_nb _ _).mpr k⟩⟩

omit [Fintype Q] in
theorem edge_rev (h : Edge u v) : Edge v u := (edge_swap _ _).mp h

def Triple (u a b c : Vertex x y) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ nb u = {a,b,c}

theorem Triple.test (h : Triple u a b c) (z : Vertex x y) :
    Edge u z ↔ z = a ∨ z = b ∨ z = c := by
  rw [← mem_nb,h.2.2.2,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]

theorem triple_of (deg : ∀ U : Vertex x y, (nb U).card = 3)
    (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) (ha : Edge u a) (hb : Edge u b) (hc : Edge u c) :
    Triple u a b c := by
  refine ⟨p,q,r,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [Finset.insert_subset_iff,ha,hb,hc]
  · simp [deg,p,q,r]

theorem complete_triple (deg : ∀ U : Vertex x y, (nb U).card = 3)
    (p : a ≠ b) (ha : Edge u a) (hb : Edge u b) :
    ∃ c, Triple u a b c := by
  have small : ({a,b} : Finset _).card < (nb u).card := by
    rw [deg]; exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨c,hc,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact ⟨c,triple_of deg p (Ne.symm hn.1) (Ne.symm hn.2) ha hb ((mem_nb _ _).mp hc)⟩

theorem Triple.first (h : Triple u a b c) : Edge u a := (h.test a).mpr (.inl rfl)
theorem Triple.second (h : Triple u a b c) : Edge u b := (h.test b).mpr (.inr (.inl rfl))
theorem Triple.third (h : Triple u a b c) : Edge u c := (h.test c).mpr (.inr (.inr rfl))

theorem Triple.swap (h : Triple u a b c) : Triple u b a c :=
  ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.trans (Finset.insert_comm _ _ _)⟩

theorem Triple.hit (h : Triple u a b c) (k : Share 2 u v) :
    (Edge v a ∧ Edge v b) ∨ (Edge v a ∧ Edge v c) ∨ (Edge v b ∧ Edge v c) := by
  obtain ⟨i,j,ij,ui,vi,uj,vj⟩ := two_iff.mp k
  have := (h.test i).mp ui
  have := (h.test j).mp uj
  grind

theorem Triple.unique (p : Triple u a b c) (q : Triple v a b c) : u = v :=
  nb_inj (p.2.2.2.trans q.2.2.2.symm)

/-- A vertex with two neighbours in common with a given vertex. -/
theorem partner (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (deg : ∀ U : Vertex x y, (nb U).card = 3) (u : Vertex x y) :
    ∃ v, u ≠ v ∧ Share 2 u v := by
  obtain ⟨a,ha⟩ := obs.square_outside hp hm
  obtain ⟨f,g,hf,hg,hf1,e⟩ := edge_transitive hm (cls x y a) u
  rw [← hf1]
  exact ⟨_,fun h => distinct_inv ha (cls_eq.mp (hf h)),
    share_map f g hg e (inverse_overlap deg a)⟩

theorem no_matching (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (deg : ∀ U : Vertex x y, (nb U).card = 3) (big : 9 < Fintype.card (Vertex x y)) :
    ∃ i j k : Vertex x y, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Share 2 i j ∧ Share 2 i k := by
  by_contra h
  have uniq {i j k : Vertex x y} (a : i ≠ j) (b : i ≠ k)
      (c : Share 2 i j) (d : Share 2 i k) : j = k :=
    Classical.byContradiction fun e => h ⟨i,j,k,a,b,e,c,d⟩
  have eqv : Equivalence (Share (x := x) (y := y) 2) := by
    refine ⟨fun i => by simp [Share,deg],fun e => share_sym e,?_⟩
    intro i j k a b
    by_cases e : j = i
    · exact e ▸ b
    by_cases f : j = k
    · exact f ▸ a
    rw [uniq e f (share_sym a) b]
    simp [Share,deg]
  obtain ⟨v,ne,hv⟩ := partner obs hp hm deg (cls x y 1)
  obtain ⟨a,b,ab,pa,qa,pb,qb⟩ := two_iff.mp hv
  obtain ⟨c,hc⟩ := complete_triple deg ab pa pb
  obtain ⟨d,cd,hcd⟩ := partner obs hp hm deg c
  have hab : Share 2 a b := two_iff.mpr
    ⟨_,_,ne,edge_rev pa,edge_rev pb,edge_rev qa,edge_rev qb⟩
  have le := obs.graph_half hp hm (Share 2) eqv (inverse_overlap deg)
    (fun _ hs _ _ e => share_map _ _ (shift_inj (assoc_inv_right hs))
      (fun a b => (edge_shift hs a b).mpr) e) {a,b,c,d} (by
        intro i hi t ht
        rw [mem_nb,hc.test] at hi
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rcases hi with rfl | rfl | rfl
        · by_cases e : i = t
          · exact .inl e.symm
          exact .inr (.inl (uniq e ab ht hab))
        · by_cases e : i = t
          · exact .inr (.inl e.symm)
          exact .inl (uniq e ab.symm ht (share_sym hab))
        · by_cases e : i = t
          · exact .inr (.inr (.inl e.symm))
          exact .inr (.inr (.inr (uniq e cd ht hcd))))
  exact big.not_ge (le.trans ((Nat.mul_le_mul_left 2 Finset.card_le_four).trans (by decide)))

end MoufangAssoc.Research
