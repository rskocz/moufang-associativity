import QuarticCount

/-! # Consequences of the even count in degree four -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

theorem common3 (a : Share 3 u v) (b : Share 3 u w) (size : (nb u).card = 4) :
    ∃ z, Edge u z ∧ Edge v z ∧ Edge w z := by
  have le := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_left (s₁ := nb u) (s₂ := nb v))
    (Finset.inter_subset_left (s₁ := nb u) (s₂ := nb w)))
  have h := Finset.card_union_add_card_inter (nb u ∩ nb v) (nb u ∩ nb w)
  unfold Share at *
  obtain ⟨z,hz⟩ := Finset.card_pos.mp
    (show 0 < ((nb u ∩ nb v) ∩ (nb u ∩ nb w)).card by omega)
  simp only [Finset.mem_inter,mem_nb] at hz
  exact ⟨z,hz.1.1,hz.1.2,hz.2.2⟩

omit [Fintype Q] in
theorem mate_on (m : Mate u v) (h : Edge u z) : ∃ t, Mate u t ∧ Edge t z := by
  obtain ⟨w,hw⟩ := m
  by_cases k : Edge v z
  · exact ⟨v,hw.mate,k⟩
  exact ⟨w,hw.turn.mate,(hw z).mpr (fun p => k (p.mp h))⟩

omit [Fintype Q] in
theorem opposite_on (m : Mate u v) (h : Edge u z) (k : Edge v z) :
    ∃ t, Mate u t ∧ ¬ Edge t z := by
  obtain ⟨w,hw⟩ := m
  exact ⟨w,hw.turn.mate,fun e => (hw z).mp e (iff_of_true h k)⟩

omit [Fintype Q] in
theorem mate_transport {f g : Equiv.Perm (Vertex x y)}
    (e : ∀ i j, Edge i j ↔ Edge (f i) (g j)) (m : Mate u v) : Mate (f u) (f v) := by
  obtain ⟨w,h⟩ := m
  refine ⟨f w,?_⟩
  intro j
  obtain ⟨a,rfl⟩ := g.surjective j
  rw [← e,← e,← e,h]

namespace Quartic
variable (G : Quartic x y)
include G

theorem connected (u v : Vertex x y) : Relation.EqvGen (Share 1) u v :=
  (G.obs.graph_pair G.ep).connected _ _

theorem all_small (u : Vertex x y) (h : ∀ v, Share 1 u v)
    (boost : ∀ v, v ≠ u → Share 1 u v → Share 2 u v) : False := by
  let D := Finset.univ.erase u
  have high : ∑ _v ∈ D, 2 ≤ ∑ v ∈ D, (nb u ∩ nb v).card :=
    Finset.sum_le_sum fun v hv => boost v (Finset.mem_erase.mp hv).1 (h v)
  have low : ∑ z ∈ nb u, (D ∩ nb z).card ≤ ∑ _z ∈ nb u, 4 :=
    Finset.sum_le_sum fun z _ => (Finset.card_le_card Finset.inter_subset_right).trans (G.deg z).le
  rw [overlap_count] at low
  have e := high.trans low
  unfold D at e
  rw [Finset.sum_const,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,smul_eq_mul,smul_eq_mul,G.deg] at e
  have := G.big
  omega

theorem not_four (i : Vertex x y) (size : (nearSet i).card = 4) : False := by
  have promote {u v : Vertex x y} (h : Share 1 u v) : Share 3 u v := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp h
    simp only [Finset.mem_inter,mem_nb] at hz
    have full (j : Vertex x y) (hj : j ∈ nb z) :
        nearSet j ∩ nb z = (nb z).erase j := by
      have sub (k : Vertex x y) : nearSet k ∩ nb z ⊆ (nb z).erase k := by
        intro t ht
        obtain ⟨a,b⟩ := Finset.mem_inter.mp ht
        exact Finset.mem_erase.mpr ⟨(mem_near.mp a).1.symm,b⟩
      have le (k : Vertex x y) (hk : k ∈ nb z) : (nearSet k ∩ nb z).card ≤ 3 :=
        (Finset.card_le_card (sub k)).trans (by rw [Finset.card_erase_of_mem hk,G.deg])
      apply Finset.eq_of_subset_of_card_le (sub j)
      rw [Finset.card_erase_of_mem hj,G.deg]
      by_contra! lt
      have sum := Finset.sum_lt_sum le ⟨j,hj,lt⟩
      rw [← links_sum,G.inside,G.uniform z i,size,Finset.sum_const,G.deg,smul_eq_mul] at sum
      omega
    by_cases ne : v = u
    · simp [ne,Share,G.deg]
    have p : v ∈ nearSet u ∩ nb z := by
      rw [full u ((mem_nb _ _).mpr (edge_rev hz.1)),Finset.mem_erase,mem_nb]
      exact ⟨ne,edge_rev hz.2⟩
    exact (mem_near.mp (Finset.mem_inter.mp p).1).2
  clear size
  have all (v : Vertex x y) : Share 1 i v := by
    have h := G.connected i v
    induction h with
    | rel _ _ e => exact e
    | refl _ => simp [Share,G.deg]
    | symm _ _ _ ih => exact share_sym ih
    | trans a b c _ _ ih ik =>
      obtain ⟨_,_,ha,hc⟩ := common3 (share_sym (promote ih)) (promote ik) (G.deg _)
      exact share_one ha hc
  exact G.all_small i all (fun _ _ h => le_trans (by decide : 2 ≤ 3) (promote h))

theorem alternatives (i : Vertex x y) :
    (nearSet i).card = 0 ∨ (nearSet i).card = 2 := by
  obtain ⟨k,hk⟩ := links_even (nb i)
  rw [G.inside] at hk
  have := G.capacity i
  have hn : (nearSet i).card ≠ 4 := G.not_four i
  have : (nearSet i).card ≤ 4 := by omega
  interval_cases c : (nearSet i).card <;> omega

theorem mates_uniform (i j : Vertex x y) : (mates i).card ≤ (mates j).card := by
  obtain ⟨p,hp⟩ := PrimeGraph.pair_move G.maj i j
  rw [← hp]
  refine Finset.card_le_card_of_injOn p.val.1 ?_ p.val.1.injective.injOn
  intro t ht
  exact mem_mates.mpr (mate_transport p.property (mem_mates.mp ht))

end Quartic
end MoufangAssoc.Research
