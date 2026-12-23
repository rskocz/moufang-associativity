import ShieldFive

/-! # Four differences require two additional positions -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y} {s : Bool}
namespace Mark
variable (M : Mark x y s)

theorem extra (h : Shield i j k) :
    ∃ a ∈ star5 (M.pt i), a ∈ nb k \ diffN i j := by
  by_contra! n
  have agree (a) (ha : a ∈ star5 (M.pt i)) : a ∈ nb k ↔ ¬ (a ∈ nb i ↔ a ∈ nb j) := by
    rw [← mem_diffN]
    exact ⟨fun b => Classical.byContradiction fun e => n a ha (Finset.mem_sdiff.mpr ⟨b,e⟩),
      fun e => h.sub e⟩
  have u := agree _ (star_self _)
  rw [M.at_pt] at u
  have ne := M.pt.injective.ne (M.remote h).1
  have only (a) (ha : a ∈ star5 (M.pt i)) (e : a ≠ M.pt i) : a = M.pt k := by
    have t := agree a ha
    rw [M.profile5 ha e,← M.uniform_off (M.different h.flip) ha] at t
    by_contra l
    have eq : M.pt i ∈ nb k ↔ a ∈ nb k := by
      rw [← M.ordinary ne,← M.ordinary l]
      exact ⟨fun g => M.whole g ha,fun g => M.whole g (star_symm ha)⟩
    cases s <;> simp only [Bool.false_eq_true,Bool.true_eq_false] at u t <;> tauto
  have sub : star5 (M.pt i) ⊆ {M.pt i,M.pt k} := by
    intro a ha
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (only _ ha)
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ne] using M.size_ge (M.pt i))
  have link : M.pt k ∈ star5 (M.pt i) := by rw [eq]; simp
  have two : (star5 i).card = 2 := by rw [M.size_eq i (M.pt i),eq]; simp [ne]
  exact (M.remote h).2 (M.alignment two ((mem_star5.mp link).resolve_left (Ne.symm ne)))

include M
theorem forbid (h : Shield i j k) : False := by
  obtain ⟨a,ha,ea⟩ := M.extra h
  obtain ⟨b,hb,eb⟩ := M.extra h.flip
  have d : diffN j i = diffN i j := by unfold diffN; rw [Finset.union_comm]
  rw [d] at eb
  have e := Finset.card_le_one.mp (M.shield_size h).2.2.le _ ea _ eb
  rw [← e] at hb
  exact M.different h (M.star_step ha (star_symm hb))

theorem masks (h : Masked i j) : j ∈ star5 i := by
  obtain ⟨k,hk⟩ := h
  rw [mem_star5]
  by_contra! n
  refine M.forbid (k := k) ⟨n.1.symm,n.2,?_⟩
  intro z hz
  rw [mem_nb]
  exact Classical.byContradiction fun e => (delta_test i j z).mp hz (hk z e)

theorem impossible : False := by
  let o := cls x y 1
  let A := M.core o ∪ star5 (M.pt o)
  have small : (M.core o).card ≤ 6 ∧ 0 < (M.core o).card := by
    rw [M.core_size]; split <;> omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp small.2
  have l := Finset.card_le_card (M.whole hu)
  rw [M.size_eq u (M.pt o)] at l
  have h := M.cover A (by
    intro i hi
    by_cases e : i = M.pt o
    · exact Finset.mem_union_right _ (e.symm ▸ star_self (M.pt o))
    · exact Finset.mem_union_left _ ((M.ordinary e).mpr hi)) (by
      intro i hi j hj
      rcases Finset.mem_union.mp hi with a|a
      · exact Finset.mem_union_left _ (M.whole a (M.masks hj))
      · exact Finset.mem_union_right _ (M.star_step a (M.masks hj)))
  have b := h.trans (Finset.card_union_le _ _)
  have := M.big
  omega
end Mark

theorem Pent.impossible (G : Pent x y) : False := by
  obtain ⟨s,⟨M⟩⟩ := G.marks
  exact M.impossible

end MoufangAssoc.Research
