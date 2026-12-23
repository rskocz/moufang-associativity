import Triangle
import Saturation

/-!
# Counting the common failures in the triangle inequality

The cover in `missing_pair_cover` counts failures only inside the
associating set for x,z. Each of its two terms omits at least one
translate of the adjoint subloop, yielding two additional contributions.
-/

namespace MoufangAssoc

/-- For a failing triple, the three failure counts together exceed the
loop order by at least twice the size of the adjoint subloop. -/
theorem strong_triangle {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y z : Q}
    (h : ¬ Assoc x y z) :
    Fintype.card Q + 2 * cardSet (H_x x) ≤ cardSet (S_xy x y)ᶜ +
      cardSet (S_xy x z)ᶜ + cardSet (S_xy x (y * z))ᶜ := by
  classical
  have extra (a t : Q) (ha : ¬ Assoc x a t) (hz : ¬ Assoc x z t) :
      cardSet (S_xy x z \ S_xy x a) + cardSet (H_x x) ≤ cardSet (S_xy x a)ᶜ := by
    let A := Finset.univ.filter (· ∈ S_xy x z \ S_xy x a)
    let H := Finset.univ.filter (· ∈ H_x x)
    let T := Finset.univ.filter (· ∈ (S_xy x a)ᶜ)
    have hd : Disjoint A (H.image (t * ·)) := by
      rw [Finset.disjoint_left]
      intro v hv him
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
      exact hz ((mem_S_xy_mul_H_x_iff z t (Finset.mem_filter.mp hu).2).mp
        (Finset.mem_filter.mp hv).2.1)
    have hsub : A ∪ H.image (t * ·) ⊆ T := by
      intro v hv
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).2.2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact mt (mem_S_xy_mul_H_x_iff a t (Finset.mem_filter.mp hu).2).mp ha
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ he => mul_left_cancel he)] at hc
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter, cardSet_eq_card_filter]
    exact hc
  have hy : ¬ Assoc x y (y * z) := mt (assoc_mul_self_iff _ _ _).mp h
  have hz : ¬ Assoc x z y := fun he => h (assoc_swap23 he)
  have h₁ := extra y (y * z) hy (mt (assoc_mul_right_self_iff _ _ _).mp hz)
  have h₂ := extra (y * z) y (fun he => hy (assoc_swap23 he)) hz
  have cover := missing_pair_cover h
  have he : cardSet (S_xy x z) + cardSet (S_xy x z)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x z))
  omega

end MoufangAssoc

#print axioms MoufangAssoc.strong_triangle
