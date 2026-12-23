import Frontier

/-! # Squares and intersections of two translates of the failure set -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] {x y a z : Q}

/-- Two consecutive points in the fixed set force the next one. -/
theorem fixed_step (h0 : Assoc x y z) (h1 : Assoc x y (a*z)) :
    Assoc x y (a*(a*z)) := by
  have h := (assoc_sandwich_iff h1 z⁻¹).mpr (assoc_inv_right h0)
  rwa [MoufangLoop.mul_inv_cancel_right] at h

theorem fixed_back (h1 : Assoc x y (a*z)) (h2 : Assoc x y (a*(a*z))) :
    Assoc x y z := by
  have h := (assoc_sandwich_iff h1 (a*(a*z))⁻¹).mpr (assoc_inv_right h2)
  rw [mul_inv_rev, mul_inv_cancel_left, MoufangLoop.inv_mul_cancel_left] at h
  exact h

/-- The associate of a square can be shifted by the square root. -/
theorem square_shift (c a z : Q) :
    Assoc c (a*a) (a*z) ↔ Assoc c (a*a) z := by
  have hh : a⁻¹ ∈ H_x (a*a) :=
    H_x_inv_mem (fun t => assoc_swap23 (assoc_mul_left_shift (assoc_self_left a t)) )
  have e : Assoc (a*a) c (z⁻¹ * a⁻¹) ↔ Assoc (a*a) c z⁻¹ :=
    mem_S_xy_mul_H_x_iff c z⁻¹ hh
  rw [← mul_inv_rev] at e
  constructor
  · intro h
    simpa using assoc_swap12 (assoc_inv_right (e.mp (assoc_swap12 (assoc_inv_right h))))
  · intro h
    simpa using assoc_swap12 (assoc_inv_right (e.mpr (assoc_swap12 (assoc_inv_right h))))

/-- An overlap of the failure set and its translate, counted at starting points. -/
def overlap (x y a : Q) : Set Q :=
  {z | ¬ Assoc x y z ∧ ¬ Assoc x y (a*z)}

theorem square_bad_cover (ha : Assoc x y (a*a))
    (hz : ¬ Assoc (compC x y) (a*a) z) :
    z ∈ overlap x y a ∨ a*z ∈ overlap x y a ∨ a*(a*z) ∈ overlap x y a := by
  have gap (t : Q) (ht : ¬ Assoc (compC x y) (a*a) t)
      (h0 : Assoc x y t) (h2 : Assoc x y (a*(a*t))) : False := by
    rw [← left_alt] at h2
    exact ht (assoc_cycle2 (fixedPairAdjoint_contains_companion x y _ _ ha h0 h2))
  by_cases h1 : Assoc x y (a*z)
  · have hn := mt (square_shift _ _ _).mp hz
    exact Or.inr (Or.inr ⟨fun h2 => gap z hz (fixed_back h1 h2) h2, gap _ hn h1⟩)
  by_cases h0 : Assoc x y z
  · exact Or.inr (Or.inl ⟨h1,gap z hz h0⟩)
  exact Or.inl ⟨h0,h1⟩

variable [Fintype Q]

theorem square_bad_bound (ha : Assoc x y (a*a)) :
    cardSet (S_xy (compC x y) (a*a))ᶜ ≤ 3 * cardSet (overlap x y a) := by
  classical
  let A := Finset.univ.filter (· ∈ overlap x y a)
  let B := Finset.univ.filter (· ∈ (S_xy (compC x y) (a*a))ᶜ)
  let f := fun t : Q => a⁻¹ * t
  have sub : B ⊆ A ∪ A.image f ∪ A.image (f ∘ f) := by
    intro z hz
    rcases square_bad_cover ha (Finset.mem_filter.mp hz).2 with hv | hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,by simp [f]⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,by simp [f]⟩)
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  change B.card ≤ 3 * A.card
  have p := Finset.card_le_card sub
  have q := Finset.card_union_le (A ∪ A.image f) (A.image (f ∘ f))
  have r := Finset.card_union_le A (A.image f)
  have i := Finset.card_image_le (s := A) (f := f)
  have j := Finset.card_image_le (s := A) (f := f ∘ f)
  omega

end MoufangAssoc.Research
