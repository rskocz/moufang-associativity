import MoufangAssoc.Defs

/-!
# Adjoint subloops and the supports of the inner mappings

For a fixed first input, the associating and nonassociating sets in each
remaining slot are unions of translates of Bruck's adjoint subloop.
This gives the index bounds four and eight independently of any upper
bound on the size of the proper associating sets.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q]

theorem Fmap_comm_sandwich {x y h : Q} (ha : Assoc x y h) :
    Fmap x y * (L h * R h) = (L h * R h) * Fmap x y := by
  ext t
  simp only [Equiv.Perm.mul_apply, L_apply, R_apply]
  have e := F_sandwich x y h t
  rw [(assoc_iff_Fmap_fix x y h).mp ha, flexible, flexible] at e
  exact e

/-- A factor in the adjoint subloop can be removed on the right of the second input. -/
theorem Fmap_mul_H_x {x h : Q} (y : Q) (hh : h ∈ H_x x) :
    Fmap x (y * h) = Fmap x y := by
  have hR : L x * R h = R h * L x := by
    ext t
    exact (assoc_swap23 (hh t)).symm
  have ha : (x * y) * h = x * (y * h) := assoc_swap23 (hh y)
  have hP := Fmap_comm_sandwich (assoc_swap23 (hh y))
  calc
    Fmap x (y * h) = (L h * R h)⁻¹ * Fmap x y * (L h * R h) := by
      have he : R h * L x * (R h)⁻¹ = L x := by rw [← hR]; group
      unfold Fmap
      rw [← ha, L_mul_eq_Rinv_L_P (x * y) h, L_mul_eq_Rinv_L_P y h]
      calc
        _ = (L h * R h)⁻¹ * (L (x * y))⁻¹ *
            (R h * L x * (R h)⁻¹) * L y * (L h * R h) := by group
        _ = _ := by rw [he]; group
    _ = Fmap x y := by rw [mul_assoc, hP]; group

theorem assoc_mul_H_x_iff {x h : Q} (y z : Q) (hh : h ∈ H_x x) :
    Assoc x (y * h) z ↔ Assoc x y z := by
  rw [assoc_iff_Fmap_fix, Fmap_mul_H_x y hh, ← assoc_iff_Fmap_fix]

/-- Saturation of both the fixed set and its complement. -/
theorem mem_S_xy_mul_H_x_iff {x h : Q} (y z : Q) (hh : h ∈ H_x x) :
    z * h ∈ S_xy x y ↔ z ∈ S_xy x y :=
  ⟨fun ha => assoc_swap23 ((assoc_mul_H_x_iff z y hh).mp (assoc_swap23 ha)),
   fun ha => assoc_swap23 ((assoc_mul_H_x_iff z y hh).mpr (assoc_swap23 ha))⟩

/-- The translations by the second entry preserve the answer in the last entry. -/
theorem assoc_mul_self_iff (x y z : Q) :
    Assoc x y (y * z) ↔ Assoc x y z := by
  have f : ∀ a b c : Q, Assoc a b c → Assoc a b (b * c) := by
    intro a b c ha
    exact assoc_cycle (assoc_mul_left_shift (assoc_cycle ha))
  refine ⟨fun ha => ?_, f x y z⟩
  have h := assoc_inv_mid (f x y⁻¹ (y * z) (assoc_inv_mid ha))
  simpa using h

/-- The fibres of the map sending a second input to its left inner
mapping are precisely the left translates of the adjoint subloop. -/
theorem Fmap_eq_iff_inv_mul_mem_H_x (x y z : Q) :
    Fmap x z = Fmap x y ↔ y⁻¹ * z ∈ H_x x := by
  let h := y⁻¹ * z
  have hz : y * h = z := mul_inv_cancel_left y z
  constructor
  · intro he
    have hf : Assoc x y z := by
      rw [assoc_iff_Fmap_fix, ← he, ← assoc_iff_Fmap_fix]
      exact assoc_self_right x z
    have ha : Assoc x y h := (assoc_mul_self_iff x y h).mp (hz.symm ▸ hf)
    have hP := Fmap_comm_sandwich ha
    have he' : Fmap x (y * h) = Fmap x y := by rw [hz, he]
    have hcomm : R h * L x * (R h)⁻¹ = L x := by
      have e : (L h * R h) * Fmap x (y * h) * (L h * R h)⁻¹ = Fmap x y := by
        rw [he', ← hP]; group
      unfold Fmap at e
      rw [← show x * y * h = x * (y * h) from ha,
        L_mul_eq_Rinv_L_P (x * y) h, L_mul_eq_Rinv_L_P y h] at e
      calc
        _ = L (x * y) * ((L h * R h) *
            (((R h)⁻¹ * L (x * y) * L h * R h)⁻¹ * L x * ((R h)⁻¹ * L y * L h * R h)) *
            (L h * R h)⁻¹) * (L y)⁻¹ := by group
        _ = L x := by rw [e]; group
    have hr : R h * L x = L x * R h := by
      calc
        _ = (R h * L x * (R h)⁻¹) * R h := by group
        _ = _ := by rw [hcomm]
    intro t
    exact assoc_swap23 (show Assoc x t h from DFunLike.congr_fun hr t)
  · intro hh
    exact hz ▸ Fmap_mul_H_x y (show h ∈ H_x x from hh)

variable [Fintype Q]

/-- A union of translates of the adjoint subloop has cardinality
divisible by the subloop order. No general Lagrange theorem is used. -/
theorem cardSet_H_x_dvd_of_saturated {x : Q} (S : Set Q)
    (hs : ∀ y ∈ S, ∀ u ∈ H_x x, y * u ∈ S) :
    cardSet (H_x x) ∣ cardSet S := by
  classical
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  let T := Finset.univ.filter (· ∈ S)
  let A := Finset.univ.filter (· ∈ H_x x)
  change A.card ∣ T.card
  rw [Finset.card_eq_sum_card_image (Fmap x) T]
  apply Finset.dvd_sum
  intro F hF
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF
  have hf : T.filter (fun z => Fmap x z = Fmap x y) = A.image (y * ·) := by
    ext z
    simp only [Finset.mem_filter, Fmap_eq_iff_inv_mul_mem_H_x, Finset.mem_image]
    constructor
    · intro h
      exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, mul_inv_cancel_left y z⟩
    · rintro ⟨u, hu, rfl⟩
      have hum := (Finset.mem_filter.mp hu).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hs y (Finset.mem_filter.mp hy).2 u hum⟩, by simpa using hum⟩
  rw [hf, Finset.card_image_of_injective _ (fun _ _ he => mul_left_cancel he)]

theorem cardSet_H_x_dvd (x : Q) :
    cardSet (H_x x) ∣ Fintype.card Q := by
  have hd := cardSet_H_x_dvd_of_saturated (x := x) Set.univ (fun _ _ _ _ => Set.mem_univ _)
  classical
  simpa [cardSet_eq_card_filter] using hd

theorem cardSet_H_x_dvd_S_xy (x y : Q) :
    cardSet (H_x x) ∣ cardSet (S_xy x y) :=
  cardSet_H_x_dvd_of_saturated _ fun z hz _ hu => (mem_S_xy_mul_H_x_iff y z hu).mpr hz

theorem cardSet_H_x_dvd_compl_S_xy (x y : Q) :
    cardSet (H_x x) ∣ cardSet (S_xy x y)ᶜ :=
  cardSet_H_x_dvd_of_saturated _ fun z hz _ hu =>
    mt (mem_S_xy_mul_H_x_iff y z hu).mp hz

/-- If the third input can fail, two disjoint translates of the adjoint
subloop lie in the failing set, in addition to two in the fixed set. -/
theorem cardSet_H_x_le_half_compl_S_xy {x y : Q} (hy : y ∉ H_x x) :
    2 * cardSet (H_x x) ≤ cardSet (S_xy x y)ᶜ := by
  classical
  obtain ⟨z, hz⟩ := not_forall.mp (show ¬ ∀ z, Assoc x y z from hy)
  have hxz : ¬ Assoc x z (y * z) := by
    intro ha
    have hi := assoc_inv_right (assoc_inv_mid ha)
    rw [mul_inv_rev, assoc_mul_self_iff] at hi
    have h' := assoc_inv_right (assoc_inv_mid hi)
    exact hz (assoc_swap23 (by simpa using h'))
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  let H := Finset.univ.filter (· ∈ H_x x)
  let T := Finset.univ.filter (· ∈ (S_xy x y)ᶜ)
  have hsub : ∀ t, ¬ Assoc x y t → H.image (t * ·) ⊆ T := by
    intro t ht v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha =>
      ht ((mem_S_xy_mul_H_x_iff y t (Finset.mem_filter.mp hu).2).mp ha)⟩
  have hdisj : Disjoint (H.image (z * ·)) (H.image (y * z * ·)) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw
    apply hxz
    apply (mem_S_xy_mul_H_x_iff z (y * z) (Finset.mem_filter.mp hb).2).mp
    rw [he]
    exact mul_H_x_subset_S_xy (Finset.mem_filter.mp ha).2
  have hcard (a : Q) : (H.image (a * ·)).card = H.card :=
    Finset.card_image_of_injective _ (fun _ _ he => mul_left_cancel he)
  have hle := Finset.card_le_card (Finset.union_subset (hsub z hz)
    (hsub (y * z) (mt (assoc_mul_self_iff x y z).mp hz)))
  rw [Finset.card_union_of_disjoint hdisj, hcard, hcard, ← two_mul] at hle
  exact hle

theorem cardSet_H_x_le_quarter {x : Q} (hx : x ∉ Nucleus Q) :
    4 * cardSet (H_x x) ≤ Fintype.card Q := by
  classical
  obtain ⟨y, hy⟩ := not_forall.mp (show ¬ ∀ y, y ∈ H_x x from hx)
  have h₁ := cardSet_H_x_le_half_S_xy hy
  have h₂ := cardSet_H_x_le_half_compl_S_xy hy
  have hsum : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  omega

theorem cardSet_nucleus_le_eighth (hnonassoc : ¬ IsAssociative Q) :
    8 * cardSet (Nucleus Q) ≤ Fintype.card Q := by
  obtain ⟨x, hx⟩ := not_forall.mp (show ¬ ∀ x, x ∈ Nucleus Q from hnonassoc)
  have := cardSet_nucleus_le_half_H_x hx
  have := cardSet_H_x_le_quarter hx
  omega

end MoufangAssoc
