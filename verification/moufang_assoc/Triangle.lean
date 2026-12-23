import Majority

/-!
# Relating the supports of three pairs
For fixed x write S(y) for the third inputs associating with x,y.
If x,y,z fail then S(z) ∩ S(yz), shifted by multiplication on the
right by z, injects into S(z) ∖ S(y). This also gives a bound
without any intersections by discarding the common failures.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q] {x y z w : Q}

theorem link_transport (h : Assoc x z w) (h' : Assoc x (y * z) w) :
    Assoc x y z ↔ Assoc x y (w * z) := by
  let t := (y * z)⁻¹ * w
  have e : (y * z) * t = w := mul_inv_cancel_left _ _
  have hw : Assoc x (y * z) t := (assoc_mul_self_iff _ _ _).mp (e.symm ▸ h')
  have hwz : w * z = y * (z * (t * z)) := by
    calc w * z = ((y * z) * t) * z := by rw [e]
         _ = _ := moufang_right y z t
  rw [hwz, assoc_mul_self_iff]
  have he : (x * (y * z) * t) * z = x * (y * (z * (t * z))) := by
    rw [show x * (y * z) * t = x * ((y * z) * t) from hw, e,
      show x * w * z = x * (w * z) from assoc_swap23 h, hwz]
  unfold Assoc
  rw [← he, ← moufang_right]
  exact ⟨fun q => by rw [q], fun q => mul_right_cancel (mul_right_cancel q)⟩

variable [Fintype Q]

/-- Even after restricting the two failure counts to S(z), they must
jointly account for the entire size of that set. -/
theorem missing_pair_cover (h : ¬ Assoc x y z) :
    cardSet (S_xy x z) ≤ cardSet (S_xy x z \ S_xy x y) +
      cardSet (S_xy x z \ S_xy x (y * z)) := by
  classical
  let A := Finset.univ.filter (· ∈ S_xy x z)
  let B := Finset.univ.filter (· ∈ S_xy x y)
  let C := Finset.univ.filter (· ∈ S_xy x (y * z))
  have sub : (A ∩ C).image (· * z) ⊆ A \ B := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    have hz := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (assoc_mul_right_self_iff _ _ _).mpr hz⟩, fun hb =>
        h ((link_transport hz hc).mpr (Finset.mem_filter.mp hb).2)⟩
  have hk := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ he => mul_right_cancel he)] at hk
  have eq (s : Set Q) : cardSet (S_xy x z \ s) =
      (A \ Finset.univ.filter (· ∈ s)).card := by
    rw [cardSet_eq_card_filter]
    congr 1; ext q; simp [A]
  rw [eq, eq, cardSet_eq_card_filter]
  change A.card ≤ (A \ B).card + (A \ C).card
  have hc := Finset.card_sdiff_add_card_inter A C
  omega

theorem failure_triangle (h : ¬ Assoc x y z) :
    Fintype.card Q ≤ cardSet (S_xy x y)ᶜ + cardSet (S_xy x z)ᶜ +
      cardSet (S_xy x (y * z))ᶜ := by
  classical
  have m (s : Set Q) : cardSet (S_xy x z \ s) ≤ cardSet sᶜ := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    apply Finset.card_le_card
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
  have e : cardSet (S_xy x z) + cardSet (S_xy x z)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x z))
  have := missing_pair_cover h
  have := m (S_xy x y)
  have := m (S_xy x (y * z))
  omega

end MoufangAssoc

#print axioms MoufangAssoc.failure_triangle
