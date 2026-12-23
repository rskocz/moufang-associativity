import Majority

/-!
# A small adjoint index excludes proper majorities

At index at most seven, incompatible inputs would force six classes'
worth of elements in a proper associating set. Since its complement
contains two classes, this is impossible.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem cardSet_S_xy_add_two_H_le (hy : y ∉ H_x x) :
    cardSet (S_xy x y) + 2 * cardSet (H_x x) ≤ Fintype.card Q := by
  classical
  have h := cardSet_H_x_le_half_compl_S_xy hy
  have hsum : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  omega

/-- Two incompatible entries in a proper fixed set force six classes'
worth of elements. The union of the identity class and the two
incompatible classes is disjoint from its right translate by y. -/
theorem six_H_le_of_incompatible {u v : Q}
    (hy : y ∉ H_x x) (hu : Assoc x y u) (hv : Assoc x y v)
    (hn : ¬ Assoc x u v) : 6 * cardSet (H_x x) ≤ cardSet (S_xy x y) := by
  classical
  let H := Finset.univ.filter (· ∈ H_x x)
  let C (w : Q) := H.image (w * ·)
  let S := Finset.univ.filter (· ∈ S_xy x y)
  let T := H ∪ C u ∪ C v
  have hc (w : Q) : (C w).card = H.card :=
    Finset.card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  have hd {w : Q} (hw : w ∉ H_x x) : Disjoint H (C w) := by
    rw [Finset.disjoint_left]
    intro z hz h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    apply hw
    simpa using H_x_mul_mem (Finset.mem_filter.mp hz).2
      (H_x_inv_mem (Finset.mem_filter.mp ha).2)
  have hfu {w a : Q} (h : a ∈ C w) : Fmap x a = Fmap x w := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact Fmap_mul_H_x _ (Finset.mem_filter.mp hb).2
  have hf {a b : Q} (ha : a ∈ C u) (hb : b ∈ C v) : ¬ Assoc x a b := by
    intro hab
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact hn ((mem_S_xy_mul_H_x_iff u v (Finset.mem_filter.mp hs).2).mp
      ((assoc_mul_H_x_iff _ _ (Finset.mem_filter.mp hr).2).mp hab))
  have hdu : Disjoint (C u) (C v) := by
    rw [Finset.disjoint_left]
    exact fun a ha hb => hf ha hb (assoc_self_right x a)
  have hT : T.card = 3 * H.card := by
    have hu' : u ∉ H_x x := fun h => hn (h v)
    have hv' : v ∉ H_x x := fun h => hn (assoc_swap23 (h u))
    unfold T
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd hv', hdu⟩),
      Finset.card_union_of_disjoint (hd hu'), hc, hc]
    omega
  have hsub {w : Q} (hw : Assoc x y w) : C w ⊆ S := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_S_xy_mul_H_x_iff y w (Finset.mem_filter.mp hr).2).mpr hw⟩
  have hTS : T ⊆ S := by
    refine Finset.union_subset (Finset.union_subset ?_ (hsub hu)) (hsub hv)
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      H_x_subset_S_xy x y (Finset.mem_filter.mp ha).2⟩
  have hmem {a : Q} (ha : a ∈ T) : Assoc x y a := (Finset.mem_filter.mp (hTS ha)).2
  have hcases {a : Q} (ha : a ∈ T) (hn' : a ∉ H_x x) : a ∈ C u ∨ a ∈ C v := by
    rcases Finset.mem_union.mp ha with h | h
    · exact Or.inl ((Finset.mem_union.mp h).resolve_left fun h => hn' (Finset.mem_filter.mp h).2)
    · exact Or.inr h
  have hcommon {a : Q} (ha : a ∈ T) (hau : Assoc x a u) (hav : Assoc x a v) :
      a ∈ H_x x := by
    by_contra hab
    rcases hcases ha hab with h | h
    · exact hn (by rw [assoc_iff_Fmap_fix, ← hfu h, ← assoc_iff_Fmap_fix]; exact hav)
    · apply hn
      apply assoc_swap23
      rw [assoc_iff_Fmap_fix, ← hfu h, ← assoc_iff_Fmap_fix]
      exact hau
  have hleft {a b z : Q} (ha : a ∈ H_x x) (hb : Assoc x b z) : Assoc x (a * b) z := by
    have hs : a⁻¹ ∈ fixedSetStabilizer x z :=
      fun w => mem_S_xy_mul_H_x_iff z w (H_x_inv_mem ha)
    apply assoc_swap23
    simpa using (stabilizer_inv_mul_iff hs b).mpr (assoc_swap23 hb)
  have hdd : Disjoint T (T.image (· * y)) := by
    rw [Finset.disjoint_left]
    intro b hb h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    by_cases h₁ : a ∈ H_x x
    · have h₂ := hcommon hb (hleft h₁ hu) (hleft h₁ hv)
      apply hy
      simpa using H_x_mul_mem (H_x_inv_mem h₁) h₂
    by_cases h₂ : a * y ∈ H_x x
    · apply h₁
      apply hcommon ha
      · simpa using hleft h₂ (assoc_inv_mid hu)
      · simpa using hleft h₂ (assoc_inv_mid hv)
    have hab := (assoc_mul_self_iff x a y).mpr (assoc_swap23 (hmem ha))
    have he : Fmap x (a * y) = Fmap x a := by
      rcases hcases ha h₁ with h₃ | h₃ <;> rcases hcases hb h₂ with h₄ | h₄
      · rw [hfu h₃, hfu h₄]
      · exact (hf h₃ h₄ hab).elim
      · exact (hf h₄ h₃ (assoc_swap23 hab)).elim
      · rw [hfu h₃, hfu h₄]
    apply hy
    simpa using (Fmap_eq_iff_inv_mul_mem_H_x _ _ _).mp he
  have hTS' : T.image (· * y) ⊆ S := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (assoc_mul_right_self_iff x y a).mpr (hmem ha)⟩
  have hle := Finset.card_le_card (Finset.union_subset hTS hTS')
  rw [Finset.card_union_of_disjoint hdd,
    Finset.card_image_of_injective _ (fun _ _ he => mul_right_cancel he), hT] at hle
  have hH : H.card = cardSet (H_x x) := (cardSet_eq_card_filter _).symm
  have hS : S.card = cardSet (S_xy x y) := (cardSet_eq_card_filter _).symm
  omega

theorem assoc_of_small_index {t u v : Q}
    (hi : Fintype.card Q ≤ 7 * cardSet (H_x x))
    (ht : t ∉ H_x x) (hu : Assoc x t u) (hv : Assoc x t v) :
      Assoc x u v := by
  by_contra hn
  have h₁ := six_H_le_of_incompatible ht hu hv hn
  have h₂ := cardSet_S_xy_add_two_H_le ht
  have h₃ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨1⟩
  omega

/-- At index at most seven, any nonidentity class of a proper
associating set determines that same set. -/
theorem S_xy_eq_of_small_index {u : Q}
    (hi : Fintype.card Q ≤ 7 * cardSet (H_x x)) (hy : y ∉ H_x x)
    (hu : u ∉ H_x x) (ha : Assoc x y u) : S_xy x y = S_xy x u := by
  ext v
  exact ⟨assoc_of_small_index hi hy ha, assoc_of_small_index hi hu (assoc_swap23 ha)⟩

theorem half_of_index_le_seven
    (hi : Fintype.card Q ≤ 7 * cardSet (H_x x)) (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) ≤ Fintype.card Q := by
  by_contra! h
  have hy : y ∉ H_x x := fun he => hp (Set.eq_univ_iff_forall.mpr he)
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_mul_associating h t
  by_cases hm : u ∈ H_x x
  · have hl : u⁻¹ ∈ fixedSetStabilizer x y :=
      fun w => mem_S_xy_mul_H_x_iff y w (H_x_inv_mem hm)
    simpa [S_xy] using (stabilizer_inv_mul_iff hl v).mpr hv
  · exact assoc_of_small_index hi hm (assoc_swap23 hu)
      ((assoc_mul_self_iff x u v).mpr (assoc_of_small_index hi hy hu hv))

theorem half_of_index_le_five
    (hi : Fintype.card Q ≤ 5 * cardSet (H_x x)) (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) ≤ Fintype.card Q :=
  half_of_index_le_seven (by omega) hp

theorem half_of_index_five (hi : 5 * cardSet (H_x x) = Fintype.card Q)
    (hp : S_xy x y ≠ Set.univ) : 2 * cardSet (S_xy x y) ≤ Fintype.card Q :=
  half_of_index_le_five hi.ge hp

theorem half_of_three_classes (hs : cardSet (S_xy x y) = 3 * cardSet (H_x x))
    (hp : S_xy x y ≠ Set.univ) : 2 * cardSet (S_xy x y) ≤ Fintype.card Q := by
  by_contra! h
  apply h.not_ge
  apply half_of_index_le_five _ hp
  obtain ⟨k, hk⟩ := cardSet_H_x_dvd x
  by_cases hk' : k ≤ 5
  · rw [hk, mul_comm]
    exact Nat.mul_le_mul_right _ hk'
  · have hb := Nat.mul_le_mul_left (cardSet (H_x x)) (show 6 ≤ k by omega)
    omega

end MoufangAssoc

#print axioms MoufangAssoc.half_of_index_le_seven
#print axioms MoufangAssoc.cardSet_H_x_dvd_S_xy
#print axioms MoufangAssoc.cardSet_nucleus_le_eighth
#print axioms MoufangAssoc.fixedPairAdjoint_mul
#print axioms MoufangAssoc.Bmap_shift_iff
