import SmallIndex

/-!
# A lower bound for the complement of a majority

A proper majority has a stabilizer containing two noncommuting elements.
The resulting cardinality bound combined with the six-class argument
settles the half-size condition in loops of order at most nineteen
and a strict five-eighths bound in loops of order at most twenty-one.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem proper_majority_noncommuting
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (hp : S_xy x y ≠ Set.univ) :
    x * y ≠ y * x := by
  intro e
  apply proper_majority_companion_ne_one h hp
  unfold compC
  rw [e, mul_inv_self]

theorem proper_majority_stabilizer_card
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (hp : S_xy x y ≠ Set.univ) :
    5 ≤ cardSet (fixedSetStabilizer x y) := by
  classical
  have e := proper_majority_noncommuting h hp
  have hx : x ∈ fixedSetStabilizer x y :=
    fun w => mem_S_xy_mul_H_x_iff y w (H_x_self_mem x)
  have hy : y ∈ fixedSetStabilizer x y := fun w => assoc_mul_right_self_iff x y w
  have hx1 : x ≠ 1 := fun he => e (by simp [he])
  have hy1 : y ≠ 1 := fun he => e (by simp [he])
  have hxy : x ≠ y := fun he => e (by rw [he])
  have h1 : x * y ≠ 1 := by
    intro he
    have hy' : y = x⁻¹ := by simpa using congrArg (x⁻¹ * ·) he
    exact e (by simp [hy'])
  have h2 : y * x ≠ 1 := by
    intro he
    have hx' : x = y⁻¹ := by simpa using congrArg (y⁻¹ * ·) he
    exact e (by simp [hx'])
  have h3 : x * y ≠ x := fun he => hy1 (mul_left_cancel (x := x) (by simpa using he))
  have h4 : x * y ≠ y := fun he => hx1 (mul_right_cancel (x := y) (by simpa using he))
  have h5 : y * x ≠ x := fun he => hy1 (mul_right_cancel (x := x) (by simpa using he))
  have h6 : y * x ≠ y := fun he => hx1 (mul_left_cancel (x := y) (by simpa using he))
  let T : Finset Q := {x * y, y * x, x, y, 1}
  have hc : T.card = 5 := by
    simp [T, h1, h2, h3, h4, h5, h6, hx1, hy1, hxy, e]
  rw [cardSet_eq_card_filter, ← hc]
  apply Finset.card_le_card
  intro a ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact stabilizer_mul hx hy
  · exact stabilizer_mul hy hx
  · exact hx
  · exact hy
  · exact stabilizer_one

theorem cardSet_fixedSetStabilizer_le_compl (hp : S_xy x y ≠ Set.univ) :
    cardSet (fixedSetStabilizer x y) ≤ cardSet (S_xy x y)ᶜ := by
  classical
  obtain ⟨t, ht⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
  rw [← Finset.card_image_of_injective _ (show Function.Injective (t * ·)
    from fun _ _ he => mul_left_cancel he)]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have hb' : b ∈ fixedSetStabilizer x y := (Finset.mem_filter.mp hb).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt (hb' t).mp ht⟩

theorem majority_add_five_le
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (hp : S_xy x y ≠ Set.univ) :
    cardSet (S_xy x y) + 5 ≤ Fintype.card Q := by
  classical
  have h₁ := proper_majority_stabilizer_card h hp
  have h₂ := cardSet_fixedSetStabilizer_le_compl hp
  have hsum : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  omega

theorem stabilizer_dvd_aux (x y : Q) :
    cardSet (H_x x) ∣ cardSet (fixedSetStabilizer x y) :=
  cardSet_H_x_dvd_of_saturated _ fun _ hu _ ha =>
    stabilizer_mul hu (fun w => mem_S_xy_mul_H_x_iff y w ha)

private theorem half_of_proper_closed {A : Set Q}
    (hp : A ≠ Set.univ) (hi : ∀ a ∈ A, a⁻¹ ∈ A)
    (hm : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) : 2 * cardSet A ≤ Fintype.card Q := by
  classical
  obtain ⟨t, ht⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  rw [cardSet_eq_card_filter]
  let X := Finset.univ.filter (· ∈ A)
  have hd : Disjoint X (X.image (t * ·)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
    apply ht
    simpa using hm _ (Finset.mem_filter.mp hw).2 _ (hi u (Finset.mem_filter.mp hu).2)
  have he := Finset.card_le_univ (X ∪ X.image (t * ·))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
    (fun _ _ h => mul_left_cancel h), ← two_mul] at he
  exact he

/-- If the complement consists of a single translate of the stabilizer,
their union forms a subloop. -/
theorem four_compl_le_of_stabilizer_eq
    (h : Fintype.card Q < 2 * cardSet (S_xy x y))
    (he : cardSet (fixedSetStabilizer x y) = cardSet (S_xy x y)ᶜ) :
    4 * cardSet (S_xy x y)ᶜ ≤ Fintype.card Q := by
  classical
  let K := fixedSetStabilizer x y
  let T := (S_xy x y)ᶜ
  have hinv (a : Q) (ha : a ∈ T) : a⁻¹ ∈ T :=
    fun he => ha (by simpa [S_xy] using assoc_inv_right (show Assoc x y a⁻¹ from he))
  have htk {a b : Q} (ha : a ∈ T) (hb : b ∈ K) : a * b ∈ T :=
    mt (hb a).mp ha
  have hkt {a b : Q} (ha : a ∈ K) (hb : b ∈ T) : a * b ∈ T := by
    simpa using hinv _ (htk (hinv _ hb) (stabilizer_inv ha))
  have htt {a b : Q} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ K := by
    let K' := Finset.univ.filter (· ∈ K)
    let T' := Finset.univ.filter (· ∈ T)
    have him : K'.image (a⁻¹ * ·) = T' := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htk (hinv _ ha) (Finset.mem_filter.mp hu).2⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
        change cardSet K = cardSet T at he
        rw [cardSet_eq_card_filter, cardSet_eq_card_filter] at he
        exact he.ge
    have hb' : b ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rw [← him] at hb'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb'
    rw [mul_inv_cancel_left]
    exact (Finset.mem_filter.mp hu).2
  have hi : ∀ a ∈ K ∪ T, a⁻¹ ∈ K ∪ T := by
    intro a ha
    exact ha.elim (fun ha => Or.inl (stabilizer_inv ha)) (fun ha => Or.inr (hinv _ ha))
  have hm : ∀ a ∈ K ∪ T, ∀ b ∈ K ∪ T, a * b ∈ K ∪ T := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (stabilizer_mul ha hb)
    · exact Or.inr (hkt ha hb)
    · exact Or.inr (htk ha hb)
    · exact Or.inl (htt ha hb)
  have hcard : cardSet (K ∪ T) = 2 * cardSet T := by
    change cardSet K = cardSet T at he
    have hu : cardSet (K ∪ T) = cardSet K + cardSet T := by
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter, cardSet_eq_card_filter]
      rw [show Finset.univ.filter (· ∈ K ∪ T) =
        Finset.univ.filter (· ∈ K) ∪ Finset.univ.filter (· ∈ T) by ext; simp]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_filter.mp hb).2 (stabilizer_subset_fixed (Finset.mem_filter.mp ha).2)
    omega
  have hp : K ∪ T ≠ Set.univ := by
    intro e
    have hsum : cardSet (S_xy x y) + cardSet T = Fintype.card Q := by
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
      simpa only [T, Set.mem_compl_iff, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
    rw [e, cardSet_eq_card_filter] at hcard
    simp at hcard
    omega
  have hb := half_of_proper_closed hp hi hm
  rw [hcard] at hb
  change 4 * cardSet T ≤ _
  omega

private theorem two_le_H_of_proper (hp : S_xy x y ≠ Set.univ) :
    2 ≤ cardSet (H_x x) := by
  have hy : y ∉ H_x x := fun he => hp (Set.eq_univ_iff_forall.mpr he)
  have hx : x ∉ Nucleus Q := fun he => hy (he y)
  have hpos : 0 < cardSet (Nucleus Q) := by
    classical
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nucleus_one_mem⟩⟩
  have := cardSet_nucleus_le_half_H_x hx
  omega

theorem seven_le_compl_of_small_majority
    (hn : Fintype.card Q < 24) (hp : S_xy x y ≠ Set.univ)
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    7 ≤ cardSet (S_xy x y)ᶜ := by
  by_contra! ht
  have hy : y ∉ H_x x := fun he => hp (Set.eq_univ_iff_forall.mpr he)
  have hh := two_le_H_of_proper hp
  have h₁ := proper_majority_stabilizer_card h hp
  have h₂ := cardSet_fixedSetStabilizer_le_compl hp
  have h₃ := cardSet_H_x_le_half_compl_S_xy hy
  obtain ⟨k, hk⟩ := stabilizer_dvd_aux x y
  obtain ⟨t, he⟩ := cardSet_H_x_dvd_compl_S_xy x y
  have both : cardSet (fixedSetStabilizer x y) = 6 ∧ cardSet (S_xy x y)ᶜ = 6 := by
    rcases (show cardSet (H_x x) = 2 ∨ cardSet (H_x x) = 3 by omega) with ha | ha <;>
      rw [ha] at hk he <;> omega
  have hb := four_compl_le_of_stabilizer_eq h (both.1.trans both.2.symm)
  omega

theorem five_eighths_small (hn : Fintype.card Q < 22) (hp : S_xy x y ≠ Set.univ) :
    8 * cardSet (S_xy x y) < 5 * Fintype.card Q := by
  classical
  have hn' : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨1⟩
  by_cases h : Fintype.card Q < 2 * cardSet (S_xy x y)
  · have ht := seven_le_compl_of_small_majority (by omega) hp h
    have hh := two_le_H_of_proper hp
    have hi : 7 * cardSet (H_x x) < Fintype.card Q :=
      lt_of_not_ge (fun he => h.not_ge (half_of_index_le_seven he hp))
    obtain ⟨t, he⟩ := cardSet_H_x_dvd_compl_S_xy x y
    rw [show cardSet (H_x x) = 2 by omega] at he
    have hsum : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
      simpa only [Set.mem_compl_iff, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
    omega
  · omega

theorem half_of_order_le_nineteen
    (hn : Fintype.card Q ≤ 19) (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) ≤ Fintype.card Q := by
  by_contra! h
  have hy : y ∉ H_x x := fun he => hp (Set.eq_univ_iff_forall.mpr he)
  have hh := two_le_H_of_proper hp
  have hclique {t u v : Q} (ht : t ∉ H_x x) (hu : Assoc x t u) (hv : Assoc x t v) :
      Assoc x u v := by
    by_contra hw
    have h₁ := six_H_le_of_incompatible ht hu hv hw
    have h₂ := five_eighths_small (x := x) (y := t) (by omega)
      (fun e => ht (Set.eq_univ_iff_forall.mp e))
    omega
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_mul_associating h t
  by_cases hm : u ∈ H_x x
  · have hl : u⁻¹ ∈ fixedSetStabilizer x y :=
      fun w => mem_S_xy_mul_H_x_iff y w (H_x_inv_mem hm)
    simpa [S_xy] using (stabilizer_inv_mul_iff hl v).mpr hv
  · exact hclique hm (assoc_swap23 hu) ((assoc_mul_self_iff x u v).mpr (hclique hy hu hv))

theorem half_of_order_le_seventeen
    (hn : Fintype.card Q ≤ 17) (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) ≤ Fintype.card Q :=
  half_of_order_le_nineteen (by omega) hp

end MoufangAssoc

#print axioms MoufangAssoc.half_of_order_le_nineteen
#print axioms MoufangAssoc.five_eighths_small
