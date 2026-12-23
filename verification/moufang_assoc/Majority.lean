import Saturation

/-!
# A proper majority forces a nontrivial translation symmetry

If more than half of the third inputs associate with x and y, the companion
permutation B of their inner mapping preserves every translate S t of
their fixed set S. This gives a distinguished nontrivial subloop of S.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q] {x y : Q}

theorem assoc_mul_right_self_iff (x y z : Q) :
    Assoc x y (z * y) ↔ Assoc x y z := by
  have hi (w : Q) : Assoc x y w ↔ Assoc x y⁻¹ w⁻¹ :=
    ⟨fun h => assoc_inv_right (assoc_inv_mid h), fun h => by
      simpa using assoc_inv_right (assoc_inv_mid h)⟩
  rw [hi (z * y), mul_inv_rev, assoc_mul_self_iff, ← hi]

theorem assoc_sandwich_iff {a : Q} (ha : Assoc x y a) (w : Q) :
    Assoc x y (a * w * a) ↔ Assoc x y w := by
  rw [assoc_iff_Fmap_fix, F_sandwich, (assoc_iff_Fmap_fix _ _ _).mp ha,
    assoc_iff_Fmap_fix]
  exact ⟨fun e => mul_left_cancel (mul_right_cancel e), fun e => by rw [e]⟩

theorem Bmap_mul_fixed {a : Q} (ha : Assoc x y a) (w : Q) :
    Bmap x y (a * w) = a * Bmap x y w := by
  simp only [Bmap, Equiv.Perm.mul_apply, R_apply]
  rw [← pseudo_mul, (assoc_iff_Fmap_fix _ _ _).mp ha]

theorem Bmap_preserves_assoc (x y w : Q) :
    Assoc x y (Bmap x y w) ↔ Assoc x y w := by
  have hxy (t : Q) : Assoc x (x * y) t ↔ Assoc x y t :=
    ⟨fun ha => assoc_swap23 ((assoc_mul_self_iff t x y).mp (assoc_cycle2 ha) |>
       assoc_swap12), fun ha => assoc_cycle ((assoc_mul_self_iff t x y).mpr (assoc_cycle2 ha))⟩
  have hr (t : Q) : Assoc x y (t * (x * y)) ↔ Assoc x y t := by
    rw [← hxy, assoc_mul_right_self_iff, hxy]
  rw [Bmap_eq_R]
  simp only [Equiv.Perm.mul_apply, R_symm_apply, R_apply]
  rw [← hr, inv_mul_cancel_right]
  have hx (t : Q) : Assoc x y (t * x) ↔ Assoc x y t :=
    ⟨fun ha => assoc_swap12 ((assoc_mul_right_self_iff y x t).mp (assoc_swap12 ha)),
     fun ha => assoc_swap12 ((assoc_mul_right_self_iff y x t).mpr (assoc_swap12 ha))⟩
  rw [hx, assoc_mul_right_self_iff]

/-- The right translation by a product of fixed elements is a product of
two sandwiches and two inverse left translations. -/
theorem assoc_mul_two_fixed_iff {a b : Q} (ha : Assoc x y a) (hb : Assoc x y b)
    (w : Q) :
    Assoc x y (w * (a * b)) ↔ Assoc x y (a⁻¹ * (b⁻¹ * w)) := by
  have e : w * (a * b) = b * ((a * (a⁻¹ * (b⁻¹ * w)) * a)) * b := by
    rw [mul_inv_cancel_left, ← MoufangLoop.moufang, mul_inv_cancel_left]
  rw [e, assoc_sandwich_iff hb, assoc_sandwich_iff ha]

/-- The subloop of all right translation symmetries of the fixed set. -/
def fixedSetStabilizer (x y : Q) : Set Q := {a | ∀ w, Assoc x y (w * a) ↔ Assoc x y w}

theorem stabilizer_subset_fixed :
    fixedSetStabilizer x y ⊆ S_xy x y := by
  intro u hu
  simpa [S_xy] using (hu 1).mpr (assoc_one_right _ _)

theorem stabilizer_one : (1 : Q) ∈ fixedSetStabilizer x y := fun w => by simp

theorem stabilizer_inv {a : Q} (ha : a ∈ fixedSetStabilizer x y) :
    a⁻¹ ∈ fixedSetStabilizer x y := by
  intro w
  simpa using (ha (w * a⁻¹)).symm

theorem stabilizer_inv_mul_iff {a : Q} (ha : a ∈ fixedSetStabilizer x y) (w : Q) :
    Assoc x y (a⁻¹ * w) ↔ Assoc x y w := by
  have hi (u : Q) : Assoc x y u ↔ Assoc x y u⁻¹ :=
    ⟨assoc_inv_right, fun h => by simpa using assoc_inv_right h⟩
  rw [hi (a⁻¹ * w), mul_inv_rev, inv_inv, ha, ← hi]

theorem stabilizer_mul {a b : Q} (ha : a ∈ fixedSetStabilizer x y)
    (hb : b ∈ fixedSetStabilizer x y) : a * b ∈ fixedSetStabilizer x y := by
  intro w
  rw [assoc_mul_two_fixed_iff (stabilizer_subset_fixed ha) (stabilizer_subset_fixed hb),
    stabilizer_inv_mul_iff ha, stabilizer_inv_mul_iff hb]

theorem stabilizer_contains_companion (x y : Q) :
    compC x y ∈ fixedSetStabilizer x y := by
  intro w
  obtain ⟨v, rfl⟩ := (Fmap x y).surjective w
  change Assoc x y (Bmap x y v) ↔ Assoc x y (Fmap x y v)
  rw [Bmap_preserves_assoc, assoc_iff_Fmap_fix, assoc_iff_Fmap_fix]
  exact ((Fmap x y).injective.eq_iff).symm

/-- Elements associating with every pair whose multiplication takes
place entirely within the fixed set. -/
def fixedPairAdjoint (x y : Q) : Set Q :=
  {d | ∀ s t, Assoc x y s → Assoc x y t → Assoc x y (s * t) → Assoc s t d}

theorem fixedPairAdjoint_one : (1 : Q) ∈ fixedPairAdjoint x y :=
  fun s t _ _ _ => assoc_one_right s t

theorem fixedPairAdjoint_inv {d : Q} (hd : d ∈ fixedPairAdjoint x y) :
    d⁻¹ ∈ fixedPairAdjoint x y :=
  fun s t hs ht hst => assoc_inv_right (hd s t hs ht hst)

theorem fixedPairAdjoint_subset_fixed : fixedPairAdjoint x y ⊆ S_xy x y := by
  intro d hd
  have hxy : Assoc x y (x * y) :=
    assoc_swap12 ((assoc_mul_self_iff y x y).mpr (assoc_self_outer y x))
  exact hd x y (assoc_self_outer x y) (assoc_self_right x y) hxy

theorem fixedPairAdjoint_contains_companion (x y : Q) :
    compC x y ∈ fixedPairAdjoint x y := by
  intro s t hs ht hst
  have e := pseudo_mul x y s t
  rw [(assoc_iff_Fmap_fix _ _ _).mp hs, (assoc_iff_Fmap_fix _ _ _).mp ht,
    (assoc_iff_Fmap_fix _ _ _).mp hst] at e
  exact e.symm

theorem fixedPairAdjoint_preserves_fixed {s d : Q} (hs : Assoc x y s)
    (hd : d ∈ fixedPairAdjoint x y) : Assoc x y (s * d) := by
  have hc : Assoc x y (compC x y) :=
    fixedPairAdjoint_subset_fixed (fixedPairAdjoint_contains_companion _ _)
  have hsc := (stabilizer_contains_companion x y s).mpr hs
  have hsd := assoc_swap23 (hd s _ hs hc hsc)
  have e := pseudo_mul x y s d
  rw [(assoc_iff_Fmap_fix _ _ _).mp hs,
    (assoc_iff_Fmap_fix _ _ _).mp (fixedPairAdjoint_subset_fixed hd), ← hsd] at e
  exact (assoc_iff_Fmap_fix _ _ _).mpr (mul_right_cancel e.symm)

theorem fixedPairAdjoint_subset_stabilizer :
    fixedPairAdjoint x y ⊆ fixedSetStabilizer x y := by
  intro d hd w
  refine ⟨fun ha => ?_, fun ha => fixedPairAdjoint_preserves_fixed ha hd⟩
  simpa using fixedPairAdjoint_preserves_fixed ha (fixedPairAdjoint_inv hd)

/-- A commutator from a multiplication within the fixed set also lies
in the fixed set. Use three sandwiches to avoid assuming closure. -/
theorem companion_mem_of_assoc {s t : Q} (hs : Assoc x y s) (ht : Assoc x y t)
    (hst : Assoc x y (s * t)) : Assoc x y (compC s t) := by
  have e : (L (s * t) * R (s * t)) (compC s t) =
      (L s * R s) ((L t * R t) 1) := by
    have heb := Fmap_Bmap_autotopism s t 1 1
    rw [← Bmap_eq_R, Fmap_one, MoufangLoop.one_mul, MoufangLoop.one_mul] at heb
    have hB : Bmap s t 1 = compC s t := by
      simp [Bmap]
    rw [hB, mul_assoc] at heb
    rw [heb]
    exact (L (s * t) * R (s * t)).apply_symm_apply ((L s * R s) ((L t * R t) 1))
  rw [← assoc_sandwich_iff hst, flexible]
  change Assoc x y ((L (s * t) * R (s * t)) (compC s t))
  rw [e]
  simp only [Equiv.Perm.mul_apply, L_apply, R_apply]
  rw [← flexible, ← flexible, assoc_sandwich_iff hs, assoc_sandwich_iff ht]
  exact assoc_one_right _ _

theorem fixedPairAdjoint_mul {d e : Q} (hd : d ∈ fixedPairAdjoint x y)
    (he : e ∈ fixedPairAdjoint x y) : d * e ∈ fixedPairAdjoint x y := by
  intro s t hs ht hst
  have hc := companion_mem_of_assoc hs ht hst
  have hdc := fixedPairAdjoint_preserves_fixed hc hd
  have ha := assoc_cycle (he _ d hc (fixedPairAdjoint_subset_fixed hd) hdc)
  have h := pseudo_mul s t d e
  rw [(assoc_iff_Fmap_fix _ _ _).mp (hd s t hs ht hst),
    (assoc_iff_Fmap_fix _ _ _).mp (he s t hs ht hst), ← ha] at h
  exact (assoc_iff_Fmap_fix _ _ _).mpr (mul_right_cancel h.symm)

theorem fixedPairAdjoint_assoc {d e f : Q} (hd : d ∈ fixedPairAdjoint x y)
    (he : e ∈ fixedPairAdjoint x y) (hf : f ∈ fixedPairAdjoint x y) :
    Assoc d e f :=
  hf d e (fixedPairAdjoint_subset_fixed hd) (fixedPairAdjoint_subset_fixed he)
    (fixedPairAdjoint_preserves_fixed (fixedPairAdjoint_subset_fixed hd) he)

variable [Fintype Q]

theorem exists_mul_associating (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (t : Q) :
    ∃ a b, Assoc x y a ∧ Assoc x y b ∧ a * b = t := by
  classical
  let S := Finset.univ.filter (· ∈ S_xy x y)
  have hs : S.card = cardSet (S_xy x y) := (cardSet_eq_card_filter _).symm
  have hd : ¬ Disjoint S (S.image (t * ·)) := by
    intro he
    have hc := Finset.card_le_univ (S ∪ S.image (t * ·))
    rw [Finset.card_union_of_disjoint he,
      Finset.card_image_of_injective _ (fun _ _ eq => mul_left_cancel eq), hs] at hc
    omega
  obtain ⟨a, ha, hb⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨_, _, (Finset.mem_filter.mp ha).2, assoc_inv_right (Finset.mem_filter.mp hu).2,
    MoufangLoop.mul_inv_cancel_right t u⟩

theorem proper_majority_companion_ne_one
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (hp : S_xy x y ≠ Set.univ) :
    compC x y ≠ 1 := by
  intro hc
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_associating h t
  have he := pseudo_mul x y a b
  rw [hc, MoufangLoop.mul_one, MoufangLoop.mul_one,
    (assoc_iff_Fmap_fix _ _ _).mp ha, (assoc_iff_Fmap_fix _ _ _).mp hb] at he
  exact (assoc_iff_Fmap_fix _ _ _).mpr he.symm

/-- The companion permutation is a simultaneous symmetry of all right
translates of the fixed set. -/
theorem Bmap_preserves_all_right_translates
    (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (w t : Q) :
    Assoc x y (Bmap x y w * t) ↔ Assoc x y (w * t) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_associating h t
  rw [assoc_mul_two_fixed_iff ha hb, assoc_mul_two_fixed_iff ha hb,
    ← Bmap_mul_fixed (assoc_inv_right hb), ← Bmap_mul_fixed (assoc_inv_right ha),
    Bmap_preserves_assoc]

theorem Bmap_displacement_fixed (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (t : Q) :
    Assoc x y (Bmap x y t * t⁻¹) := by
  rw [Bmap_preserves_all_right_translates h, mul_inv_self]
  exact assoc_one_right _ _

theorem Bmap_shift_iff (h : Fintype.card Q < 2 * cardSet (S_xy x y)) (t w : Q) :
    Assoc x y (w * (Bmap x y t)⁻¹) ↔ Assoc x y (w * t⁻¹) := by
  constructor
  · intro ha
    have e := Bmap_mul_fixed ha t
    rw [inv_mul_cancel_right] at e
    have he := (Bmap_preserves_all_right_translates h
      (w * (Bmap x y t)⁻¹ * t) t⁻¹).mpr
    rw [e, MoufangLoop.mul_inv_cancel_right] at he
    exact he ha
  · intro ha
    have hh := (Bmap_preserves_all_right_translates h ((Bmap x y)⁻¹ w) t⁻¹).mp
    rw [show Bmap x y ((Bmap x y)⁻¹ w) = w from Equiv.apply_symm_apply _ _] at hh
    have he := Bmap_mul_fixed (hh ha) t
    rw [inv_mul_cancel_right, show Bmap x y ((Bmap x y)⁻¹ w) = w from
      Equiv.apply_symm_apply _ _] at he
    have e := congrArg (· * (Bmap x y t)⁻¹) he
    rw [MoufangLoop.mul_inv_cancel_right] at e
    rw [e]
    exact hh ha

end MoufangAssoc
