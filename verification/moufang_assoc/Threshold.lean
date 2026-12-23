import Reduction
import SmallIndex

/-!
A counting target weaker than the usual half-size hypothesis. The measured
row weight depends on the size of the adjoint subloop for that row.
-/

namespace MoufangAssoc.Research

private theorem ratio (k b n : ℕ) (hk : 4 ≤ k) (hn : 8 < n)
    (hnk : 2 * k ≤ n) (hb : 8 * b < 5 * k)
    (hi : k = 5 → 2 * b ≤ k) :
    21 * n * k * k < 64 * (n - 1) * (k - 1) * (k - b) := by
  by_cases hbig : 12 ≤ k
  · have h1 : 23 * n ≤ 24 * (n - 1) := by omega
    have h2 : 11 * k ≤ 12 * (k - 1) := by omega
    have h3 : 3 * k ≤ 8 * (k - b) := by omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have pos : 0 < n * k * k := by positivity
    nlinarith only [h, pos]
  have : b ≤ 6 := by omega
  interval_cases k <;> interval_cases b <;> norm_num at ⊢ <;> omega

private theorem row_weight (n h s : ℕ) (hn : 8 < n) (hh : 2 ≤ h)
    (h4 : 4 * h ≤ n) (dh : h ∣ n) (ds : h ∣ s)
    (small : 8 * s < 5 * n) (five : 5 * h = n → 2 * s ≤ n) :
    21 * n ^ 3 < 64 * (n - 1) * (n - h) * (n - s) := by
  obtain ⟨k, hk⟩ := dh
  obtain ⟨b, hb⟩ := ds
  have hp : 0 < h := by omega
  have h1 : 4 ≤ k := Nat.le_of_mul_le_mul_left (by simpa [hk, Nat.mul_comm] using h4) hp
  have h2 : 2 * k ≤ n := by rw [hk]; exact Nat.mul_le_mul_right k hh
  have h3 : 8 * b < 5 * k := Nat.lt_of_mul_lt_mul_left (by
    rw [hk, hb] at small
    show h * (8 * b) < h * (5 * k)
    rw [mul_left_comm h, mul_left_comm h 5]; exact small)
  have h5 : k = 5 → 2 * b ≤ k := by
    intro e
    have f := five (by rw [hk, e, Nat.mul_comm])
    rw [hk, hb, mul_left_comm] at f
    exact Nat.le_of_mul_le_mul_left f hp
  have hh' := Nat.mul_lt_mul_of_pos_right (ratio k b n h1 hn h2 h3 h5) (show 0 < h ^ 2 by positivity)
  have e : n - h = h * (k - 1) := by rw [hk, Nat.mul_sub, mul_one]
  have f : n - s = h * (k - b) := by rw [hk, hb, Nat.mul_sub]
  rw [e, f]
  rw [hk] at hh' ⊢
  nlinarith only [hh']

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

/-- Trivial nucleus excludes equality at index eight. -/
theorem card_gt_eight (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1}) :
    8 < Fintype.card Q := by
  classical
  have e : cardSet (Nucleus Q) = 1 := by
    rw [hN, cardSet_eq_card_filter]
    convert Finset.card_singleton (1 : Q) using 2
    ext x
    simp
  have h := cardSet_nucleus_le_eighth hn
  by_contra! h'
  exact hn (quotient_by_nucleus_exponent_two_abelian (id : Q → Q) (fun _ _ => rfl)
    Function.surjective_id (fun x => by rw [hN]; rfl) (by omega)).2.2.2

/-- If the failure count is large in every nonnuclear row it is large globally. -/
theorem strict_by_rows (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1})
    (rows : ∀ x : Q, x ∉ Nucleus Q →
      21 * Fintype.card Q ^ 3 < 64 * (Fintype.card Q - 1) *
       ∑ y : Q, cardSet (S_xy x y)ᶜ) : assocProb Q < 43 / 64 := by
  classical
  let n := Fintype.card Q
  have hn' : 8 < n := card_gt_eight hn hN
  let bad (x y : Q) := (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card
  let X := Finset.univ.filter (fun x : Q => x ∉ Nucleus Q)
  have eN : cardSet (Nucleus Q) = 1 := by
    rw [hN, cardSet_eq_card_filter]
    convert Finset.card_singleton (1 : Q) using 2
    ext x
    simp
  have cardX : X.card = n - 1 := by
    have e : cardSet (Nucleus Q) + X.card = n := by
      rw [cardSet_eq_card_filter]
      simpa [X, n] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset Q)) (p := fun x => x ∈ Nucleus Q)
    omega
  have row (x : Q) (hx : x ∈ X) :
      21 * n ^ 3 < 64 * (n - 1) * ∑ y : Q, bad x y := by
    have eq (y : Q) : cardSet (S_xy x y)ᶜ = bad x y := by
      rw [cardSet_eq_card_filter]
      congr 1
    simpa only [eq] using rows x (Finset.mem_filter.mp hx).2
  have posX : X.Nonempty := Finset.card_pos.mp (by omega)
  have tot : (n - 1) * (21 * n ^ 3) < (n - 1) * (64 * ∑ x : Q, ∑ y : Q, bad x y) := by
    calc
      _ = ∑ _ ∈ X, 21 * n ^ 3 := by simp [cardX]
      _ < ∑ x ∈ X, 64 * (n - 1) * ∑ y : Q, bad x y :=
        Finset.sum_lt_sum_of_nonempty posX row
      _ ≤ ∑ x : Q, 64 * (n - 1) * ∑ y : Q, bad x y :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hbad := Nat.lt_of_mul_lt_mul_left tot
  let good := Finset.univ.filter (fun t : Q × Q × Q => Assoc t.1 t.2.1 t.2.2)
  have e : good.card + (∑ x : Q, ∑ y : Q, bad x y) = n ^ 3 := by
    have eq : (Finset.univ.filter (fun t : Q × Q × Q => ¬ Assoc t.1 t.2.1 t.2.2)).card =
        ∑ x : Q, ∑ y : Q, bad x y := by
      rw [Finset.card_filter]
      simp_rw [Fintype.sum_prod_type]
      congr 1; ext x; congr 1; ext y
      exact (Finset.card_filter _ _).symm
    rw [← eq]
    simpa [good, n, Fintype.card_prod, pow_three, mul_assoc] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Q × Q × Q)))
        (p := fun t => Assoc t.1 t.2.1 t.2.2)
  have hgood : 64 * good.card < 43 * n ^ 3 := by omega
  have hnq : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hcast : (64 : ℚ) * good.card < 43 * (n : ℚ) ^ 3 := by exact_mod_cast hgood
  have eg : assocProb Q = (good.card : ℚ) / (n : ℚ)^3 := by unfold assocProb; congr 2
  rw [eg, div_lt_iff₀ (by positivity)]
  linarith

/-- A large overall probability forces some large proper fixed set.
The index-five case is separated to make the arithmetic explicit. -/
theorem five_eighths_aux (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1})
    (prob : 43 / 64 ≤ assocProb Q)
    (five : ∀ x y : Q, 5 * cardSet (H_x x) = Fintype.card Q →
      S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q) :
    ∃ x y : Q, S_xy x y ≠ Set.univ ∧ 5 * Fintype.card Q ≤ 8 * cardSet (S_xy x y) := by
  classical
  by_contra! small
  let n := Fintype.card Q
  have hn' : 8 < n := card_gt_eight hn hN
  let bad (x y : Q) := (Finset.univ.filter (fun z : Q => ¬ Assoc x y z)).card
  have eN : cardSet (Nucleus Q) = 1 := by
    rw [hN, cardSet_eq_card_filter]
    convert Finset.card_singleton (1 : Q) using 2
    ext x
    simp
  apply prob.not_gt
  apply strict_by_rows hn hN
  intro x hx'
  have eq (y : Q) : cardSet (S_xy x y)ᶜ = bad x y := by
    rw [cardSet_eq_card_filter]
    congr 1
  simp_rw [eq]
  let Y := Finset.univ.filter (fun y => y ∉ H_x x)
  have cardY : Y.card + cardSet (H_x x) = n := by
    rw [add_comm, cardSet_eq_card_filter]
    simpa [Y, n] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun y => y ∈ H_x x)
  obtain ⟨y, hy⟩ := not_forall.mp (show ¬ ∀ y, y ∈ H_x x from hx')
  obtain ⟨z, hz, least⟩ := Finset.exists_min_image Y (bad x)
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hp : S_xy x z ≠ Set.univ := fun e =>
    (Finset.mem_filter.mp hz).2 fun t => Set.eq_univ_iff_forall.mp e t
  have nh := cardSet_nucleus_le_half_H_x hx'
  have wt := row_weight n (cardSet (H_x x)) (cardSet (S_xy x z)) hn' (by omega)
    (cardSet_H_x_le_quarter hx') (cardSet_H_x_dvd x) (cardSet_H_x_dvd_S_xy x z)
    (small x z hp) (fun e => five x z e hp)
  have e : cardSet (S_xy x z) + bad x z = n := by
    rw [cardSet_eq_card_filter]
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun t => Assoc x z t)
    rw [Finset.card_univ] at hc
    convert hc using 2; congr 1
  have low : Y.card * bad x z ≤ ∑ y : Q, bad x y := by
    calc
      _ = ∑ _ ∈ Y, bad x z := by simp
      _ ≤ ∑ y ∈ Y, bad x y := Finset.sum_le_sum least
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [show n - cardSet (H_x x) = Y.card by omega,
      show n - cardSet (S_xy x z) = bad x z by omega, mul_assoc] at wt
  exact lt_of_lt_of_le wt (Nat.mul_le_mul_left _ low)

theorem five_eighths (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1})
    (prob : 43 / 64 ≤ assocProb Q) :
    ∃ x y : Q, S_xy x y ≠ Set.univ ∧ 5 * Fintype.card Q ≤ 8 * cardSet (S_xy x y) :=
  five_eighths_aux hn hN prob (fun _ _ => half_of_index_five)

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.five_eighths
