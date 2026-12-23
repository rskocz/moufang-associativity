import Tiny
import Threshold
import StrongTriangle
import Weighted

/-!
# A two-thirds threshold from a weighted count

At a fixed first entry x, put n = |Q| and h = |H_x|. The failure degree
d(y) counts the nonassociating choices for the third entry. A bad pair
y,z satisfies d(y)+d(z)+d(yz) ≥ n+2h. If each positive degree is at least
n/3, truncate the surplus 3d(y)-n at 6h before counting it with weight
d(y). This limits the contribution of high degrees.
-/

namespace MoufangAssoc.Research

private theorem capped (d n h : ℕ) (hd : n ≤ 3 * d) :
    3 * d * min (3 * d - n) (6 * h) + (n + 6 * h) * n ≤
    3 * (n + 6 * h) * d := by
  rcases le_total (3 * d - n) (6 * h) with he | he
  · rw [min_eq_left he]
    have e := Nat.sub_add_cancel hd
    have f := Nat.mul_le_mul_right (3 * d - n) (show 3 * d ≤ n + 6 * h by omega)
    nlinarith only [f, congrArg (fun t : ℕ => (n + 6 * h) * t) e]
  · rw [min_eq_right he]
    nlinarith [Nat.mul_le_mul_left n (show n + 6 * h ≤ 3 * d by omega)]

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

theorem capped_row (x : Q)
    (small : ∀ y : Q, S_xy x y ≠ Set.univ →
      3 * cardSet (S_xy x y) ≤ 2 * Fintype.card Q) :
    let n := Fintype.card Q
    let h := cardSet (H_x x)
    (n + 6 * h) * n * (n - h) ≤ 3 * (n + 4 * h) * ∑ y : Q, cardSet (S_xy x y)ᶜ := by
  classical
  intro n h
  let d (y : Q) := cardSet (S_xy x y)ᶜ
  let w (y : Q) := min (3 * d y - n) (6 * h)
  have triple (y z : Q) (hyz : ¬ Assoc x y z) : 6 * h ≤ w y + w z + w (y * z) := by
    have ht : n + 2 * h ≤ d y + d z + d (y * z) := strong_triangle hyz
    unfold w
    omega
  have low : 6 * h * (∑ y : Q, d y) ≤ 3 * ∑ y : Q, d y * w y :=
    link_weight x w _ triple
  have each (y : Q) :
      3 * (d y * w y) + (if y ∉ H_x x then (n + 6 * h) * n else 0)
        ≤ 3 * (n + 6 * h) * d y := by
    by_cases hy : y ∈ H_x x
    · simp only [not_true_eq_false, hy, ite_false, add_zero]
      have he : d y = 0 := by
        unfold d
        rw [Set.eq_univ_iff_forall.mpr (show ∀ z, z ∈ S_xy x y from hy),
            Set.compl_univ, cardSet_eq_card_filter]
        simp
      simp [he]
    simp only [hy, ← mul_assoc]
    have hsmall := small y (fun e => hy (Set.eq_univ_iff_forall.mp e))
    have he : cardSet (S_xy x y) + d y = n := by
      unfold d n
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
      simpa only [Set.mem_compl_iff, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
    exact capped (d y) n h (by unfold n at *; omega)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun y _ => each y)
  have cardY : (Finset.univ.filter (fun y => y ∉ H_x x)).card = n - h := by
    unfold h n
    rw [cardSet_eq_card_filter]
    have e := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun y => y ∈ H_x x)
    rw [Finset.card_univ] at e
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, cardY] at hi
  change _ ≤ 3 * (n + 4 * h) * ∑ y : Q, d y
  nlinarith only [hi, low]

private theorem large_index_arithmetic (n h a : ℕ) (hn : 22 ≤ n) (hh : 2 ≤ h)
    (hi : 9 * h ≤ n) (dvd : h ∣ n)
    (e : (n + 6 * h) * n * (n - h) ≤ 3 * (n + 4 * h) * a) :
    21 * n ^ 3 < 64 * (n - 1) * a := by
  by_cases he : n = 22
  · have : h = 2 := by omega
    subst n h
    norm_num at e ⊢
    omega
  have main : 63 * n ^ 2 * (n + 4 * h) < 64 * (n - 1) * (n + 6 * h) * (n - h) := by
    suffices key : 63*n^2*(n+4*h) + 64*(n+6*h)*(n+h*n) <
        64*(n+6*h)*(n*n+h) by
      have eq : (n-1)*(n-h) + (n+h*n) = n*n+h := by
        nlinarith [congrArg (fun t : ℕ => t * (n-h))
          (Nat.sub_add_cancel (show 1 ≤ n by omega)),
          congrArg (fun t : ℕ => n * t) (Nat.sub_add_cancel (show h ≤ n by omega))]
      nlinarith only [key, congrArg (fun t : ℕ => 64*(n+6*h)*t) eq]
    by_cases hb : h = 2
    · subst h
      obtain ⟨k,hk⟩ := dvd
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 24 ≤ n by omega)
      rw [hr]
      ring_nf
      omega
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 3 ≤ h by omega)
      rw [hr,hs]
      ring_nf
      omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3 * (n + 4 * h))
  nlinarith only [Nat.mul_lt_mul_of_pos_right main (show 0 < n by omega),
    Nat.mul_le_mul_left (64 * (n - 1)) e]

private theorem half_when_few (x : Q) (hi : Fintype.card Q ≤ 8 * cardSet (H_x x))
    (small : ∀ y : Q, S_xy x y ≠ Set.univ →
      3 * cardSet (S_xy x y) ≤ 2 * Fintype.card Q) :
    ∀ y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q := by
  have clique {t u v : Q} (ht : t ∉ H_x x) (hu : Assoc x t u) (hv : Assoc x t v) :
      Assoc x u v := by
    by_contra h
    have := six_H_le_of_incompatible ht hu hv h
    have := small t (fun e => ht (Set.eq_univ_iff_forall.mp e))
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  intro y hp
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
  · exact clique hm (assoc_swap23 hu)
      ((assoc_mul_self_iff x u v).mpr (clique hy hu hv))

/-- A minimal remaining case must admit a proper fixed set larger than two thirds. -/
theorem two_thirds (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1})
    (prob : 43 / 64 ≤ assocProb Q) :
    ∃ x y : Q, S_xy x y ≠ Set.univ ∧ 2 * Fintype.card Q < 3 * cardSet (S_xy x y) := by
  classical
  by_contra! small
  let n := Fintype.card Q
  have hn' : 22 ≤ n := by
    by_contra! h
    obtain ⟨_, _, hp, high⟩ := five_eighths hn hN prob
    exact high.not_gt (five_eighths_small h hp)
  apply prob.not_gt
  apply strict_by_rows hn hN
  intro x hx
  let h := cardSet (H_x x)
  have nh : 4 * h ≤ n := cardSet_H_x_le_quarter hx
  have hh : 2 ≤ h := by
    have eN : cardSet (Nucleus Q) = 1 := by
      rw [hN, cardSet_eq_card_filter]
      convert Finset.card_singleton (1 : Q) using 2
      ext x
      simp
    have hlow := cardSet_nucleus_le_half_H_x hx
    unfold h
    omega
  have hd : h ∣ n := cardSet_H_x_dvd x
  by_cases hi : 9 * h ≤ n
  · exact large_index_arithmetic n h _ hn' hh hi hd (capped_row x (small x))
  have h8 : n ≤ 8 * h := by
    obtain ⟨k, hk⟩ := hd
    rcases le_or_gt k 8 with hle | hgt
    · rw [hk, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hle
    · have := Nat.mul_le_mul_left h (show 9 ≤ k by omega)
      omega
  let Y := Finset.univ.filter (fun y => y ∉ H_x x)
  have eY : Y.card + h = n := by
    unfold n h
    rw [add_comm, cardSet_eq_card_filter]
    simpa [Y] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Q)) (p := fun y => y ∈ H_x x)
  let d (y : Q) := cardSet (S_xy x y)ᶜ
  have hd (y : Q) (hy : y ∈ Y) : n ≤ 2 * d y := by
    have hp : S_xy x y ≠ Set.univ :=
      fun e => (Finset.mem_filter.mp hy).2 fun z => Set.eq_univ_iff_forall.mp e z
    have hh' := half_when_few x h8 (small x) y hp
    have he : cardSet (S_xy x y) + d y = n := by
      unfold d n
      rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
      simpa only [Set.mem_compl_iff, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
    change 2 * _ ≤ n at hh'
    omega
  have hsum : Y.card * n ≤ 2 * ∑ y : Q, d y := by
    calc
      _ = ∑ _ ∈ Y, n := by simp
      _ ≤ ∑ y ∈ Y, 2 * d y := Finset.sum_le_sum hd
      _ ≤ ∑ y : Q, 2 * d y := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  change 21 * n ^ 3 < 64 * (n - 1) * ∑ y : Q, d y
  have hl : 3 * n^2 ≤ 8 * ∑ y : Q, d y := by
    nlinarith only [hsum, Nat.mul_le_mul_right n (show 3 * n ≤ 4 * Y.card by omega)]
  nlinarith only [Nat.mul_le_mul_left (8 * (n-1)) hl,
    Nat.mul_lt_mul_of_pos_right (show 7*n < 8*(n-1) by omega) (show 0 < n^2 by positivity)]

end MoufangAssoc.Research
#print axioms MoufangAssoc.Research.two_thirds
