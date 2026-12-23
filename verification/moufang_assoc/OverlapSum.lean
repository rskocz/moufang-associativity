import SquareOverlap

/-! # Summing the overlaps over all multipliers -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y a : Q}

theorem overlap_sum (x y : Q) :
    ∑ a : Q, cardSet (overlap x y a) = cardSet (S_xy x y)ᶜ * cardSet (S_xy x y)ᶜ := by
  classical
  let f (t : Q) := if Assoc x y t then 0 else 1
  have s : ∑ t, f t = cardSet (S_xy x y)ᶜ := by
    rw [cardSet_eq_card_filter]
    simp only [f, S_xy, Set.mem_compl_iff, Set.mem_ofPred_eq, ← ite_not (Assoc x y _),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have row (a : Q) : cardSet (overlap x y a) = ∑ z, f z * f (a*z) := by
    rw [cardSet_eq_card_filter]
    have cnt : (∑ z : Q, if z ∈ overlap x y a then 1 else 0) =
        (Finset.univ.filter (· ∈ overlap x y a)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← cnt]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : Assoc x y z <;> by_cases k : Assoc x y (a*z) <;> simp [h,k,f,overlap]
  simp_rw [row]
  rw [Finset.sum_comm]
  have r (z : Q) : (∑ a : Q, f (a*z)) = cardSet (S_xy x y)ᶜ :=
    (Fintype.sum_equiv (R z) _ f (fun _ => rfl)).trans s
  simp_rw [← Finset.mul_sum, r, ← Finset.sum_mul, s]

omit [Fintype Q] in
theorem overlap_stable (h : a ∈ fixedSetStabilizer x y) :
    overlap x y a = (S_xy x y)ᶜ := by
  have hl (z : Q) : Assoc x y (a*z) ↔ Assoc x y z := by
    simpa using stabilizer_inv_mul_iff (stabilizer_inv h) z
  ext z
  simp [overlap, S_xy, hl]

def SmallOverlap (x y : Q) : Set Q :=
  {a | 3 * cardSet (overlap x y a) < cardSet (S_xy x y)ᶜ}

theorem small_overlap_many (hp : S_xy x y ≠ Set.univ) :
    Fintype.card Q + 2 * cardSet (fixedSetStabilizer x y) ≤
      3 * cardSet (S_xy x y)ᶜ + cardSet (SmallOverlap x y) := by
  classical
  let m := cardSet (S_xy x y)ᶜ
  let K := fixedSetStabilizer x y
  let U := SmallOverlap x y
  have hm : 0 < m := by
    obtain ⟨t, ht⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
    unfold m
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  have per (a : Q) :
      m + (if a ∈ K then 2*m else 0) ≤
      3 * cardSet (overlap x y a) + (if a ∈ U then m else 0) := by
    by_cases h : a ∈ K
    · rw [ite_eq_left h, overlap_stable h]
      unfold m
      omega
    rw [ite_eq_right h]
    by_cases u : a ∈ U
    · rw [ite_eq_left u]; omega
    · rw [ite_eq_right u]
      exact (le_of_not_gt u).trans (Nat.le_add_right _ _)
  have count (S : Set Q) (k : ℕ) :
      (∑ a : Q, if a ∈ S then k else 0) = cardSet S * k := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, cardSet_eq_card_filter]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => per a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, count, count, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Finset.mul_sum, overlap_sum] at bound
  apply Nat.le_of_mul_le_mul_right _ hm
  unfold U K m at *
  nlinarith only [bound]

def LeastFailure (x y : Q) : Prop :=
  ∀ u v : Q, S_xy u v ≠ Set.univ → cardSet (S_xy x y)ᶜ ≤ cardSet (S_xy u v)ᶜ

theorem small_overlap_square (h : LeastFailure x y) (hu : a ∈ SmallOverlap x y)
    (ha : Assoc x y (a*a)) : a*a ∈ H_x (compC x y) := by
  suffices e : S_xy (compC x y) (a*a) = Set.univ from Set.eq_univ_iff_forall.mp e
  by_contra he
  exact (not_lt.mpr ((h _ _ he).trans (square_bad_bound ha))) hu

end MoufangAssoc.Research
