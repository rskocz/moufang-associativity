import Majority
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Strict associativity bound in odd order

The left Bol identity puts every power of a left translation back among
the left translations. In odd order this makes squaring a bijection.
For a failing third input w, the map s ↦ (s * w) * s then sends the
associating set injectively into its complement.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q]

theorem pow_L_is_translation (x : Q) (n : ℕ) : ∃ y : Q, L x ^ n = L y := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp⟩
  | one => exact ⟨x, by simp⟩
  | more n ih _ =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨x * y * x, ?_⟩
    rw [pow_succ, pow_succ' (L x) n, hy, L_bol]

variable [Fintype Q]

/-- A half-power of a translation of even order would be a nonidentity
involution with no fixed point on a set of odd cardinality. -/
theorem odd_orderOf_L (hodd : Odd (Fintype.card Q)) (x : Q) :
    Odd (orderOf (L x)) := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have hkpos : 0 < k := by
    have := orderOf_pos (L x)
    omega
  have hinv : (L x ^ k) ^ 2 ^ 1 = 1 := by
    rw [pow_one, ← pow_mul, mul_two, ← hk, pow_orderOf_eq_one]
  have hnd : ¬ 2 ∣ Fintype.card Q := by
    obtain ⟨m, hm⟩ := hodd
    omega
  obtain ⟨w, hw⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hnd hinv
  obtain ⟨y, hy⟩ := pow_L_is_translation x k
  rw [hy, L_apply] at hw
  have hy1 : y = 1 := mul_right_cancel (hw.trans (MoufangLoop.one_mul w).symm)
  rw [hy1, L_one] at hy
  have := orderOf_le_of_pow_eq_one hkpos hy
  omega

/-- Squaring on any finite Moufang loop of odd order is a bijection. -/
theorem square_bijective_of_odd (hodd : Odd (Fintype.card Q)) :
    Function.Bijective (fun x : Q => x * x) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x
  obtain ⟨k, hk⟩ := odd_orderOf_L hodd x
  obtain ⟨y, hy⟩ := pow_L_is_translation x (k + 1)
  have he : L y * L y = L x := by
    rw [← hy, ← pow_add, show k + 1 + (k + 1) = orderOf (L x) + 1 by omega,
      pow_succ, pow_orderOf_eq_one, _root_.one_mul]
  exact ⟨y, by simpa using congrArg (fun p : Equiv.Perm Q => p 1) he⟩

omit [Fintype Q] in
/-- The final right translation by w converts the sandwich into the
square of s * w. -/
theorem sandwich_injective_of_square
    (hsq : Function.Injective (fun s : Q => s * s)) (w : Q) :
    Function.Injective (fun s : Q => s * w * s) := by
  have he (s : Q) : s * w * s * w = (s * w) * (s * w) :=
    assoc_swap13 ((assoc_mul_self_iff w s w).mpr (assoc_self_outer w s))
  intro s t h
  apply mul_right_cancel (x := w)
  apply hsq
  exact (he s).symm.trans ((congrArg (· * w) h).trans (he t))

theorem strict_half_of_odd (hodd : Odd (Fintype.card Q)) (x y : Q)
    (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (S_xy x y) < Fintype.card Q := by
  classical
  obtain ⟨w, hw⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  let S := Finset.univ.filter (· ∈ S_xy x y)
  let f := fun s : Q => s * w * s
  have hi : Function.Injective f := sandwich_injective_of_square
    (square_bijective_of_odd hodd).1 w
  have hd : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro u hu hiu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hiu
    exact hw ((assoc_sandwich_iff (Finset.mem_filter.mp hs).2 w).mp
      (Finset.mem_filter.mp hu).2)
  have hc := Finset.card_le_univ (S ∪ S.image f)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi] at hc
  have he : cardSet (S_xy x y) = S.card := cardSet_eq_card_filter _
  obtain ⟨m, hm⟩ := hodd
  omega

/-- In odd order the associativity probability of a nonassociative
Moufang loop is strictly below the extremal value. -/
theorem ahmadidelir_conjecture_strict_of_odd (hodd : Odd (Fintype.card Q))
    (hnonassoc : ¬ IsAssociative Q) : assocProb Q < 43 / 64 :=
  half_size_counting_strict hnonassoc (strict_half_of_odd hodd)

end MoufangAssoc

#print axioms MoufangAssoc.ahmadidelir_conjecture_strict_of_odd
