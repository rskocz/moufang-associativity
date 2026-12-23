import Majority

/-!
# Weighting the nonassociating pairs at a fixed first input

Among ordered pairs `(y,z)` with `¬ Assoc x y z`, each loop element occurs
equally often in the positions `y`, `z` and `y * z`. This follows by swapping
the two inputs and by applying left translation to the second input.
-/

namespace MoufangAssoc

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

/-- A lower bound on the three weights of every nonassociating pair gives
a lower bound on the sum of weights counted with their multiplicities. -/
theorem link_weight (x : Q) (w : Q → ℕ) (m : ℕ)
    (hw : ∀ y z, ¬ Assoc x y z → m ≤ w y + w z + w (y * z)) :
    m * (∑ y : Q, cardSet (S_xy x y)ᶜ) ≤
      3 * ∑ y : Q, cardSet (S_xy x y)ᶜ * w y := by
  classical
  let f (y z : Q) (v : ℕ) := if ¬ Assoc x y z then v else 0
  have row (y : Q) (v : ℕ) : (∑ z : Q, f y z v) = cardSet (S_xy x y)ᶜ * v := by
    rw [cardSet_eq_card_filter]
    simp only [f, S_xy, Set.mem_compl_iff, Set.mem_ofPred_eq, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul]
  have swap : (∑ y : Q, ∑ z : Q, f y z (w z)) = ∑ y : Q, cardSet (S_xy x y)ᶜ * w y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← row]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h : Assoc x z y ↔ Assoc x y z := ⟨assoc_swap23, assoc_swap23⟩
    simp only [f, h]
  have prod : (∑ y : Q, ∑ z : Q, f y z (w (y * z))) =
      ∑ y : Q, cardSet (S_xy x y)ᶜ * w y := by
    rw [← swap]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Fintype.sum_equiv (L y) _ _ fun z => ?_
    simp only [f, L_apply, assoc_mul_self_iff]
  calc
    _ = ∑ y : Q, ∑ z : Q, f y z m := by
      simp only [row, ← Finset.sum_mul]
      exact Nat.mul_comm _ _
    _ ≤ ∑ y : Q, ∑ z : Q, (f y z (w y) + f y z (w z) + f y z (w (y * z))) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
      by_cases h : Assoc x y z
      · simp [f, h]
      · simpa only [f, ite_eq_left h] using hw y z h
    _ = _ := by
      simp only [Finset.sum_add_distrib, prod, swap, row]
      omega

end MoufangAssoc

#print axioms MoufangAssoc.link_weight
