import BlockContradiction

/-! # A direct statement for multiplication tables -/
namespace MoufangAssoc.Research

open MoufangAssoc.Audit
universe u

/-- The sharp associativity bound and equality criterion for every finite
nonassociative Moufang loop. -/
theorem ahmadidelir_unconditional {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hn : ¬ IsAssociative Q) :
    assocProb Q ≤ 43 / 64 ∧ (assocProb Q = 43 / 64 ↔ Audit.QuotientIsCube Q) :=
  all_orders hn

/-- The same result for raw multiplication tables. Only the loop axioms,
one Moufang identity and nonassociativity are required. -/
theorem table_unconditional {L : Type u} [Mul L] [One L] [Fintype L]
    (unitL : ∀ a : L, 1 * a = a) (unitR : ∀ a : L, a * 1 = a)
    (left : ∀ a : L, Function.Bijective (fun b : L => a * b))
    (right : ∀ b : L, Function.Bijective (fun a : L => a * b))
    (mid : ∀ x y z : L, (x * y) * (z * x) = (x * (y * z)) * x)
    (hn : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    64 * count L ≤ 43 * Fintype.card L ^ 3 ∧
    (64 * count L = 43 * Fintype.card L ^ 3 ↔
      ∃ π : L → (Fin 3 → ZMod 2), (∀ x y, π (x * y) = π x + π y) ∧
        Function.Surjective π ∧ (∀ n, π n = 0 ↔ ∀ a b,
          (n * a) * b = n * (a * b) ∧ (a * n) * b = a * (n * b) ∧
          (a * b) * n = a * (b * n))) := by
  let instL : MoufangLoop L := fromSingleLaw unitL unitR left right mid
  have neL : Nonempty L := ⟨1⟩
  have hpos : (0 : ℚ) < (Fintype.card L : ℚ) ^ 3 := by positivity
  have probEq : assocProb L = 43 / 64 ↔ 64 * count L = 43 * Fintype.card L ^ 3 := by
    rw [count_agrees, div_eq_div_iff hpos.ne' (by norm_num), mul_comm _ (64 : ℚ)]
    norm_cast
  obtain ⟨bound,eqv⟩ := all_orders (Q := L) hn
  constructor
  · rw [count_agrees, div_le_div_iff₀ hpos (by norm_num), mul_comm _ (64 : ℚ)] at bound
    exact_mod_cast bound
  constructor
  · intro hc
    obtain ⟨φ, hm⟩ := eqv.mp (probEq.mpr hc)
    let N := nucleusNormalSubloop L
    have hz : φ 1 = 0 := by
      have h1 := hm 1 1
      rw [MoufangLoop.one_mul] at h1
      exact add_left_cancel (show φ 1 + φ 1 = φ 1 + 0 by rw [← h1, add_zero])
    refine ⟨φ ∘ LoopQuotient.mk N, (fun a b => hm (LoopQuotient.mk N a) (LoopQuotient.mk N b)),
      φ.surjective.comp (LoopQuotient.mk_surjective N), ?_⟩
    intro n
    have hk : φ (LoopQuotient.mk N n) = 0 ↔ n ∈ Nucleus L := by
      rw [← hz, φ.injective.eq_iff]
      exact LoopQuotient.mk_eq_one_iff N
    exact hk.trans mem_nucleus_iff
  · rintro ⟨π, hm, hs, hk⟩
    exact probEq.mp (ahmadidelir_conjecture_converse π hm hs
      (fun n => (hk n).trans mem_nucleus_iff.symm)).1

end MoufangAssoc.Research
