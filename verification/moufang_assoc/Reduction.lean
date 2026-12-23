import Audit
import Enveloping
import Orbits

/-!
# The remaining case

The enveloping group and orbit arguments now require no external inputs.
This file isolates the case in which the least nontrivial normal subloop
of a minimal quotient is itself nonassociative. Only that case can obstruct
the bound with its full equality criterion.
-/

namespace MoufangAssoc.Research

universe u

/-- The third field of the original structure, stated separately for comparison. -/
def PaigeClassification : Prop :=
  ∀ (R : Type u) [MoufangLoop R] [Fintype R],
    IsMinimalNonassoc R →
    ∀ (A : NormalSubloop R), A ≠ ⊥ →
      (∀ K : NormalSubloop R, K ≠ ⊥ → A.carrier ⊆ K.carrier) →
      (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ¬ Assoc a b c) →
      ∃ (F : Type u) (_ : Field F) (_ : Fintype F),
        Nonempty (LoopEquiv R (PaigeSimple F)) ∨
          (Odd (Fintype.card F) ∧ Nonempty (LoopEquiv R (PaigeExt F)))

theorem inputs_iff : GZPublishedInputs.{u} ↔ PaigeClassification.{u} :=
  ⟨fun inputs => inputs.paige_monolith_classification, fun h =>
    ⟨fun R _ _ _ => enveloping_triality R, s_simple_orbit_classification, h⟩⟩

variable {Q : Type u} [MoufangLoop Q] [Fintype Q]

def Conclusion (Q : Type u) [MoufangLoop Q] [Fintype Q] : Prop :=
  assocProb Q ≤ 43 / 64 ∧ (assocProb Q = 43 / 64 ↔ Audit.QuotientIsCube Q)

theorem conclusion_of_structure (H : MinimalQuotientStructure Q) : Conclusion Q := by
  refine ⟨(ahmadidelir_conjecture_bound H).1, ?_, Audit.canonical_converse⟩
  intro heq
  let N := nucleusNormalSubloop Q
  exact ahmadidelir_conjecture_equality H (LoopQuotient.mk N)
    (LoopQuotient.mk_mul N) (LoopQuotient.mk_surjective N)
    (fun _ => LoopQuotient.mk_eq_one_iff N) heq

/-- A quotient with nontrivial nucleus or an associative monolith suffices. -/
theorem via_associative_monolith {R : Type u} [MoufangLoop R] [Fintype R]
    (π : Q → R) (hm : ∀ x y, π (x * y) = π x * π y) (hs : Function.Surjective π)
    (hmin : IsMinimalNonassoc R)
    (ha : Nucleus R = {1} → ∀ A : NormalSubloop R, A ≠ ⊥ →
      (∀ K : NormalSubloop R, K ≠ ⊥ → A.carrier ⊆ K.carrier) →
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Assoc a b c) :
    Conclusion Q := by
  classical
  apply conclusion_of_structure
  -- Choose the data in a proposition so the witnesses can be eliminated.
  exact Classical.choice (by
    by_cases hN : Nucleus R = {1}
    · obtain ⟨A, hAne, _, hAmono⟩ := exists_monolith hmin
      have hA := ha hN A hAne hAmono
      obtain ⟨D, grpD, T, e, he⟩ := enveloping_triality R
      let : Group D := grpD
      by_cases hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
      · obtain ⟨G, g, fg, p, hp, U, acg, m, fu, E, h⟩ :=
          abelian_monolith_to_AffineExtension hmin hN A hAne hAmono hA hc T e he
            (s_simple_orbit_classification D T)
        let : Group G := g
        let : Fintype G := fg
        let : Fact p.Prime := hp
        let : AddCommGroup U := acg
        let : Module (ZMod p) U := m
        let : Fintype U := fu
        exact ⟨⟨R, inferInstance, inferInstance, hmin.1, π, hm, hs, .affine G p U E h hN⟩⟩
      · obtain ⟨P, g, fp, iso, hn, hi⟩ :=
          nonabelian_group_monolith_to_Chein hmin A hAne hAmono hA hc T e he
            (s_simple_orbit_classification D T)
        let : Group P := g
        let : Fintype P := fp
        exact ⟨⟨R, inferInstance, inferInstance, hmin.1, π, hm, hs,
          .chein P hn ⟨iso, hi⟩ hN⟩⟩
    · obtain ⟨G, g, fg, p, hp, A, acg, m, ⟨E⟩⟩ :=
        nuclear_monolith_to_NuclearExtension hmin hN
      let : Group G := g
      let : Fintype G := fg
      let : Fact p.Prime := hp
      let : AddCommGroup A := acg
      let : Module (ZMod p) A := m

      exact ⟨⟨R, inferInstance, inferInstance, hmin.1, π, hm, hs, .nuclear G p A E⟩⟩)

/-- No classification needed for a proper associating set of size exactly half:
in a loop with trivial nucleus the index-eight equality is impossible. -/
theorem strict_of_half (hn : ¬ IsAssociative Q) (hN : Nucleus Q = {1})
    (half : ∀ x y : Q, S_xy x y ≠ Set.univ → 2 * cardSet (S_xy x y) ≤ Fintype.card Q) :
    assocProb Q < 43 / 64 := by
  obtain ⟨h, e⟩ := half_size_counting hn half
  refine lt_of_le_of_ne h (fun eq => hn ?_)
  exact (quotient_by_nucleus_exponent_two_abelian (id : Q → Q) (fun _ _ => rfl)
    Function.surjective_id (fun x => by rw [hN]; rfl) (e eq)).2.2.2

/-- A specific obstruction to the theorem, with no classification hypothesis. -/
structure Obstruction (R : Type u) [MoufangLoop R] [Fintype R] : Prop where
  minimal : IsMinimalNonassoc R
  nucleus : Nucleus R = {1}
  monolith : ∃ A : NormalSubloop R, A ≠ ⊥ ∧
    (∀ K : NormalSubloop R, K ≠ ⊥ → A.carrier ⊆ K.carrier) ∧
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ¬ Assoc a b c
  probability : 43 / 64 ≤ assocProb R
  majority : ∃ x y : R, S_xy x y ≠ Set.univ ∧ Fintype.card R < 2 * cardSet (S_xy x y)

/-- Every failure descends to an actual quotient with all five properties. -/
theorem counterexample (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ x y, π (x * y) = π x * π y) ∧ Function.Surjective π ∧ Obstruction R := by
  classical
  obtain ⟨R, l, f, π, hm, hs, hmin⟩ :=
    exists_minimal_nonassoc_quotient (Fintype.card Q) Q rfl hn
  let : MoufangLoop R := l
  let : Fintype R := f
  have bad := mt (via_associative_monolith π hm hs hmin) fail
  simp only [not_forall] at bad
  obtain ⟨hN, A, hA, hmono, a, ha, b, hb, c, hc, hf⟩ := bad
  have prob : 43 / 64 ≤ assocProb R := by
    by_contra! lt
    have hlt := lt_of_le_of_lt (assocProb_le_of_surjective π hm hs).1 lt
    exact fail ⟨hlt.le, fun eq => (hlt.ne eq).elim, Audit.canonical_converse⟩
  refine ⟨R, l, f, π, hm, hs, hmin, hN, ⟨A, hA, hmono, a, ha, b, hb, c, hc, hf⟩, prob, ?_⟩
  by_contra! hh
  exact (strict_of_half hmin.1 hN hh).not_ge prob

/-- For an arbitrary finite minimal nonassociative loop with a normal
nontrivial group subloop, the complete result holds. -/
theorem group_subloop (hmin : IsMinimalNonassoc Q)
    (B : NormalSubloop Q) (hne : B ≠ ⊥)
    (hb : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Assoc a b c) : Conclusion Q := by
  apply via_associative_monolith (id : Q → Q) (fun _ _ => rfl) Function.surjective_id hmin
  intro _ A _ sub x hx y hy z hz
  exact hb x (sub B hne hx) y (sub B hne hy) z (sub B hne hz)

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.inputs_iff
#print axioms MoufangAssoc.Research.counterexample
#print axioms MoufangAssoc.Research.group_subloop


