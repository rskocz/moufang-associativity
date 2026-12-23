import NormalSeries
import OddOrder
import TwoThirds

/-!
# Latest unconditional reduction

Route A is now conditional only on the original third classification statement.
Route B reduces the problem to a large proper fixed set in a minimal quotient
whose nontrivial normal subloops are all nonassociative.
-/

namespace MoufangAssoc.Research

universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q]

/-- Route A. The remaining input is explicit. -/
theorem routeA (classification : PaigeClassification.{u}) (hn : ¬ IsAssociative Q) :
    assocProb Q ≤ 43 / 64 ∧ (assocProb Q = 43 / 64 ↔ Audit.QuotientIsCube Q) :=
  Audit.canonical_result (inputs_iff.mpr classification) hn

/-- Properties of a pair forced by a large probability in the remaining case. -/
structure ExceptionalPair (x y : Q) : Prop where
  proper : S_xy x y ≠ Set.univ
  large : 2 * Fintype.card Q < 3 * cardSet (S_xy x y)
  noncommuting : x * y ≠ y * x
  nontrivial : compC x y ∈ fixedPairAdjoint x y ∧ compC x y ≠ 1
  group : ∀ a ∈ fixedPairAdjoint x y, ∀ b ∈ fixedPairAdjoint x y,
    ∀ c ∈ fixedPairAdjoint x y, Assoc a b c
  no_normal_core : ∀ K : NormalSubloop Q, K.carrier ⊆ fixedPairAdjoint x y → K = ⊥

theorem Obstruction.no_group (obs : Obstruction Q)
    (K : NormalSubloop Q) (hg : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, Assoc a b c) :
    K = ⊥ := by
  by_contra h
  obtain ⟨A, _, least, a, ha, b, hb, c, hc, bad⟩ := obs.monolith
  exact bad (hg _ (least K h ha) _ (least K h hb) _ (least K h hc))

theorem Obstruction.exceptional (obs : Obstruction Q) :
    ∃ x y : Q, ExceptionalPair x y := by
  obtain ⟨x, y, hp, h⟩ := two_thirds obs.minimal.1 obs.nucleus obs.probability
  have hm : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
  refine ⟨x, y, hp, h, proper_majority_noncommuting hm hp,
    ⟨fixedPairAdjoint_contains_companion x y, proper_majority_companion_ne_one hm hp⟩,
    fun _ ha _ hb _ hc => fixedPairAdjoint_assoc ha hb hc, ?_⟩
  intro K sub
  exact obs.no_group K (fun _ ha _ hb _ hc =>
    fixedPairAdjoint_assoc (sub ha) (sub hb) (sub hc))

theorem Obstruction.order (obs : Obstruction Q) :
    Even (Fintype.card Q) ∧ 24 ≤ Fintype.card Q := by
  classical
  have he : Even (Fintype.card Q) := by
    by_contra ho
    exact (ahmadidelir_conjecture_strict_of_odd (Nat.not_even_iff_odd.mp ho)
      obs.minimal.1).not_ge obs.probability
  refine ⟨he, ?_⟩
  by_contra! hn
  obtain ⟨x, y, hp⟩ := obs.exceptional
  have h := hp.large
  have low := seven_le_compl_of_small_majority hn hp.proper (by omega)
  have e : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  have hx : x ∉ Nucleus Q := fun a => hp.proper (Set.eq_univ_iff_forall.mpr (a y))
  have hh : 2 ≤ cardSet (H_x x) := by
    have hpos : 0 < cardSet (Nucleus Q) := by
      rw [cardSet_eq_card_filter]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nucleus_one_mem⟩⟩
    have := cardSet_nucleus_le_half_H_x hx
    omega
  have hi : 7 * cardSet (H_x x) < Fintype.card Q := by
    by_contra! hr
    have := half_of_index_le_seven hr hp.proper
    omega
  obtain ⟨k, hk⟩ := cardSet_H_x_dvd_compl_S_xy x y
  rcases (show cardSet (H_x x) = 2 ∨ cardSet (H_x x) = 3 by omega) with ha | ha <;>
    rw [ha] at hk <;> omega

/-- Route B. No external hypothesis, but this is a reduction, not a proof
of impossibility. A counterexample gives a quotient with all these properties. -/
theorem routeB (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ x y, π (x * y) = π x * π y) ∧ Function.Surjective π ∧
      IsMinimalNonassoc R ∧ Nucleus R = {1} ∧
      Even (Fintype.card R) ∧ 24 ≤ Fintype.card R ∧
      (∀ K : NormalSubloop R, K ≠ ⊥ → ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ¬ Assoc a b c) ∧
      43 / 64 ≤ assocProb R ∧ ∃ x y : R, ExceptionalPair x y := by
  obtain ⟨R, l, f, π, hm, hs, obs⟩ := counterexample hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  refine ⟨R, l, f, π, hm, hs, obs.minimal, obs.nucleus, obs.order.1, obs.order.2, ?_,
    obs.probability, obs.exceptional⟩
  intro K hk
  by_contra! h
  exact hk (obs.no_group K h)

/-- The full theorem below order 24. -/
theorem small_order (hn : ¬ IsAssociative Q) (size : Fintype.card Q < 24) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R, l, f, π, _, hs, obs⟩ := counterexample hn fail
  exact size.not_ge (le_trans obs.order.2 (Fintype.card_le_of_surjective π hs))

/-- An exact test for finishing the proof by the elementary route. -/
theorem finish (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R],
    IsMinimalNonassoc R → Nucleus R = {1} →
    (∀ K : NormalSubloop R, K ≠ ⊥ → ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ¬ Assoc a b c) →
    ∀ x y : R, S_xy x y ≠ Set.univ → 3 * cardSet (S_xy x y) ≤ 2 * Fintype.card R)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R, l, f, _, _, _, hm, hN, _, _, hK, _, x, y, ep⟩ := routeB hn fail
  exact ep.large.not_ge (elim R hm hN hK x y ep.proper)

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.routeA
#print axioms MoufangAssoc.Research.routeB
#print axioms MoufangAssoc.Research.small_order
#print axioms MoufangAssoc.Research.finish
