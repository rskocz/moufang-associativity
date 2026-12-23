import MoufangAssoc

/-!
Independent checks for the project MoufangAssoc. Run from its root with
    lake env lean Audit.lean
The source archive SHA-256 is
2bd6c6b61c4df61a65930b46f9c4554f5d2ec899c10fa47961c9756557a778cf.

This file does not assume any new axioms. GZPublishedInputs is a parameter
of the forward implications. Its fields still require external justification.
-/

namespace MoufangAssoc.Audit

universe u

/-- A loop satisfying just the middle Moufang law supplies the class used
by the project. The multiplication and unit are unchanged. -/
@[instance_reducible] noncomputable def fromSingleLaw {Q : Type u} [Mul Q] [One Q]
    (unitL : ∀ a : Q, 1 * a = a) (unitR : ∀ a : Q, a * 1 = a)
    (left : ∀ a : Q, Function.Bijective (fun b : Q => a * b))
    (right : ∀ b : Q, Function.Bijective (fun a : Q => a * b))
    (mid : ∀ x y z : Q, (x * y) * (z * x) = (x * (y * z)) * x) :
    MoufangLoop Q := by
  let i : Q → Q := fun x => Classical.choose ((left x).2 1)
  have ri (x : Q) : x * i x = 1 := Classical.choose_spec ((left x).2 1)
  have flex (x y : Q) : (x * y) * x = x * (y * x) := by
    simpa only [unitR, unitL] using (mid x 1 y).symm
  have undoL (x z : Q) : x * (i x * z) = z := by
    apply (right x).1
    change (x * (i x * z)) * x = z * x
    rw [← mid, ri, unitL]
  have li (x : Q) : i x * x = 1 := by
    apply (left x).1
    change x * (i x * x) = x * 1
    rw [undoL, unitR]
  have lip (x z : Q) : i x * (x * z) = z := by
    apply (left x).1
    exact undoL x (x * z)
  have undoR (x y : Q) : (y * i x) * x = y := by
    apply (left x).1
    change x * ((y * i x) * x) = x * y
    rw [← flex, ← mid, li, unitR]
  have rip (x y : Q) : (x * y) * i y = x := by
    apply (right y).1
    exact undoR y (x * y)
  have lm (x y z : Q) : ((x * y) * x) * z = x * (y * (x * z)) := by
    have hv : i (x * z) * x = i z := by
      apply (left (x * z)).1
      change (x * z) * (i (x * z) * x) = (x * z) * i z
      rw [undoL, rip]
    have h := mid x (y * (x * z)) (i (x * z))
    rw [hv, rip] at h
    rw [← h, undoR]
  exact { inv := i, one_mul := unitL, mul_one := unitR,
          inv_mul_cancel_left := lip, mul_inv_cancel_right := rip,
          moufang := mid, moufang_left := lm }

variable {Q : Type u} [MoufangLoop Q] [Fintype Q]

/-- A literal count of the associating ordered triples. -/
noncomputable def count (Q : Type u) [Mul Q] [Fintype Q] : ℕ :=
  letI := Classical.decPred (fun t : Q × Q × Q =>
    (t.1 * t.2.1) * t.2.2 = t.1 * (t.2.1 * t.2.2))
  (Finset.univ.filter (fun t : Q × Q × Q =>
    (t.1 * t.2.1) * t.2.2 = t.1 * (t.2.1 * t.2.2))).card

theorem count_agrees :
    assocProb Q = (count Q : ℚ) / (Fintype.card Q : ℚ) ^ 3 := rfl

/-- Use the actual quotient. Neither a projection nor its properties are premises. -/
def QuotientIsCube (Q : Type u) [MoufangLoop Q] : Prop :=
  ∃ φ : LoopQuotient (nucleusNormalSubloop Q) ≃ (Fin 3 → ZMod 2),
    ∀ a b, φ (a * b) = φ a + φ b

theorem canonical_converse (h : QuotientIsCube Q) : assocProb Q = 43 / 64 := by
  obtain ⟨φ, hφ⟩ := h
  let N := nucleusNormalSubloop Q
  have hz : φ 1 = 0 := by
    have h1 := hφ 1 1
    rw [MoufangLoop.one_mul] at h1
    exact add_left_cancel (show φ 1 + φ 1 = φ 1 + 0 by rw [← h1, add_zero])
  refine (ahmadidelir_conjecture_converse (φ ∘ LoopQuotient.mk N)
    (fun a b => hφ (LoopQuotient.mk N a) (LoopQuotient.mk N b)) (φ.surjective.comp (LoopQuotient.mk_surjective N)) ?_).1
  intro x
  change φ (LoopQuotient.mk N x) = 0 ↔ x ∈ Nucleus Q
  rw [← hz, φ.injective.eq_iff]
  exact LoopQuotient.mk_eq_one_iff N

/-- The bound and both directions of equality in one statement. -/
theorem canonical_result (hGZ : GZPublishedInputs.{u})
    (hn : ¬ ∀ x y z : Q, (x * y) * z = x * (y * z)) :
    assocProb Q ≤ 43 / 64 ∧ (assocProb Q = 43 / 64 ↔ QuotientIsCube Q) := by
  refine ⟨(ahmadidelir_conjecture_bound_of_GZ (Q := Q) hGZ hn).1, ?_, canonical_converse⟩
  intro heq
  let N := nucleusNormalSubloop Q
  exact ahmadidelir_conjecture_equality_of_GZ hGZ hn (LoopQuotient.mk N)
    (LoopQuotient.mk_mul N) (LoopQuotient.mk_surjective N)
    (fun _ => LoopQuotient.mk_eq_one_iff N) heq


/-- Start with a finite multiplication table with identity, bijective translations
and one Moufang identity. State both conclusions using only the table. The
equality criterion uses a surjective homomorphism to the three-dimensional
binary vector space whose kernel is the full three-position nucleus. -/
theorem table_result {L : Type u} [Mul L] [One L] [Fintype L]
    (hGZ : GZPublishedInputs.{u})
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
  obtain ⟨bound, eqv⟩ := canonical_result (Q := L) hGZ hn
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

end MoufangAssoc.Audit

-- Show the explicit parameters alongside the global axiom dependencies.
#print MoufangAssoc.GZPublishedInputs
#print MoufangAssoc.MoufangLoop
#print MoufangAssoc.assocProb
#print MoufangAssoc.Nucleus
#print MoufangAssoc.Audit.QuotientIsCube
#check @MoufangAssoc.minimalQuotientStructure_of_GZ
#print axioms MoufangAssoc.minimalQuotientStructure_of_GZ
#check @MoufangAssoc.mkMinimalQuotientStructure_of_GZ
#print axioms MoufangAssoc.mkMinimalQuotientStructure_of_GZ
#check @MoufangAssoc.ahmadidelir_conjecture_bound_of_GZ
#print axioms MoufangAssoc.ahmadidelir_conjecture_bound_of_GZ
#check @MoufangAssoc.ahmadidelir_conjecture_equality_of_GZ
#print axioms MoufangAssoc.ahmadidelir_conjecture_equality_of_GZ
#check @MoufangAssoc.ahmadidelir_conjecture_converse
#print axioms MoufangAssoc.ahmadidelir_conjecture_converse
#check @MoufangAssoc.ahmadidelir_sharpness
#print axioms MoufangAssoc.ahmadidelir_sharpness
#check @MoufangAssoc.nuclear_monolith_to_NuclearExtension
#print axioms MoufangAssoc.nuclear_monolith_to_NuclearExtension
#check @MoufangAssoc.abelian_monolith_to_AffineExtension
#print axioms MoufangAssoc.abelian_monolith_to_AffineExtension
#check @MoufangAssoc.paigeSimple_strict_half_bound
#print axioms MoufangAssoc.paigeSimple_strict_half_bound
#check @MoufangAssoc.paigeExt_strict_half_bound
#print axioms MoufangAssoc.paigeExt_strict_half_bound
#check @MoufangAssoc.nonabelian_group_monolith_to_Chein
#print axioms MoufangAssoc.nonabelian_group_monolith_to_Chein
#check @MoufangAssoc.charSimple_nonabelian_decomp
#print axioms MoufangAssoc.charSimple_nonabelian_decomp
#check @MoufangAssoc.Audit.fromSingleLaw
#print axioms MoufangAssoc.Audit.fromSingleLaw
#check @MoufangAssoc.Audit.count_agrees
#print axioms MoufangAssoc.Audit.count_agrees
#check @MoufangAssoc.Audit.canonical_converse
#print axioms MoufangAssoc.Audit.canonical_converse
#check @MoufangAssoc.Audit.canonical_result
#print axioms MoufangAssoc.Audit.canonical_result
#check @MoufangAssoc.Audit.table_result
#print axioms MoufangAssoc.Audit.table_result

-- Scan every constant in each imported project module, including private and
-- generated declarations. The module selection is independent of namespaces.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  for m in env.header.moduleNames, dat in env.header.moduleData do
    if (`MoufangAssoc).isPrefixOf m then
      mods := mods + 1
      let mut size : Nat := 0
      for c in dat.constNames do
        let axioms ← collectAxioms c
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} for {c} in {m}"
        if let some (.thmInfo _) := env.find? c then
          thms := thms + 1
        size := size + 1
      total := total + size
      logInfo m!"{m}  {size} declarations"
  unless mods == 11 && total != 0 do
    throwError "Unexpected scan size {mods} modules and {total} declarations"
  logInfo m!"PASS  {mods} project modules, {total} declarations, {thms} theorem entries, no other axioms."
