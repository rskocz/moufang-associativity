import MoufangAssoc.AffineTransport
import MoufangAssoc.CheinAndEquality
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Basic

open scoped commutatorElement Classical

/-!
# Section 3 (Part 2): Counting the Three Tests (Proposition 3) and Strictness (Corollary 6)

This module completes Section 3 of `Moufang-Associativity.tex` completely unconditionally:
- `goodProb_le_eleven_thirtyseconds`: under `J ≠ ⊤` (`A ⊈ N(Q)`), `goodProb E ≤ 11 / 32`,
  and if `D0 / J` is nonabelian with `[D0/J : Z(D0/J)] ≥ 5`, then `goodProb E < 11 / 32`.
- **Proposition 3 (`prop_affine`)**: `assocProb Q ≤ 43 / 64`.
- **Corollary 6 (`cor_strict`)**: if `Nucleus Q = {1}` (and `A ⊈ N(Q)`), then `assocProb Q < 43 / 64`.
-/

namespace MoufangAssoc

namespace AffineExtension

variable {Q G : Type*} {p : ℕ} {V : Type*}
variable [MoufangLoop Q] [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
variable (E : AffineExtension Q G p V)

private theorem ite_and3_le_mul_left (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] :
    (if P1 ∧ P2 ∧ P3 then (1 : ℕ) else 0) ≤
      (if P1 then 1 else 0) * (if P2 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]

private theorem ite_and3_le_mul_mid (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] :
    (if P1 ∧ P2 ∧ P3 then (1 : ℕ) else 0) ≤
      (if P1 then 1 else 0) * (if P3 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]

private theorem ite_and3_le_mul_right (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] :
    (if P1 ∧ P2 ∧ P3 then (1 : ℕ) else 0) ≤
      (if P2 then 1 else 0) * (if P3 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]

private theorem ite_and3_le_third (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] :
    (if P1 ∧ P2 ∧ P3 then (1 : ℕ) else 0) ≤ (if P3 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [h1, h2, h3]

/-- For any finite group `B` and subgroup `K`, `K` intersects every left/right coset of `H`
in either `0` or `|H ∩ K|` elements. -/
private theorem card_H_coset_inter_subgroup [Fintype G] (K : Subgroup G) (x0 : G) :
    (Finset.univ.filter (fun h : commutator G => h.1 * x0 ∈ K)).card ≤
      (Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ K)).card := by
  set S := Finset.univ.filter (fun h : commutator G => h.1 * x0 ∈ K)
  set HK := Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ K)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨h0, hh0⟩
    have hh0' : h0.1 * x0 ∈ K := (Finset.mem_filter.mp hh0).2
    refine Finset.card_le_card_of_injOn (fun h => h.1 * h0.1⁻¹) ?_ ?_
    · intro h hh
      have hh' : h.1 * x0 ∈ K := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (commutator G).mul_mem h.2 ((commutator G).inv_mem h0.2), ?_⟩
      have heq : h.1 * h0.1⁻¹ = (h.1 * x0) * (h0.1 * x0)⁻¹ := by group
      dsimp only
      rw [heq]
      exact K.mul_mem hh' (K.inv_mem hh0')
    · intro h1 _ h2 _ heq
      exact Subtype.ext (_root_.mul_right_cancel heq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Helper: `D0 ⧸ Jz z ≃* D0 ⧸ J` induced by `d z : D0 ≃* D0`. -/
private def quotientJzEquivJ (z : G) : (E.D0 ⧸ E.Jz z) ≃* (E.D0 ⧸ E.J) :=
  QuotientGroup.congr (E.Jz z) E.J (E.d z) (by
    ext B
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (E.mem_Jz_iff z A).mp hA
    · intro hB
      refine ⟨(E.d z)⁻¹ B, ?_, by simp⟩
      rw [E.mem_Jz_iff z]
      simpa using hB)

/-- For any finite nonabelian group `B`, `[B : Z(B)] ≥ 4`, i.e., `4 * |Z(B)| ≤ |B|`. -/
private theorem four_mul_card_center_le {B : Type*} [Group B] [Fintype B]
    (hnonab : ¬ ∀ a b : B, a * b = b * a) :
    4 * Nat.card (Subgroup.center B) ≤ Nat.card B := by
  have hex : ∃ x : B, x ∉ Subgroup.center B := by
    by_contra h; push Not at h
    exact hnonab (fun a b => (Subgroup.mem_center_iff.mp (h a) b).symm)
  rcases hex with ⟨x, hx⟩
  let Cx : Subgroup B :=
    { carrier := {y | x * y = y * x}
      mul_mem' := fun {a b} ha hb => by
        show x * (a * b) = (a * b) * x
        have ha' : x * a = a * x := ha
        have hb' : x * b = b * x := hb
        calc x * (a * b) = (x * a) * b := (mul_assoc _ _ _).symm
          _ = (a * x) * b := by rw [ha']
          _ = a * (x * b) := mul_assoc _ _ _
          _ = a * (b * x) := by rw [hb']
          _ = (a * b) * x := (mul_assoc _ _ _).symm
      one_mem' := by show x * 1 = 1 * x; simp
      inv_mem' := fun {a} ha => by
        show x * a⁻¹ = a⁻¹ * x
        have ha' : x * a = a * x := ha
        have := congrArg (fun t => a⁻¹ * t * a⁻¹) ha'.symm
        simpa [mul_assoc] using this }
  have hZleCx : Subgroup.center B ≤ Cx := fun u hu => Subgroup.mem_center_iff.mp hu x
  have hZneCx : Subgroup.center B ≠ Cx := fun heq => hx (heq ▸ (show x ∈ Cx from rfl))
  have hCxneTop : Cx ≠ ⊤ := fun htop => hx (Subgroup.mem_center_iff.mpr fun y => by
    have : y ∈ Cx := by rw [htop]; trivial
    exact this.symm)
  have hdvd1 : Fintype.card (Subgroup.center B) ∣ Fintype.card Cx := by
    have h := Subgroup.card_dvd_of_le hZleCx
    simpa only [Nat.card_eq_fintype_card] using h
  have hdvd2 : Fintype.card Cx ∣ Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card Cx
  have hlt1 : Fintype.card (Subgroup.center B) < Fintype.card Cx := by
    let f : Subgroup.center B → Cx := fun u => ⟨u.1, hZleCx u.2⟩
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congrArg (Subtype.val : Cx → B) h)
    refine lt_of_le_of_ne (Fintype.card_le_of_injective f hf_inj) (fun heq => hZneCx ?_)
    exact Subgroup.eq_of_le_of_card_ge hZleCx (by simp only [Nat.card_eq_fintype_card, heq, le_refl])
  have hlt2 : Fintype.card Cx < Fintype.card B := by
    refine lt_of_le_of_ne (Fintype.card_subtype_le _) (fun heq => hCxneTop ?_)
    exact Subgroup.eq_top_of_card_eq Cx (by simp only [Nat.card_eq_fintype_card, heq])
  rcases hdvd1 with ⟨k1, hk1⟩
  rcases hdvd2 with ⟨k2, hk2⟩
  have hposZ : 0 < Fintype.card (Subgroup.center B) := Fintype.card_pos_iff.mpr ⟨⟨1, (Subgroup.center B).one_mem⟩⟩
  have hk1_ge2 : 2 ≤ k1 := by nlinarith
  have hk2_ge2 : 2 ≤ k2 := by nlinarith
  simp only [Nat.card_eq_fintype_card]
  nlinarith

/-- Helper: summing over `(h1, h2, h3) ∈ H^3` and `(x0, y0, z0) ∈ G^3` equals `|H|^3 * ∑_{G^3}`. -/
private theorem sum_H_coset_avg [Fintype G] (F : G × G × G → ℕ) :
    (Fintype.card (commutator G)) ^ 3 * ∑ t : G × G × G, F t =
      ∑ x0 : G, ∑ y0 : G, ∑ z0 : G,
        ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
          F (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
  have hshift : ∀ (h1 h2 h3 : commutator G),
      ∑ x0 : G, ∑ y0 : G, ∑ z0 : G, F (h1.1 * x0, h2.1 * y0, h3.1 * z0) =
      ∑ t : G × G × G, F t := by
    intro h1 h2 h3
    simp_rw [Fintype.sum_prod_type]
    let e1 : G ≃ G := Equiv.mulLeft h1.1
    let e2 : G ≃ G := Equiv.mulLeft h2.1
    let e3 : G ≃ G := Equiv.mulLeft h3.1
    calc ∑ x0 : G, ∑ y0 : G, ∑ z0 : G, F (h1.1 * x0, h2.1 * y0, h3.1 * z0)
        = ∑ x0 : G, ∑ y0 : G, ∑ z : G, F (h1.1 * x0, h2.1 * y0, z) := by
          refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
            Equiv.sum_comp e3 (fun z => F (h1.1 * x0, h2.1 * y0, z))
      _ = ∑ x0 : G, ∑ y : G, ∑ z : G, F (h1.1 * x0, y, z) := by
          refine Finset.sum_congr rfl fun x0 _ =>
            Equiv.sum_comp e2 (fun y => ∑ z : G, F (h1.1 * x0, y, z))
      _ = ∑ x : G, ∑ y : G, ∑ z : G, F (x, y, z) :=
          Equiv.sum_comp e1 (fun x => ∑ y : G, ∑ z : G, F (x, y, z))
  calc (Fintype.card (commutator G)) ^ 3 * ∑ t : G × G × G, F t
      = ∑ _h1 : commutator G, ∑ _h2 : commutator G, ∑ _h3 : commutator G, ∑ t : G × G × G, F t := by
        simp [Finset.sum_const]; ring
    _ = ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
          ∑ x0 : G, ∑ y0 : G, ∑ z0 : G, F (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
        refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ =>
          Finset.sum_congr rfl fun h3 _ => (hshift h1 h2 h3).symm
    _ = ∑ h : commutator G × commutator G × commutator G,
          ∑ g : G × G × G, F (h.1.1 * g.1, h.2.1.1 * g.2.1, h.2.2.1 * g.2.2) := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ g : G × G × G,
          ∑ h : commutator G × commutator G × commutator G,
            F (h.1.1 * g.1, h.2.1.1 * g.2.1, h.2.2.1 * g.2.2) :=
        Finset.sum_comm
    _ = ∑ x0 : G, ∑ y0 : G, ∑ z0 : G,
          ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
            F (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
        simp_rw [Fintype.sum_prod_type]

set_option maxHeartbeats 400000 in
/-- **Section 3.4 Main Counting Theorem**:
If `A ⊈ N(Q)` (`J ≠ ⊤`), then `goodProb E ≤ 11 / 32`.
Moreover, if `D0 / J` is nonabelian and `goodProb E = 11 / 32`, then `[D0/J : Z(D0/J)] = 4`. -/
theorem goodProb_le_eleven_thirtyseconds [Fintype G] [Fintype V]
    (hJne : E.J ≠ ⊤) :
    E.goodProb ≤ 11 / 32 ∧
      (∀ (hnonab : ¬ ∀ a b : E.D0 ⧸ E.J, a * b = b * a),
        E.goodProb = 11 / 32 →
        4 * Nat.card (Subgroup.center (E.D0 ⧸ E.J)) = Nat.card (E.D0 ⧸ E.J)) := by
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn_qpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
  set m := Fintype.card (commutator G)
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨1, (commutator G).one_mem⟩⟩
  set goodG := Finset.univ.filter (fun t : G × G × G => E.IsGood t.1 t.2.1 t.2.2)
  have hprobG : E.goodProb = (goodG.card : ℚ) / (n : ℚ) ^ 3 := by
    unfold goodProb; congr 2
  -- Adapter from half_coset_lemma (Nat.card / cardSet) to Finset.filter on commutator G
  have hhalf_right : ∀ (z x y0 : G), x ∉ E.EK z →
      2 * (Finset.univ.filter (fun h : commutator G => E.Imem x (h.1 * y0) ∈ E.Jz z)).card ≤ m := by
    intro z x y0 hx
    have h := E.half_coset_lemma z x y0 hx
    rw [cardSet_eq_card_filter, Nat.card_eq_fintype_card] at h
    have hbij : (Finset.univ.filter (fun h : commutator G => E.Imem x (h.1 * y0) ∈ E.Jz z)).card =
        (Finset.univ.filter (fun h : G => h ∈ {h : G | h ∈ commutator G ∧ E.Imem x (h * y0) ∈ E.Jz z})).card := by
      refine Finset.card_bij (fun h _ => h.1) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh ⊢
        exact ⟨h.2, hh⟩
      · intro _ _ _ _ heq; exact Subtype.ext heq
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh
        exact ⟨⟨h, hh.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩, rfl⟩
    rw [hbij]; exact h
  -- Helper: swapping left/right in half_coset_lemma using Imem y x = (Imem x y)⁻¹
  have hhalf_left : ∀ (z y x0 : G), y ∉ E.EK z →
      2 * (Finset.univ.filter (fun h : commutator G => E.Imem (h.1 * x0) y ∈ E.Jz z)).card ≤ m := by
    intro z y x0 hy
    have h := hhalf_right z y x0 hy
    have heq : Finset.univ.filter (fun h : commutator G => E.Imem (h.1 * x0) y ∈ E.Jz z) =
        Finset.univ.filter (fun h : commutator G => E.Imem y (h.1 * x0) ∈ E.Jz z) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← E.Imem_inv]
      exact (E.Jz z).inv_mem_iff
    rw [heq]; exact h
  -- Helper: Jz (h * z0) = Jz z0 for h ∈ commutator G
  have hJz_left : ∀ (h : commutator G) (z0 : G), E.Jz (h.1 * z0) = E.Jz z0 := by
    intro h z0
    have hconj : z0⁻¹ * h.1 * z0 ∈ commutator G := by
      have hnorm : (commutator G).Normal := inferInstance
      simpa [mul_assoc] using hnorm.conj_mem h.1 h.2 z0⁻¹
    have heq : h.1 * z0 = z0 * (z0⁻¹ * h.1 * z0) := by group
    rw [heq, E.Jz_mul_commutator z0 hconj]
  -- Indicator function for the three necessary conditions eq:three
  let test3 : G × G × G → ℕ := fun t =>
    if E.Imem t.1 t.2.1 ∈ E.Jz t.2.2 ∧ E.Imem t.1 t.2.2 ∈ E.Jz t.2.1 ∧
        E.Imem t.2.1 t.2.2 ∈ E.Jz t.1 then 1 else 0
  have hgood_le_test3 : goodG.card ≤ ∑ t : G × G × G, test3 t := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    dsimp only [test3]
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (E.good_imp_three h1) h2
    · exact Nat.zero_le 1
    · exact le_refl 0
  -- Case split on whether D0 / J is abelian!
  by_cases hab : ∀ a b : E.D0 ⧸ E.J, a * b = b * a
  · -- D0 / J is abelian! Notice second conjunct is vacuous here.
    refine ⟨?_, fun hnonab => absurd hab hnonab⟩
    -- Since D0/J is abelian, Z(D0/J) = D0/J, so by index_H_inter_EK 1, commutator G ≤ EK 1!
    have hH_le_EK1 : commutator G ≤ E.EK 1 := by
      have hidx := E.index_H_inter_EK 1
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hidx
      have hZall : (Finset.univ.filter (fun q : E.D0 ⧸ E.J =>
          q ∈ Subgroup.center (E.D0 ⧸ E.J))).card = Fintype.card (E.D0 ⧸ E.J) := by
        have hall : Finset.univ.filter (fun q : E.D0 ⧸ E.J =>
            q ∈ Subgroup.center (E.D0 ⧸ E.J)) = Finset.univ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            Subgroup.mem_center_iff]
          intro r; exact hab r q
        rw [hall, Finset.card_univ]
      rw [hZall] at hidx
      have hposQ : 0 < Fintype.card (E.D0 ⧸ E.J) := Fintype.card_pos_iff.mpr ⟨1⟩
      have heq_card : (Finset.univ.filter (fun h : G => h ∈ commutator G)).card =
          (Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ E.EK 1)).card :=
        Nat.eq_of_mul_eq_mul_right hposQ hidx
      have hsub : Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ E.EK 1) ⊆
          Finset.univ.filter (fun h : G => h ∈ commutator G) := by
        intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.1
      have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_card)
      intro h hh
      have : h ∈ Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ E.EK 1) := by
        rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
      exact (Finset.mem_filter.mp this).2.2
    -- Hence EK z = EK 1 for all z ∈ G!
    have hEK_eq : ∀ z : G, E.EK z = E.EK 1 := by
      intro z
      ext x
      rw [E.mem_EK_conj z x]
      have hrel : z * x * z⁻¹ = x * ⁅x⁻¹, z⁆ := by simp [commutatorElement_def, mul_assoc]
      have hcomm_mem : ⁅x⁻¹, z⁆ ∈ E.EK 1 :=
        hH_le_EK1 (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      rw [hrel]
      exact ⟨fun h => by
        have h1 := (E.EK 1).mul_mem h ((E.EK 1).inv_mem hcomm_mem)
        have heq : (x * ⁅x⁻¹, z⁆) * ⁅x⁻¹, z⁆⁻¹ = x := by group
        rwa [heq] at h1,
        fun h => (E.EK 1).mul_mem h hcomm_mem⟩
    -- Subcase 2a vs 2b: is EK 1 = ⊤?
    by_cases hEKtop : E.EK 1 = ⊤
    · -- Case 3: EK 1 = ⊤! Alternating biadditive pairing β : G × G → D0 / J
      have hJz_eq_J : ∀ z : G, E.Jz z = E.J := by
        intro z
        ext B
        rw [E.mem_Jz_iff]
        have hz : z ∈ E.EK 1 := by rw [hEKtop]; trivial
        exact E.d_preserves_Jz_of_mem_EK hz B
      let mkJ : E.D0 →* E.D0 ⧸ E.J := QuotientGroup.mk' E.J
      let β : G → G → (E.D0 ⧸ E.J) := fun x y => mkJ (E.Imem x y)
      have hβ_inv : ∀ x y : G, β y x = (β x y)⁻¹ := fun x y => by
        simp only [β, ← map_inv, E.Imem_inv]
      have hβ_self : ∀ x : G, β x x = 1 := fun x => by
        have h1 : E.Imem x x = 1 := by
          apply Subtype.ext
          refine Equiv.ext fun t => ?_
          change (E.ιG x * E.ιG x)⁻¹ * (E.ιG x * (E.ιG x * t)) = t
          rw [← left_alt]
          exact MoufangLoop.inv_mul_cancel_left (E.ιG x * E.ιG x) t
        simp [β, h1]
      have hβ_mul_r : ∀ x y z : G, β x (y * z) = β x y * β x z := fun x y z => by
        simp only [β, E.Imem_mul_right, map_mul]
        congr 1
        have hy : y ∈ E.EK 1 := by rw [hEKtop]; trivial
        have hmem : E.d y (E.Imem x z) * (E.Imem x z)⁻¹ ∈ E.J := hy (E.Imem x z)
        have h1 : mkJ (E.d y (E.Imem x z) * (E.Imem x z)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem
        rw [map_mul, map_inv] at h1
        exact mul_inv_eq_one.mp h1
      have hβ_mul_l : ∀ x y z : G, β (x * y) z = β x z * β y z := fun x y z => by
        rw [← _root_.inv_inv (β (x * y) z), ← hβ_inv, hβ_mul_r, _root_.mul_inv_rev,
            ← hβ_inv, ← hβ_inv, hab]
      have hβ_one_l : ∀ y : G, β 1 y = 1 := fun y => by
        have h1 := hβ_mul_l 1 1 y
        rw [one_mul] at h1
        exact _root_.mul_left_cancel (a := β 1 y) (by rw [mul_one]; exact h1.symm)
      have hβ_one_r : ∀ x : G, β x 1 = 1 := fun x => by
        rw [hβ_inv 1 x, hβ_one_l x, _root_.inv_one]
      -- Radical R = {x : ∀ y, β x y = 1}
      let R : Subgroup G :=
        { carrier := {x | ∀ y : G, β x y = 1}
          one_mem' := hβ_one_l
          mul_mem' := fun {a b} ha hb y => by
            show β (a * b) y = 1
            have ha' : β a y = 1 := ha y
            have hb' : β b y = 1 := hb y
            rw [hβ_mul_l, ha', hb', one_mul]
          inv_mem' := fun {a} ha y => by
            show β a⁻¹ y = 1
            have ha' : β a y = 1 := ha y
            have h1 := hβ_mul_l a a⁻¹ y
            rw [mul_inv_cancel, hβ_one_l y, ha', one_mul] at h1
            exact h1.symm }
      -- β is nonzero because J ≠ ⊤!
      have hβ_ne : ∃ x y : G, β x y ≠ 1 := by
        by_contra h; push Not at h
        apply hJne
        rw [eq_top_iff]
        rintro ⟨σ, hσ⟩ _
        refine Subgroup.closure_induction (p := fun σ hσ => (⟨σ, hσ⟩ : E.D0) ∈ E.J) ?_ ?_ ?_ ?_ hσ
        · rintro _ ⟨x, y, rfl⟩
          exact (QuotientGroup.eq_one_iff _).mp (h x y)
        · exact E.J.one_mem
        · intro σ τ hσ hτ ih1 ih2; exact E.J.mul_mem ih1 ih2
        · intro σ hσ ih; exact E.J.inv_mem ih
      -- Show 4 * |R| ≤ |G|! (Otherwise [G : R] ∈ {1, 2, 3} forces G/R cyclic hence β = 1!)
      set Rf := Finset.univ.filter (fun x : G => x ∈ (R : Set G))
      have hR_le : 4 * Rf.card ≤ n := by
        have hR_card : Fintype.card R = Rf.card := Fintype.card_subtype _
        have hdvd : Fintype.card R ∣ n := by
          simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card R
        rcases hdvd with ⟨idx, hidx⟩
        have hidx' : n = Rf.card * idx := by rw [← hR_card]; exact hidx
        have hposR : 0 < Rf.card := by rw [← hR_card]; exact Fintype.card_pos_iff.mpr ⟨⟨1, R.one_mem⟩⟩
        by_contra hlt
        have hidx_le3 : idx ≤ 3 := by nlinarith
        have hidx_ge1 : 1 ≤ idx := by nlinarith
        -- Show every element of G is g^k * r for some fixed g and k ∈ {0, 1, 2}, r ∈ R!
        have hcyc : ∃ g : G, ∀ x : G, ∃ (k : Fin 3) (r : G), r ∈ R ∧ x = g ^ k.val * r := by
          by_cases h1 : idx = 1
          · refine ⟨1, fun x => ⟨0, x, ?_, by simp⟩⟩
            have htop : R = ⊤ := Subgroup.eq_top_of_card_eq R (by
              simp only [Nat.card_eq_fintype_card, hR_card]; nlinarith)
            rw [htop]; trivial
          · -- idx = 2 or 3, so R ≠ ⊤; pick g ∉ R
            have hex : ∃ g : G, g ∉ R := by
              by_contra hall; push Not at hall
              have htop : R = ⊤ := eq_top_iff.mpr fun g _ => hall g
              have hcard_top : Fintype.card R = n := by
                rw [htop]; exact Fintype.card_congr (Subgroup.topEquiv.toEquiv)
              have hidx1 : idx = 1 := by
                have : Rf.card * idx = Rf.card * 1 := by rw [← hidx', ← hR_card, hcard_top, mul_one]
                exact Nat.eq_of_mul_eq_mul_left hposR this
              exact h1 hidx1
            rcases hex with ⟨g, hg⟩
            refine ⟨g, fun x => ?_⟩
            by_cases h2 : idx = 2
            · -- G = R ∪ g * R
              have hdisj : Disjoint Rf (Rf.image (g * ·)) := by
                rw [Finset.disjoint_left]
                intro a ha1 ha2
                rcases Finset.mem_image.mp ha2 with ⟨r, hr, rfl⟩
                simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at ha1 hr
                have : g = (g * r) * r⁻¹ := by group
                rw [this] at hg; exact hg (R.mul_mem ha1 (R.inv_mem hr))
              have hun : Rf ∪ Rf.image (g * ·) = Finset.univ := by
                apply Finset.eq_univ_of_card
                rw [Finset.card_union_of_disjoint hdisj,
                    Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)]
                change Rf.card + Rf.card = n
                rw [hidx', h2]; ring
              have hx : x ∈ Rf ∪ Rf.image (g * ·) := by rw [hun]; exact Finset.mem_univ x
              rcases Finset.mem_union.mp hx with hx1 | hx2
              · exact ⟨0, x, (Finset.mem_filter.mp hx1).2, by simp⟩
              · rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
                exact ⟨1, r, (Finset.mem_filter.mp hr).2, by simp⟩
            · -- idx = 3! Check g^2 ∉ R (otherwise R ∪ g*R is a subgroup of order 2*|R| dividing 3*|R|!)
              have h3 : idx = 3 := by omega
              have hg2 : g * g ∉ R := by
                intro hg2R
                have hRnorm : ∀ r ∈ R, g * r * g⁻¹ ∈ R := fun r hr y => by
                  show β (g * r * g⁻¹) y = 1
                  rw [hβ_mul_l, hβ_mul_l, hr y, mul_one, ← hβ_mul_l, mul_inv_cancel]
                  exact hβ_one_l y
                let K : Subgroup G :=
                  { carrier := {a | a ∈ R ∨ g⁻¹ * a ∈ R}
                    one_mem' := Or.inl R.one_mem
                    mul_mem' := by
                      rintro a b (ha | ha) (hb | hb)
                      · exact Or.inl (R.mul_mem ha hb)
                      · right
                        have heq : g⁻¹ * (a * b) = (g⁻¹ * a * g) * (g⁻¹ * b) := by group
                        have hnorm' : g⁻¹ * a * g ∈ R := by
                          intro y; show β (g⁻¹ * a * g) y = 1
                          rw [hβ_mul_l, hβ_mul_l, ha y, mul_one, ← hβ_mul_l, inv_mul_cancel]
                          exact hβ_one_l y
                        rw [heq]; exact R.mul_mem hnorm' hb
                      · right
                        rw [← mul_assoc]; exact R.mul_mem ha hb
                      · left
                        have heq : a * b = (g * g) * ((g⁻¹ * (g⁻¹ * a) * g) * (g⁻¹ * b)) := by group
                        have hnorm' : g⁻¹ * (g⁻¹ * a) * g ∈ R := by
                          intro y; show β (g⁻¹ * (g⁻¹ * a) * g) y = 1
                          rw [hβ_mul_l, hβ_mul_l, ha y, mul_one, ← hβ_mul_l, inv_mul_cancel]
                          exact hβ_one_l y
                        rw [heq]; exact R.mul_mem hg2R (R.mul_mem hnorm' hb)
                    inv_mem' := by
                      rintro a (ha | ha)
                      · exact Or.inl (R.inv_mem ha)
                      · right
                        have heq : g⁻¹ * a⁻¹ = (g * g)⁻¹ * (g * (g⁻¹ * a)⁻¹ * g⁻¹) := by group
                        rw [heq]; exact R.mul_mem (R.inv_mem hg2R) (hRnorm _ (R.inv_mem ha)) }
                have hKcard : Fintype.card K = 2 * Rf.card := by
                  have hdisj : Disjoint Rf (Rf.image (g * ·)) := by
                    rw [Finset.disjoint_left]
                    intro a ha1 ha2
                    rcases Finset.mem_image.mp ha2 with ⟨r, hr, rfl⟩
                    simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at ha1 hr
                    have : g = (g * r) * r⁻¹ := by group
                    rw [this] at hg; exact hg (R.mul_mem ha1 (R.inv_mem hr))
                  have hKf : Finset.univ.filter (fun a : G => a ∈ K) = Rf ∪ Rf.image (g * ·) := by
                    ext a
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_image, Rf, SetLike.mem_coe]
                    change (a ∈ R ∨ g⁻¹ * a ∈ R) ↔ a ∈ R ∨ ∃ r ∈ R, g * r = a
                    constructor
                    · rintro (h | h)
                      · exact Or.inl h
                      · exact Or.inr ⟨g⁻¹ * a, h, _root_.mul_inv_cancel_left g a⟩
                    · rintro (h | ⟨r, hr, rfl⟩)
                      · exact Or.inl h
                      · exact Or.inr (by simpa using hr)
                  rw [Fintype.card_subtype, hKf, Finset.card_union_of_disjoint hdisj,
                      Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)]
                  omega
                have hdvdK : Fintype.card K ∣ n := by
                  simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card K
                rw [hKcard, hidx', h3] at hdvdK
                rcases hdvdK with ⟨t, ht⟩
                have : 3 = 2 * t := by
                  have : Rf.card * 3 = Rf.card * (2 * t) := by nlinarith
                  exact Nat.eq_of_mul_eq_mul_left hposR this
                omega
              -- Now R, g*R, g^2*R are pairwise disjoint and cover G!
              have hd01 : Disjoint Rf (Rf.image (g * ·)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                rcases Finset.mem_image.mp ha2 with ⟨r, hr, rfl⟩
                simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at ha1 hr
                have : g = (g * r) * r⁻¹ := by group
                rw [this] at hg; exact hg (R.mul_mem ha1 (R.inv_mem hr))
              have hd02 : Disjoint Rf (Rf.image ((g * g) * ·)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                rcases Finset.mem_image.mp ha2 with ⟨r, hr, rfl⟩
                simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at ha1 hr
                have : g * g = (g * g * r) * r⁻¹ := by group
                rw [this] at hg2; exact hg2 (R.mul_mem ha1 (R.inv_mem hr))
              have hd12 : Disjoint (Rf.image (g * ·)) (Rf.image ((g * g) * ·)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                rcases Finset.mem_image.mp ha1 with ⟨r1, hr1, rfl⟩
                rcases Finset.mem_image.mp ha2 with ⟨r2, hr2, heq⟩
                simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hr1 hr2
                have h1 : g * r2 = r1 := _root_.mul_left_cancel (a := g) (by
                  calc g * (g * r2) = g * g * r2 := (mul_assoc g g r2).symm
                    _ = g * r1 := heq)
                have : g = r1 * r2⁻¹ := by rw [← h1]; group
                rw [this] at hg; exact hg (R.mul_mem hr1 (R.inv_mem hr2))
              have hun : Rf ∪ Rf.image (g * ·) ∪ Rf.image ((g * g) * ·) = Finset.univ := by
                apply Finset.eq_univ_of_card
                rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
                    Finset.card_union_of_disjoint hd01,
                    Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h),
                    Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)]
                change Rf.card + Rf.card + Rf.card = n
                rw [hidx', h3]; ring
              have hx : x ∈ Rf ∪ Rf.image (g * ·) ∪ Rf.image ((g * g) * ·) := by
                rw [hun]; exact Finset.mem_univ x
              rcases Finset.mem_union.mp hx with hx01 | hx2
              · rcases Finset.mem_union.mp hx01 with hx0 | hx1
                · exact ⟨0, x, (Finset.mem_filter.mp hx0).2, by simp⟩
                · rcases Finset.mem_image.mp hx1 with ⟨r, hr, rfl⟩
                  exact ⟨1, r, (Finset.mem_filter.mp hr).2, by simp⟩
              · rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
                exact ⟨2, r, (Finset.mem_filter.mp hr).2, by simp [sq]⟩
        -- Now β = 1 on all of G!
        rcases hcyc with ⟨g, hg⟩
        rcases hβ_ne with ⟨x, y, hxy⟩
        rcases hg x with ⟨kx, rx, hrx, rfl⟩
        rcases hg y with ⟨ky, ry, hry, rfl⟩
        have hpow_g : ∀ b : ℕ, β g (g ^ b) = 1 := by
          intro b
          induction b with
          | zero => rw [pow_zero]; exact hβ_one_r g
          | succ b ihb => rw [pow_succ, hβ_mul_r, ihb, hβ_self, one_mul]
        have hpow : ∀ (a b : ℕ), β (g ^ a) (g ^ b) = 1 := by
          intro a b
          induction a with
          | zero => rw [pow_zero]; exact hβ_one_l (g ^ b)
          | succ a iha => rw [pow_succ, hβ_mul_l, iha, hpow_g b, one_mul]
        have htriv : β (g ^ kx.val * rx) (g ^ ky.val * ry) = 1 := by
          rw [hβ_mul_l, hrx, mul_one, hβ_mul_r, hβ_inv ry (g ^ kx.val), hry, _root_.inv_one, mul_one, hpow]
        exact hxy htriv
      -- Now count {(x, y, z) : β x y = 1 ∧ β x z = 1 ∧ β y z = 1}!
      have hker_half : ∀ x : G, x ∉ R →
          2 * (Finset.univ.filter (fun y : G => β x y = 1)).card ≤ n := by
        intro x hx
        let Kx : Subgroup G :=
          { carrier := {y | β x y = 1}
            one_mem' := hβ_one_r x
            mul_mem' := fun {a b} ha hb => by
              show β x (a * b) = 1; rw [hβ_mul_r, ha, hb, one_mul]
            inv_mem' := fun {a} ha => by
              show β x a⁻¹ = 1
              have h1 := hβ_mul_r x a a⁻¹
              rw [mul_inv_cancel, hβ_one_r x, ha, one_mul] at h1
              exact h1.symm }
        have hne : Kx ≠ ⊤ := fun htop => hx (fun y => by
          have hy : y ∈ Kx := by rw [htop]; trivial
          exact hy)
        have hex : ∃ u : G, u ∉ Kx := by
          by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun u _ => h u)
        rcases hex with ⟨u, hu⟩
        set Kf := Finset.univ.filter (fun y : G => β x y = 1)
        have hdisj : Disjoint Kf (Kf.image (u * ·)) := by
          rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha2 with ⟨b, hb, rfl⟩
          simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 hb
          have : u = (u * b) * b⁻¹ := by group
          rw [this] at hu; exact hu (Kx.mul_mem ha1 (Kx.inv_mem hb))
        have hle := Finset.card_le_univ (Kf ∪ Kf.image (u * ·))
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)] at hle
        omega
      -- Bound ∑ test3 = ∑ x, ∑ y, ∑ z, test3 (x, y, z)
      have htest3_le : 32 * (∑ t : G × G × G, test3 t) ≤ 11 * n ^ 3 := by
        have hsum_eq : ∑ t : G × G × G, test3 t =
            ∑ x : G, ∑ y : G, ∑ z : G, test3 (x, y, z) := by
          simp_rw [Fintype.sum_prod_type]
        rw [hsum_eq]
        set Rc := Finset.univ.filter (fun x : G => x ∉ (R : Set G))
        have hRsum : Rf.card + Rc.card = n := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
            (p := fun x : G => x ∈ (R : Set G))
          simpa [Rf, Rc] using this
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
          (p := fun x : G => x ∈ (R : Set G))
          (f := fun x : G => ∑ y : G, ∑ z : G, test3 (x, y, z))
        rw [← hsplit]
        have hout : ∀ x ∈ Rc, 4 * (∑ y : G, ∑ z : G, test3 (x, y, z)) ≤ n ^ 2 := by
          intro x hx
          have hx' : x ∉ R := (Finset.mem_filter.mp hx).2
          have hhalf := hker_half x hx'
          have hle_prod : ∑ y : G, ∑ z : G, test3 (x, y, z) ≤
              (Finset.univ.filter (fun y : G => β x y = 1)).card *
              (Finset.univ.filter (fun z : G => β x z = 1)).card := by
            have h1 : ∀ y z : G, test3 (x, y, z) ≤
                (if β x y = 1 then 1 else 0) * (if β x z = 1 then 1 else 0) := by
              intro y z
              dsimp only [test3]
              simp only [hJz_eq_J]
              have hle1 := ite_and3_le_mul_left (E.Imem x y ∈ E.J) (E.Imem x z ∈ E.J) (E.Imem y z ∈ E.J)
              have hiff1 : E.Imem x y ∈ E.J ↔ β x y = 1 := (QuotientGroup.eq_one_iff _).symm
              have hiff2 : E.Imem x z ∈ E.J ↔ β x z = 1 := (QuotientGroup.eq_one_iff _).symm
              simpa only [hiff1, hiff2] using hle1
            calc ∑ y : G, ∑ z : G, test3 (x, y, z)
                ≤ ∑ y : G, ∑ z : G, (if β x y = 1 then 1 else 0) * (if β x z = 1 then 1 else 0) :=
                  Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => h1 y z
              _ = (∑ y : G, if β x y = 1 then 1 else 0) * (∑ z : G, if β x z = 1 then 1 else 0) :=
                  (Finset.sum_mul_sum _ _ _ _).symm
              _ = _ := by rw [← Finset.card_filter]
          nlinarith
        have hin : ∀ x ∈ Rf, 2 * (∑ y : G, ∑ z : G, test3 (x, y, z)) ≤ (n + Rf.card) * n := by
          intro x _
          have hle_y : ∑ y : G, ∑ z : G, test3 (x, y, z) ≤
              ∑ y : G, (Finset.univ.filter (fun z : G => β y z = 1)).card := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun z _ => ?_
            dsimp only [test3]
            simp only [hJz_eq_J]
            have hle1 := ite_and3_le_third (E.Imem x y ∈ E.J) (E.Imem x z ∈ E.J) (E.Imem y z ∈ E.J)
            have hiff3 : E.Imem y z ∈ E.J ↔ β y z = 1 := (QuotientGroup.eq_one_iff _).symm
            simpa only [hiff3] using hle1
          have hsplit_y := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
            (p := fun y : G => y ∈ (R : Set G))
            (f := fun y : G => (Finset.univ.filter (fun z : G => β y z = 1)).card)
          have h1 : ∑ y ∈ Rf, (Finset.univ.filter (fun z : G => β y z = 1)).card ≤ Rf.card * n := by
            calc ∑ y ∈ Rf, (Finset.univ.filter (fun z : G => β y z = 1)).card
                ≤ ∑ _y ∈ Rf, n := Finset.sum_le_sum fun y _ => Finset.card_le_univ _
              _ = Rf.card * n := by rw [Finset.sum_const, smul_eq_mul]
          have h2 : 2 * ∑ y ∈ Rc, (Finset.univ.filter (fun z : G => β y z = 1)).card ≤ Rc.card * n := by
            rw [Finset.mul_sum]
            calc ∑ y ∈ Rc, 2 * (Finset.univ.filter (fun z : G => β y z = 1)).card
                ≤ ∑ _y ∈ Rc, n := Finset.sum_le_sum fun y hy => hker_half y (Finset.mem_filter.mp hy).2
              _ = Rc.card * n := by rw [Finset.sum_const, smul_eq_mul]
          have h3 : ∑ y : G, (Finset.univ.filter (fun z : G => β y z = 1)).card =
              ∑ y ∈ Rf, (Finset.univ.filter (fun z : G => β y z = 1)).card +
              ∑ y ∈ Rc, (Finset.univ.filter (fun z : G => β y z = 1)).card := hsplit_y.symm
          nlinarith
        have hsum_out : 4 * ∑ x ∈ Rc, ∑ y : G, ∑ z : G, test3 (x, y, z) ≤ Rc.card * n ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ x ∈ Rc, 4 * ∑ y : G, ∑ z : G, test3 (x, y, z)
              ≤ ∑ _x ∈ Rc, n ^ 2 := Finset.sum_le_sum hout
            _ = Rc.card * n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        have hsum_in : 2 * ∑ x ∈ Rf, ∑ y : G, ∑ z : G, test3 (x, y, z) ≤ Rf.card * ((n + Rf.card) * n) := by
          rw [Finset.mul_sum]
          calc ∑ x ∈ Rf, 2 * ∑ y : G, ∑ z : G, test3 (x, y, z)
              ≤ ∑ _x ∈ Rf, ((n + Rf.card) * n) := Finset.sum_le_sum hin
            _ = Rf.card * ((n + Rf.card) * n) := by rw [Finset.sum_const, smul_eq_mul]
        have h4sum : 4 * (∑ x ∈ Rf, ∑ y : G, ∑ z : G, test3 (x, y, z) +
            ∑ x ∈ Rc, ∑ y : G, ∑ z : G, test3 (x, y, z)) ≤
            Rc.card * n ^ 2 + 2 * Rf.card * ((n + Rf.card) * n) := by linarith
        have hRf2 : 16 * Rf.card ^ 2 ≤ n ^ 2 := by nlinarith
        have hRf_n2 : 4 * (Rf.card * n ^ 2) ≤ n ^ 3 := by
          calc 4 * (Rf.card * n ^ 2) = (4 * Rf.card) * n ^ 2 := by ring
            _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hR_le
            _ = n ^ 3 := by ring
        have hRf2_n : 16 * (Rf.card ^ 2 * n) ≤ n ^ 3 := by
          calc 16 * (Rf.card ^ 2 * n) = (16 * Rf.card ^ 2) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right _ hRf2
            _ = n ^ 3 := by ring
        have hcube : 8 * (Rc.card * n ^ 2 + 2 * Rf.card * ((n + Rf.card) * n)) ≤ 11 * n ^ 3 := by
          have hexp : 8 * (Rc.card * n ^ 2 + 2 * Rf.card * ((n + Rf.card) * n)) =
              8 * (Rc.card + Rf.card) * n ^ 2 + 8 * (Rf.card * n ^ 2) + 16 * (Rf.card ^ 2 * n) := by ring
          rw [hexp, add_comm Rc.card Rf.card, hRsum]
          have : 8 * n * n ^ 2 = 8 * n ^ 3 := by ring
          omega
        change 32 * (∑ x ∈ Rf, ∑ y : G, ∑ z : G, test3 (x, y, z) +
            ∑ x ∈ Rc, ∑ y : G, ∑ z : G, test3 (x, y, z)) ≤ 11 * n ^ 3
        omega
      rw [hprobG, div_le_iff₀ (pow_pos hn_qpos 3)]
      have hcast : (32 : ℚ) * (goodG.card : ℚ) ≤ 11 * (n : ℚ) ^ 3 := by
        exact_mod_cast (show 32 * goodG.card ≤ 11 * n ^ 3 by nlinarith)
      linarith
    · -- Case 2: D0 / J is abelian and EK 1 ≠ ⊤!
      -- Every EK z = EK 1 is proper (2 * |EK 1| ≤ n) and contains commutator G!
      set Ef := Finset.univ.filter (fun x : G => x ∈ (E.EK 1 : Set G))
      have hE_half : 2 * Ef.card ≤ n := by
        have hex : ∃ g : G, g ∉ E.EK 1 := by
          by_contra h; push Not at h; exact hEKtop (eq_top_iff.mpr fun g _ => h g)
        rcases hex with ⟨g, hg⟩
        have hdisj : Disjoint Ef (Ef.image (g * ·)) := by
          rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha2 with ⟨b, hb, rfl⟩
          simp only [Ef, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at ha1 hb
          have : g = (g * b) * b⁻¹ := by group
          rw [this] at hg; exact hg ((E.EK 1).mul_mem ha1 ((E.EK 1).inv_mem hb))
        have hle := Finset.card_le_univ (Ef ∪ Ef.image (g * ·))
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)] at hle
        omega
      -- Use sum_H_coset_avg on test3!
      -- On any triple of cosets (x0, y0, z0):
      -- If x0, y0, z0 ∈ EK 1, inner sum ≤ m^3.
      -- If at least one (say x0) is ∉ EK 1, then for every h1 ∈ H, h1 * x0 ∉ EK 1 = EK z0 = EK y0,
      -- so by half_coset_lemma on h2 and h3, inner sum ≤ m^3 / 4!
      have hcoset_bound : ∀ x0 y0 z0 : G,
          4 * ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
            test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤
          if x0 ∈ E.EK 1 ∧ y0 ∈ E.EK 1 ∧ z0 ∈ E.EK 1 then 4 * m ^ 3 else m ^ 3 := by
        intro x0 y0 z0
        by_cases hall : x0 ∈ E.EK 1 ∧ y0 ∈ E.EK 1 ∧ z0 ∈ E.EK 1
        · rw [if_pos hall]
          have hle : ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
              test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤ m ^ 3 := by
            calc _ ≤ ∑ _h1 : commutator G, ∑ _h2 : commutator G, ∑ _h3 : commutator G, (1 : ℕ) :=
                  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                    by dsimp only [test3]; split_ifs <;> omega
              _ = m ^ 3 := by simp [Finset.sum_const, smul_eq_mul, m]; ring
          omega
        · rw [if_neg hall]
          -- Helper for membership invariance under H ≤ EK 1
          have hHinv : ∀ (h : commutator G) (g : G), h.1 * g ∈ E.EK 1 ↔ g ∈ E.EK 1 := fun h g =>
            ⟨fun hh => by
              have := (E.EK 1).mul_mem ((E.EK 1).inv_mem (hH_le_EK1 h.2)) hh
              simpa [mul_assoc] using this,
             fun hg => (E.EK 1).mul_mem (hH_le_EK1 h.2) hg⟩
          by_cases hx : x0 ∉ E.EK 1
          · -- Fix h1: h1*x0 ∉ EK z0 and ∉ EK y0, so h2 and h3 each have ≤ m/2 choices!
            have hinner : ∀ h1 : commutator G,
                4 * ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤ m ^ 2 := by
              intro h1
              have hx1 : h1.1 * x0 ∉ E.EK 1 := fun h => hx ((hHinv h1 x0).mp h)
              have hb2 := hhalf_right z0 (h1.1 * x0) y0 (by rw [hEK_eq]; exact hx1)
              have hb3 := hhalf_right y0 (h1.1 * x0) z0 (by rw [hEK_eq]; exact hx1)
              have hle : ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤
                  (Finset.univ.filter (fun h2 : commutator G => E.Imem (h1.1 * x0) (h2.1 * y0) ∈ E.Jz z0)).card *
                  (Finset.univ.filter (fun h3 : commutator G => E.Imem (h1.1 * x0) (h3.1 * z0) ∈ E.Jz y0)).card := by
                calc _ ≤ ∑ h2 : commutator G, ∑ h3 : commutator G,
                      (if E.Imem (h1.1 * x0) (h2.1 * y0) ∈ E.Jz z0 then 1 else 0) *
                      (if E.Imem (h1.1 * x0) (h3.1 * z0) ∈ E.Jz y0 then 1 else 0) := by
                      refine Finset.sum_le_sum fun h2 _ => Finset.sum_le_sum fun h3 _ => ?_
                      dsimp only [test3]
                      rw [hJz_left h3 z0, hJz_left h2 y0]
                      exact ite_and3_le_mul_left _ _ _
                  _ = _ := by rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter]
              nlinarith
            rw [Finset.mul_sum]
            calc ∑ h1 : commutator G, 4 * ∑ h2 : commutator G, ∑ h3 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
                ≤ ∑ _h1 : commutator G, m ^ 2 := Finset.sum_le_sum fun h1 _ => hinner h1
              _ = m ^ 3 := by simp [Finset.sum_const, smul_eq_mul, m]; ring
          · by_cases hy : y0 ∉ E.EK 1
            · -- Swap h1 and h2; fix h2: h2*y0 ∉ EK z0 and ∉ EK x0!
              have hswap : ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) =
                  ∑ h2 : commutator G, ∑ h1 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) := Finset.sum_comm
              rw [hswap, Finset.mul_sum]
              have hinner : ∀ h2 : commutator G,
                  4 * ∑ h1 : commutator G, ∑ h3 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤ m ^ 2 := by
                intro h2
                have hy2 : h2.1 * y0 ∉ E.EK 1 := fun h => hy ((hHinv h2 y0).mp h)
                have hb1 := hhalf_left z0 (h2.1 * y0) x0 (by rw [hEK_eq]; exact hy2)
                have hb3 := hhalf_right x0 (h2.1 * y0) z0 (by rw [hEK_eq]; exact hy2)
                have hle : ∑ h1 : commutator G, ∑ h3 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤
                    (Finset.univ.filter (fun h1 : commutator G => E.Imem (h1.1 * x0) (h2.1 * y0) ∈ E.Jz z0)).card *
                    (Finset.univ.filter (fun h3 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
                  calc _ ≤ ∑ h1 : commutator G, ∑ h3 : commutator G,
                        (if E.Imem (h1.1 * x0) (h2.1 * y0) ∈ E.Jz z0 then 1 else 0) *
                        (if E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0 then 1 else 0) := by
                        refine Finset.sum_le_sum fun h1 _ => Finset.sum_le_sum fun h3 _ => ?_
                        dsimp only [test3]
                        rw [hJz_left h3 z0, hJz_left h1 x0]
                        exact ite_and3_le_mul_mid _ _ _
                    _ = _ := by rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter]
                nlinarith
              calc ∑ h2 : commutator G, 4 * ∑ h1 : commutator G, ∑ h3 : commutator G,
                      test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
                  ≤ ∑ _h2 : commutator G, m ^ 2 := Finset.sum_le_sum fun h2 _ => hinner h2
                _ = m ^ 3 := by simp [Finset.sum_const, smul_eq_mul, m]; ring
            · -- z0 ∉ E.EK 1!
              have hz : z0 ∉ E.EK 1 := by push Not at hx hy; tauto
              have hswap : ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) =
                  ∑ h3 : commutator G, ∑ h1 : commutator G, ∑ h2 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
                trans ∑ h1 : commutator G, ∑ h3 : commutator G, ∑ h2 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · exact Finset.sum_comm
              rw [hswap, Finset.mul_sum]
              have hinner : ∀ h3 : commutator G,
                  4 * ∑ h1 : commutator G, ∑ h2 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤ m ^ 2 := by
                intro h3
                have hz3 : h3.1 * z0 ∉ E.EK 1 := fun h => hz ((hHinv h3 z0).mp h)
                have hb1 := hhalf_left y0 (h3.1 * z0) x0 (by rw [hEK_eq]; exact hz3)
                have hb2 := hhalf_left x0 (h3.1 * z0) y0 (by rw [hEK_eq]; exact hz3)
                have hle : ∑ h1 : commutator G, ∑ h2 : commutator G,
                    test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) ≤
                    (Finset.univ.filter (fun h1 : commutator G => E.Imem (h1.1 * x0) (h3.1 * z0) ∈ E.Jz y0)).card *
                    (Finset.univ.filter (fun h2 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
                  calc _ ≤ ∑ h1 : commutator G, ∑ h2 : commutator G,
                        (if E.Imem (h1.1 * x0) (h3.1 * z0) ∈ E.Jz y0 then 1 else 0) *
                        (if E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0 then 1 else 0) := by
                        refine Finset.sum_le_sum fun h1 _ => Finset.sum_le_sum fun h2 _ => ?_
                        dsimp only [test3]
                        rw [hJz_left h2 y0, hJz_left h1 x0]
                        exact ite_and3_le_mul_right _ _ _
                    _ = _ := by rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter]
                nlinarith
              calc ∑ h3 : commutator G, 4 * ∑ h1 : commutator G, ∑ h2 : commutator G,
                      test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
                  ≤ ∑ _h3 : commutator G, m ^ 2 := Finset.sum_le_sum fun h3 _ => hinner h3
                _ = m ^ 3 := by simp [Finset.sum_const, smul_eq_mul, m]; ring
      -- Average over all (x0, y0, z0) ∈ G^3 via sum_H_coset_avg!
      have havg := sum_H_coset_avg test3
      have hsum_bound : 4 * (m ^ 3 * ∑ t : G × G × G, test3 t) ≤ (3 * Ef.card ^ 3 + n ^ 3) * m ^ 3 := by
        rw [havg, Finset.mul_sum]
        calc ∑ x0 : G, 4 * ∑ y0 : G, ∑ z0 : G,
                ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
            = ∑ x0 : G, ∑ y0 : G, ∑ z0 : G,
                4 * ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                  test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y0 _ => Finset.mul_sum _ _ _
          _ ≤ ∑ x0 : G, ∑ y0 : G, ∑ z0 : G,
                (if x0 ∈ E.EK 1 ∧ y0 ∈ E.EK 1 ∧ z0 ∈ E.EK 1 then 4 * m ^ 3 else m ^ 3) :=
              Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun y0 _ =>
                Finset.sum_le_sum fun z0 _ => hcoset_bound x0 y0 z0
          _ = (3 * Ef.card ^ 3 + n ^ 3) * m ^ 3 := by
              have hrew : ∀ x0 y0 z0 : G,
                  (if x0 ∈ E.EK 1 ∧ y0 ∈ E.EK 1 ∧ z0 ∈ E.EK 1 then 4 * m ^ 3 else m ^ 3) =
                  m ^ 3 + 3 * m ^ 3 * ((if x0 ∈ (E.EK 1 : Set G) then 1 else 0) *
                    ((if y0 ∈ (E.EK 1 : Set G) then 1 else 0) *
                     (if z0 ∈ (E.EK 1 : Set G) then 1 else 0))) := by
                intro x0 y0 z0
                by_cases hx0 : x0 ∈ E.EK 1 <;> by_cases hy0 : y0 ∈ E.EK 1 <;> by_cases hz0 : z0 ∈ E.EK 1 <;>
                  simp only [hx0, hy0, hz0, SetLike.mem_coe, and_self, and_false, false_and, ↓reduceIte] <;> ring
              simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hconst : ∑ _x0 : G, ∑ _y0 : G, ∑ _z0 : G, m ^ 3 = n ^ 3 * m ^ 3 := by
                simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, n]; ring
              rw [hconst]
              simp_rw [← Finset.sum_mul, ← Finset.card_filter]
              change n ^ 3 * m ^ 3 + 3 * m ^ 3 * (Ef.card * (Ef.card * Ef.card)) =
                (3 * Ef.card ^ 3 + n ^ 3) * m ^ 3
              ring
      have hm3_pos : 0 < m ^ 3 := pow_pos hm_pos 3
      have h4test : 4 * ∑ t : G × G × G, test3 t ≤ 3 * Ef.card ^ 3 + n ^ 3 := by
        have : (4 * ∑ t : G × G × G, test3 t) * m ^ 3 ≤ (3 * Ef.card ^ 3 + n ^ 3) * m ^ 3 := by
          nlinarith
        exact Nat.le_of_mul_le_mul_right this hm3_pos
      have hEf3 : 8 * Ef.card ^ 3 ≤ n ^ 3 := by
        calc 8 * Ef.card ^ 3 = (2 * Ef.card) ^ 3 := by ring
          _ ≤ n ^ 3 := Nat.pow_le_pow_left hE_half 3
      have h32good : 32 * goodG.card ≤ 11 * n ^ 3 := by nlinarith
      rw [hprobG, div_le_iff₀ (pow_pos hn_qpos 3)]
      have hcast : (32 : ℚ) * (goodG.card : ℚ) ≤ 11 * (n : ℚ) ^ 3 := by exact_mod_cast h32good
      linarith
  · -- Case 1: D0 / J is NONABELIAN!
    set QJ := E.D0 ⧸ E.J
    set ZJ := Subgroup.center QJ
    set idx := Fintype.card (QJ ⧸ ZJ)
    have hidx_eq : Fintype.card ZJ * idx = Fintype.card QJ := by
      have h := Subgroup.card_mul_index ZJ
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card] at h
      exact h
    have hZle : 4 * Fintype.card ZJ ≤ Fintype.card QJ := by
      have h := four_mul_card_center_le hab
      simpa only [Nat.card_eq_fintype_card] using h
    have hZpos : 0 < Fintype.card ZJ := Fintype.card_pos_iff.mpr ⟨⟨1, ZJ.one_mem⟩⟩
    have hidx_ge4 : 4 ≤ idx := by nlinarith
    -- For every z, x0 ∈ G, idx * |{h ∈ H : h * x0 ∈ EK z}| ≤ m!
    have hcoset_idx : ∀ z x0 : G,
        idx * (Finset.univ.filter (fun h : commutator G => h.1 * x0 ∈ E.EK z)).card ≤ m := by
      intro z x0
      have h1 := card_H_coset_inter_subgroup (E.EK z) x0
      have h2 := E.index_H_inter_EK z
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
      let eqv := E.quotientJzEquivJ z
      have hcard_Q : Fintype.card (E.D0 ⧸ E.Jz z) = Fintype.card QJ := Fintype.card_congr eqv.toEquiv
      have hcard_Z : (Finset.univ.filter (fun q : E.D0 ⧸ E.Jz z =>
          q ∈ Subgroup.center (E.D0 ⧸ E.Jz z))).card = Fintype.card ZJ := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij (fun q _ => eqv q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZJ, Subgroup.mem_center_iff] at hq ⊢
          intro r
          rcases eqv.surjective r with ⟨r0, rfl⟩
          rw [← map_mul, ← map_mul, hq r0]
        · intro q1 _ q2 _ h; exact eqv.injective h
        · intro r hr
          refine ⟨eqv.symm r, ?_, eqv.apply_symm_apply r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZJ, Subgroup.mem_center_iff] at hr ⊢
          intro q0
          apply eqv.injective
          rw [map_mul, map_mul, eqv.apply_symm_apply]
          exact hr (eqv q0)
      have hHcard : (Finset.univ.filter (fun h : G => h ∈ commutator G)).card = m :=
        (Fintype.card_subtype _).symm
      rw [hcard_Q, hcard_Z, hHcard, ← hidx_eq] at h2
      have h3 : m = (Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ E.EK z)).card * idx := by
        have : m * Fintype.card ZJ =
            ((Finset.univ.filter (fun h : G => h ∈ commutator G ∧ h ∈ E.EK z)).card * idx) *
            Fintype.card ZJ := by linarith
        exact Nat.eq_of_mul_eq_mul_right hZpos this
      nlinarith
    -- Now bound the inner triple sum on any fixed triple of H-cosets (x0, y0, z0)!
    have htriple_coset : ∀ x0 y0 z0 : G,
        4 * idx ^ 2 * (∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
          test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)) ≤
        (idx ^ 2 + idx + 2) * m ^ 3 := by
      intro x0 y0 z0
      let C : commutator G → ℕ := fun h1 =>
        ∑ h2 : commutator G, ∑ h3 : commutator G, test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
      have hC_bound : ∀ h1 : commutator G,
          4 * idx * C h1 ≤
          (if h1.1 * x0 ∈ E.EK z0 then
            (if h1.1 * x0 ∈ E.EK y0 then 2 * idx + 2 else idx + 2)
           else
            (if h1.1 * x0 ∈ E.EK y0 then idx + 2 else idx)) * m ^ 2 := by
        intro h1
        set x := h1.1 * x0
        by_cases hxz : x ∈ E.EK z0 <;> by_cases hxy : x ∈ E.EK y0
        · rw [if_pos hxz, if_pos hxy]
          have hle : C h1 ≤ ∑ h2 : commutator G,
              (Finset.univ.filter (fun h3 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
            refine Finset.sum_le_sum fun h2 _ => ?_
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun h3 _ => ?_
            dsimp only [test3]; rw [hJz_left h1 x0]; exact ite_and3_le_third _ _ _
          set Ey := Finset.univ.filter (fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0)
          set Eyc := Finset.univ.filter (fun h2 : commutator G => h2.1 * y0 ∉ E.EK x0)
          have hEsum : Ey.card + Eyc.card = m := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (commutator G)))
              (p := fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0)
            simpa [Ey, Eyc, m] using this
          have hEy_le : idx * Ey.card ≤ m := hcoset_idx x0 y0
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (commutator G)))
            (p := fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0)
            (f := fun h2 : commutator G =>
              (Finset.univ.filter (fun h3 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card)
          have h1s : ∑ h2 ∈ Ey, (Finset.univ.filter (fun h3 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Ey.card * m := by
            calc _ ≤ ∑ _h2 ∈ Ey, m := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
              _ = Ey.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2s : 2 * ∑ h2 ∈ Eyc, (Finset.univ.filter (fun h3 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Eyc.card * m := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ _h2 ∈ Eyc, m := Finset.sum_le_sum fun h2 hh2 =>
                  hhalf_right x0 (h2.1 * y0) z0 (Finset.mem_filter.mp hh2).2
              _ = Eyc.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2C : 2 * C h1 ≤ (Ey.card + m) * m := by
            have hsp : ∑ h2 : commutator G, (Finset.univ.filter (fun h3 : commutator G =>
                E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card =
                ∑ h2 ∈ Ey, (Finset.univ.filter (fun h3 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card +
                ∑ h2 ∈ Eyc, (Finset.univ.filter (fun h3 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := hsplit.symm
            have hmul : (Ey.card + m) * m = 2 * (Ey.card * m) + Eyc.card * m := by
              rw [← hEsum]; ring
            omega
          calc 4 * idx * C h1 = 2 * idx * (2 * C h1) := by ring
            _ ≤ 2 * idx * ((Ey.card + m) * m) := Nat.mul_le_mul_left _ h2C
            _ = 2 * ((idx * Ey.card) * m) + 2 * idx * m ^ 2 := by ring
            _ ≤ 2 * (m * m) + 2 * idx * m ^ 2 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hEy_le)) _
            _ = (2 * idx + 2) * m ^ 2 := by ring
        · rw [if_pos hxz, if_neg hxy]
          set Sz := Finset.univ.filter (fun h3 : commutator G => E.Imem x (h3.1 * z0) ∈ E.Jz y0)
          have hSz_half : 2 * Sz.card ≤ m := hhalf_right y0 x z0 hxy
          have hle : C h1 ≤ ∑ h3 ∈ Sz,
              (Finset.univ.filter (fun h2 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
            calc C h1 = ∑ h3 : commutator G, ∑ h2 : commutator G, test3 (x, h2.1 * y0, h3.1 * z0) :=
                  Finset.sum_comm
              _ = ∑ h3 ∈ Sz, ∑ h2 : commutator G, test3 (x, h2.1 * y0, h3.1 * z0) := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun h3 _ hnot => ?_
                  refine Finset.sum_eq_zero fun h2 _ => ?_
                  dsimp only [test3]; rw [hJz_left h2 y0]
                  rw [if_neg]; intro h; apply hnot
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩
              _ ≤ ∑ h3 ∈ Sz, (Finset.univ.filter (fun h2 : commutator G =>
                    E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
                  refine Finset.sum_le_sum fun h3 _ => ?_
                  rw [Finset.card_filter]
                  refine Finset.sum_le_sum fun h2 _ => ?_
                  dsimp only [test3]; rw [hJz_left h1 x0]; exact ite_and3_le_third _ _ _
          set Sz1 := Sz.filter (fun h3 : commutator G => h3.1 * z0 ∈ E.EK x0)
          set Sz2 := Sz.filter (fun h3 : commutator G => h3.1 * z0 ∉ E.EK x0)
          have hSz_sum : Sz1.card + Sz2.card = Sz.card :=
            Finset.card_filter_add_card_filter_not _
          have hSz1_le : idx * Sz1.card ≤ m := by
            have hsub : Sz1 ⊆ Finset.univ.filter (fun h3 : commutator G => h3.1 * z0 ∈ E.EK x0) := by
              intro h3 hh3; simp only [Sz1, Finset.mem_filter, Finset.mem_univ, true_and] at hh3 ⊢; exact hh3.2
            exact le_trans (Nat.mul_le_mul_left idx (Finset.card_le_card hsub)) (hcoset_idx x0 z0)
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := Sz)
            (p := fun h3 : commutator G => h3.1 * z0 ∈ E.EK x0)
            (f := fun h3 : commutator G =>
              (Finset.univ.filter (fun h2 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card)
          have h1s : ∑ h3 ∈ Sz1, (Finset.univ.filter (fun h2 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Sz1.card * m := by
            calc _ ≤ ∑ _h3 ∈ Sz1, m := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
              _ = Sz1.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2s : 2 * ∑ h3 ∈ Sz2, (Finset.univ.filter (fun h2 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Sz2.card * m := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ _h3 ∈ Sz2, m := Finset.sum_le_sum fun h3 hh3 =>
                  hhalf_left x0 (h3.1 * z0) y0 (Finset.mem_filter.mp hh3).2
              _ = Sz2.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2C : 2 * C h1 ≤ (Sz1.card + Sz.card) * m := by
            have hsp : ∑ h3 ∈ Sz, (Finset.univ.filter (fun h2 : commutator G =>
                E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card =
                ∑ h3 ∈ Sz1, (Finset.univ.filter (fun h2 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card +
                ∑ h3 ∈ Sz2, (Finset.univ.filter (fun h2 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := hsplit.symm
            have hmul : (Sz1.card + Sz.card) * m = 2 * (Sz1.card * m) + Sz2.card * m := by
              rw [← hSz_sum]; ring
            omega
          calc 4 * idx * C h1 = 2 * idx * (2 * C h1) := by ring
            _ ≤ 2 * idx * ((Sz1.card + Sz.card) * m) := Nat.mul_le_mul_left _ h2C
            _ = 2 * ((idx * Sz1.card) * m) + idx * ((2 * Sz.card) * m) := by ring
            _ ≤ 2 * (m * m) + idx * (m * m) :=
                Nat.add_le_add
                  (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hSz1_le))
                  (Nat.mul_le_mul_left idx (Nat.mul_le_mul_right m hSz_half))
            _ = (idx + 2) * m ^ 2 := by ring
        · rw [if_neg hxz, if_pos hxy]
          set Sy := Finset.univ.filter (fun h2 : commutator G => E.Imem x (h2.1 * y0) ∈ E.Jz z0)
          have hSy_half : 2 * Sy.card ≤ m := hhalf_right z0 x y0 hxz
          have hle : C h1 ≤ ∑ h2 ∈ Sy,
              (Finset.univ.filter (fun h3 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
            calc C h1 = ∑ h2 ∈ Sy, ∑ h3 : commutator G, test3 (x, h2.1 * y0, h3.1 * z0) := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun h2 _ hnot => ?_
                  refine Finset.sum_eq_zero fun h3 _ => ?_
                  dsimp only [test3]; rw [hJz_left h3 z0]
                  rw [if_neg]; intro h; apply hnot
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
              _ ≤ ∑ h2 ∈ Sy, (Finset.univ.filter (fun h3 : commutator G =>
                    E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := by
                  refine Finset.sum_le_sum fun h2 _ => ?_
                  rw [Finset.card_filter]
                  refine Finset.sum_le_sum fun h3 _ => ?_
                  dsimp only [test3]; rw [hJz_left h1 x0]; exact ite_and3_le_third _ _ _
          set Sy1 := Sy.filter (fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0)
          set Sy2 := Sy.filter (fun h2 : commutator G => h2.1 * y0 ∉ E.EK x0)
          have hSy_sum : Sy1.card + Sy2.card = Sy.card :=
            Finset.card_filter_add_card_filter_not _
          have hSy1_le : idx * Sy1.card ≤ m := by
            have hsub : Sy1 ⊆ Finset.univ.filter (fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0) := by
              intro h2 hh2; simp only [Sy1, Finset.mem_filter, Finset.mem_univ, true_and] at hh2 ⊢; exact hh2.2
            exact le_trans (Nat.mul_le_mul_left idx (Finset.card_le_card hsub)) (hcoset_idx x0 y0)
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := Sy)
            (p := fun h2 : commutator G => h2.1 * y0 ∈ E.EK x0)
            (f := fun h2 : commutator G =>
              (Finset.univ.filter (fun h3 : commutator G => E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card)
          have h1s : ∑ h2 ∈ Sy1, (Finset.univ.filter (fun h3 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Sy1.card * m := by
            calc _ ≤ ∑ _h2 ∈ Sy1, m := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
              _ = Sy1.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2s : 2 * ∑ h2 ∈ Sy2, (Finset.univ.filter (fun h3 : commutator G =>
              E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card ≤ Sy2.card * m := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ _h2 ∈ Sy2, m := Finset.sum_le_sum fun h2 hh2 =>
                  hhalf_right x0 (h2.1 * y0) z0 (Finset.mem_filter.mp hh2).2
              _ = Sy2.card * m := by rw [Finset.sum_const, smul_eq_mul]
          have h2C : 2 * C h1 ≤ (Sy1.card + Sy.card) * m := by
            have hsp : ∑ h2 ∈ Sy, (Finset.univ.filter (fun h3 : commutator G =>
                E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card =
                ∑ h2 ∈ Sy1, (Finset.univ.filter (fun h3 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card +
                ∑ h2 ∈ Sy2, (Finset.univ.filter (fun h3 : commutator G =>
                  E.Imem (h2.1 * y0) (h3.1 * z0) ∈ E.Jz x0)).card := hsplit.symm
            have hmul : (Sy1.card + Sy.card) * m = 2 * (Sy1.card * m) + Sy2.card * m := by
              rw [← hSy_sum]; ring
            omega
          calc 4 * idx * C h1 = 2 * idx * (2 * C h1) := by ring
            _ ≤ 2 * idx * ((Sy1.card + Sy.card) * m) := Nat.mul_le_mul_left _ h2C
            _ = 2 * ((idx * Sy1.card) * m) + idx * ((2 * Sy.card) * m) := by ring
            _ ≤ 2 * (m * m) + idx * (m * m) :=
                Nat.add_le_add
                  (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hSy1_le))
                  (Nat.mul_le_mul_left idx (Nat.mul_le_mul_right m hSy_half))
            _ = (idx + 2) * m ^ 2 := by ring
        · rw [if_neg hxz, if_neg hxy]
          have hb2 := hhalf_right z0 x y0 hxz
          have hb3 := hhalf_right y0 x z0 hxy
          set c2 := (Finset.univ.filter (fun h2 : commutator G => E.Imem x (h2.1 * y0) ∈ E.Jz z0)).card
          set c3 := (Finset.univ.filter (fun h3 : commutator G => E.Imem x (h3.1 * z0) ∈ E.Jz y0)).card
          have hle : C h1 ≤ c2 * c3 := by
            calc C h1 ≤ ∑ h2 : commutator G, ∑ h3 : commutator G,
                  (if E.Imem x (h2.1 * y0) ∈ E.Jz z0 then 1 else 0) *
                  (if E.Imem x (h3.1 * z0) ∈ E.Jz y0 then 1 else 0) := by
                  refine Finset.sum_le_sum fun h2 _ => Finset.sum_le_sum fun h3 _ => ?_
                  dsimp only [test3]; rw [hJz_left h3 z0, hJz_left h2 y0]; exact ite_and3_le_mul_left _ _ _
              _ = _ := by rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter]
          have h4c : 4 * C h1 ≤ m ^ 2 := by
            calc 4 * C h1 ≤ 4 * (c2 * c3) := Nat.mul_le_mul_left 4 hle
              _ = (2 * c2) * (2 * c3) := by ring
              _ ≤ m * m := Nat.mul_le_mul hb2 hb3
              _ = m ^ 2 := by ring
          calc 4 * idx * C h1 = idx * (4 * C h1) := by ring
            _ ≤ idx * m ^ 2 := Nat.mul_le_mul_left idx h4c
      -- Sum hC_bound over h1 ∈ commutator G!
      set A := (Finset.univ.filter (fun h1 : commutator G => h1.1 * x0 ∈ E.EK z0)).card
      set B := (Finset.univ.filter (fun h1 : commutator G => h1.1 * x0 ∈ E.EK y0)).card
      set W := (Finset.univ.filter (fun h1 : commutator G => h1.1 * x0 ∈ E.EK z0 ∧ h1.1 * x0 ∈ E.EK y0)).card
      have hA : idx * A ≤ m := hcoset_idx z0 x0
      have hB : idx * B ≤ m := hcoset_idx y0 x0
      have hW : W ≤ A := Finset.card_le_card (fun h1 hh1 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 ⊢; exact hh1.1)
      have hWidx : idx * W ≤ m := le_trans (Nat.mul_le_mul_left idx hW) hA
      have hsumC : 4 * idx * ∑ h1 : commutator G, C h1 ≤ (idx * m + 2 * A + 2 * B + (idx - 2) * W) * m ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ h1 : commutator G, 4 * idx * C h1
            ≤ ∑ h1 : commutator G,
                (if h1.1 * x0 ∈ E.EK z0 then
                  (if h1.1 * x0 ∈ E.EK y0 then 2 * idx + 2 else idx + 2)
                 else
                  (if h1.1 * x0 ∈ E.EK y0 then idx + 2 else idx)) * m ^ 2 :=
              Finset.sum_le_sum fun h1 _ => hC_bound h1
          _ = (∑ h1 : commutator G,
                (idx + (if h1.1 * x0 ∈ E.EK z0 then 2 else 0) +
                 (if h1.1 * x0 ∈ E.EK y0 then 2 else 0) +
                 (if h1.1 * x0 ∈ E.EK z0 ∧ h1.1 * x0 ∈ E.EK y0 then idx - 2 else 0))) * m ^ 2 := by
              rw [← Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun h1 _ => ?_
              by_cases h1z : h1.1 * x0 ∈ E.EK z0 <;> by_cases h1y : h1.1 * x0 ∈ E.EK y0 <;>
                simp only [h1z, h1y, and_self, and_false, false_and, ↓reduceIte] <;> omega
          _ = (idx * m + 2 * A + 2 * B + (idx - 2) * W) * m ^ 2 := by
              congr 1
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                Finset.sum_ite, Finset.sum_const_zero, add_zero, A, B, W, m]
              ring
      have hidx_sub : (idx - 2) * (idx * W) ≤ (idx - 2) * m := Nat.mul_le_mul_left _ hWidx
      have hfinal : idx * (idx * m + 2 * A + 2 * B + (idx - 2) * W) ≤ (idx ^ 2 + idx + 2) * m := by
        have hexp : idx * (idx * m + 2 * A + 2 * B + (idx - 2) * W) =
            idx ^ 2 * m + 2 * (idx * A) + 2 * (idx * B) + (idx - 2) * (idx * W) := by ring
        have hsub : (idx - 2) * m + 2 * m = idx * m := by
          have : (idx - 2 + 2) * m = idx * m := by rw [Nat.sub_add_cancel (by omega : 2 ≤ idx)]
          linarith
        rw [hexp]
        have h1 : idx ^ 2 * m + 2 * (idx * A) + 2 * (idx * B) + (idx - 2) * (idx * W) ≤
            idx ^ 2 * m + 2 * m + 2 * m + (idx - 2) * m := by omega
        linarith
      calc 4 * idx ^ 2 * ∑ h1 : commutator G, C h1
          = idx * (4 * idx * ∑ h1 : commutator G, C h1) := by ring
        _ ≤ idx * ((idx * m + 2 * A + 2 * B + (idx - 2) * W) * m ^ 2) :=
            Nat.mul_le_mul_left idx hsumC
        _ = idx * (idx * m + 2 * A + 2 * B + (idx - 2) * W) * m ^ 2 := by ring
        _ ≤ (idx ^ 2 + idx + 2) * m * m ^ 2 := Nat.mul_le_mul_right _ hfinal
        _ = (idx ^ 2 + idx + 2) * m ^ 3 := by ring
    have havg := sum_H_coset_avg test3
    have hglobal : 4 * idx ^ 2 * (m ^ 3 * ∑ t : G × G × G, test3 t) ≤
        (idx ^ 2 + idx + 2) * m ^ 3 * n ^ 3 := by
      rw [havg, Finset.mul_sum]
      calc ∑ x0 : G, 4 * idx ^ 2 * ∑ y0 : G, ∑ z0 : G,
              ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0)
          = ∑ x0 : G, ∑ y0 : G, ∑ z0 : G,
              4 * idx ^ 2 * ∑ h1 : commutator G, ∑ h2 : commutator G, ∑ h3 : commutator G,
                test3 (h1.1 * x0, h2.1 * y0, h3.1 * z0) := by
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y0 _ => Finset.mul_sum _ _ _
        _ ≤ ∑ _x0 : G, ∑ _y0 : G, ∑ _z0 : G, (idx ^ 2 + idx + 2) * m ^ 3 :=
            Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun y0 _ =>
              Finset.sum_le_sum fun z0 _ => htriple_coset x0 y0 z0
        _ = (idx ^ 2 + idx + 2) * m ^ 3 * n ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, n]; ring
    have hm3_pos : 0 < m ^ 3 := pow_pos hm_pos 3
    have h4idx : 4 * idx ^ 2 * goodG.card ≤ (idx ^ 2 + idx + 2) * n ^ 3 := by
      have h1 : (4 * idx ^ 2 * ∑ t : G × G × G, test3 t) * m ^ 3 ≤
          ((idx ^ 2 + idx + 2) * n ^ 3) * m ^ 3 := by linarith
      have h2 := Nat.le_of_mul_le_mul_right h1 hm3_pos
      exact le_trans (Nat.mul_le_mul_left (4 * idx ^ 2) hgood_le_test3) h2
    have hpoly : 8 * (idx ^ 2 + idx + 2) ≤ 11 * idx ^ 2 := by nlinarith
    have h32good : 32 * goodG.card ≤ 11 * n ^ 3 := by
      have h1 : (32 * goodG.card) * idx ^ 2 ≤ (11 * n ^ 3) * idx ^ 2 := by
        calc (32 * goodG.card) * idx ^ 2 = 8 * (4 * idx ^ 2 * goodG.card) := by ring
          _ ≤ 8 * ((idx ^ 2 + idx + 2) * n ^ 3) := Nat.mul_le_mul_left 8 h4idx
          _ = (8 * (idx ^ 2 + idx + 2)) * n ^ 3 := by ring
          _ ≤ (11 * idx ^ 2) * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hpoly
          _ = (11 * n ^ 3) * idx ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    refine ⟨?_, ?_⟩
    · rw [hprobG, div_le_iff₀ (pow_pos hn_qpos 3)]
      have hcast : (32 : ℚ) * (goodG.card : ℚ) ≤ 11 * (n : ℚ) ^ 3 := by exact_mod_cast h32good
      linarith
    · intro _ heq
      have heq_nat : 32 * goodG.card = 11 * n ^ 3 := by
        rw [hprobG, div_eq_iff (ne_of_gt (pow_pos hn_qpos 3))] at heq
        have hq : (32 : ℚ) * (goodG.card : ℚ) = 11 * (n : ℚ) ^ 3 := by linarith
        exact_mod_cast hq
      have hidx_eq4 : idx = 4 := by
        by_contra hne4
        have hge5 : 5 ≤ idx := by omega
        have hstrict : 8 * (idx ^ 2 + idx + 2) < 11 * idx ^ 2 := by nlinarith
        have hlt : 32 * idx ^ 2 * goodG.card < 11 * idx ^ 2 * n ^ 3 := by
          have : 32 * idx ^ 2 * goodG.card ≤ 8 * (idx ^ 2 + idx + 2) * n ^ 3 := by linarith
          have hn3 : 0 < n ^ 3 := pow_pos hn_pos 3
          nlinarith
        nlinarith
      simp only [Nat.card_eq_fintype_card]
      change 4 * Fintype.card ZJ = Fintype.card QJ
      rw [← hidx_eq, hidx_eq4]
      ring

/-- **Proposition 3 (`prop:affine`)**:
In an affine extension `Q` of a group `G` by `V` with `A ⊈ N(Q)`, `assocProb Q ≤ 43 / 64`. -/
theorem prop_affine [Fintype Q] [Fintype G] [Fintype V]
    (hnotnuc : ¬ ∀ w : V, E.e.symm (1, w) ∈ Nucleus Q) :
    assocProb Q ≤ 43 / 64 := by
  have h1 := (E.assocProb_le_half_add_half_goodProb).1
  have h2 := (E.goodProb_le_eleven_thirtyseconds (E.J_ne_top_of_not_nuclear hnotnuc)).1
  linarith

/-! ### Corollary 6 (`cor:strict`) -/

/-- Helper: an invertible `𝔽_2`-linear map `f : V ≃ₗ[ZMod 2] V` with `|range (f - id)| = 2`
is an involution (`f (f v) = v`). -/
private theorem involution_of_rank_one_F2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] (f : W ≃ₗ[ZMod 2] W)
    (hrank : Fintype.card (LinearMap.range (f.toLinearMap - LinearMap.id)) = 2) :
    ∀ w : W, f (f w) = w := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2w : ∀ x : W, x + x = 0 := fun x => by
    calc x + x = (2 : ZMod 2) • x := (two_smul (ZMod 2) x).symm
      _ = 0 := by rw [h2z, zero_smul]
  set T := f.toLinearMap - LinearMap.id
  have hrank' : Fintype.card (LinearMap.range T) = 2 := hrank
  have hex : ∃ u : W, u ∈ LinearMap.range T ∧ u ≠ 0 := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset (LinearMap.range T)) ⊆ {0} := by
      intro x _; simp only [Finset.mem_singleton]; exact Subtype.ext (h x.1 x.2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_singleton] at hle
    omega
  rcases hex with ⟨u, hu, hu0⟩
  have hrange : ∀ x : W, T x = 0 ∨ T x = u := by
    intro x
    have h0u : (0 : LinearMap.range T) ≠ ⟨u, hu⟩ := fun h => hu0 (congrArg Subtype.val h).symm
    have hpair : ({0, ⟨u, hu⟩} : Finset (LinearMap.range T)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair h0u, hrank']
    have hx : (⟨T x, x, rfl⟩ : LinearMap.range T) ∈ ({0, ⟨u, hu⟩} : Finset (LinearMap.range T)) := by
      rw [hpair]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx
    exact hx
  have hfu : f u = u := by
    rcases hrange u with h0 | h1
    · exact sub_eq_zero.mp h0
    · exfalso
      have hfu0 : f u = 0 := by
        have : f u - u = u := h1
        calc f u = (f u - u) + u := (sub_add_cancel _ _).symm
          _ = u + u := by rw [this]
          _ = 0 := h2w u
      exact hu0 (f.injective (by rw [hfu0, map_zero]))
  intro w
  rcases hrange w with h0 | h1
  · have hfw : f w = w := sub_eq_zero.mp h0
    rw [hfw, hfw]
  · have hfw : f w = w + u := by
      have : f w - w = u := h1
      calc f w = (f w - w) + w := (sub_add_cancel _ _).symm
        _ = u + w := by rw [this]
        _ = w + u := add_comm u w
    rw [hfw, map_add, hfw, hfu, add_assoc, h2w u, add_zero]

/-- Helper: in any finite group `B` where every element satisfies `b ^ 4 = 1`, `|B|` is a power of 2
(every prime dividing `|B|` equals `2`). -/
private theorem card_eq_two_pow_of_exp_four {B : Type*} [Group B] [Fintype B]
    (hexp : ∀ b : B, b ^ 4 = 1) : ∃ k : ℕ, Fintype.card B = 2 ^ k := by
  have hprime : ∀ r : ℕ, r.Prime → r ∣ Fintype.card B → r = 2 := by
    intro r hr hdvd
    haveI : Fact r.Prime := ⟨hr⟩
    rcases exists_prime_orderOf_dvd_card r (by simpa only [Nat.card_eq_fintype_card] using hdvd) with
      ⟨b, hb⟩
    have hd4 : orderOf b ∣ 4 := orderOf_dvd_of_pow_eq_one (hexp b)
    rw [hb] at hd4
    have hle := Nat.le_of_dvd (by norm_num) hd4
    have hge := hr.two_le
    interval_cases r
    · rfl
    · omega
    · exact absurd hr (by decide)
  have hpow : ∀ n : ℕ, 0 < n → (∀ r : ℕ, r.Prime → r ∣ n → r = 2) → ∃ k : ℕ, n = 2 ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_pos hpr
      by_cases hm1 : m = 1
      · exact ⟨0, by rw [hm1, pow_zero]⟩
      · have hmin_p : m.minFac.Prime := Nat.minFac_prime hm1
        have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
        have hmin2 : m.minFac = 2 := hpr m.minFac hmin_p hmin_dvd
        rw [hmin2] at hmin_dvd
        rcases hmin_dvd with ⟨m', hm'⟩
        have hm'_pos : 0 < m' := by omega
        have hm'_lt : m' < m := by omega
        rcases ih m' hm'_lt hm'_pos (fun r hr hdr => hpr r hr (dvd_trans hdr ⟨2, by omega⟩)) with ⟨k, hk⟩
        exact ⟨k + 1, by rw [hm', hk, pow_succ]; ring⟩
  exact hpow (Fintype.card B) (Fintype.card_pos_iff.mpr ⟨1⟩) hprime

/-- Helper: a finite 2-group acting on a finite set of odd cardinality has a fixed point! -/
private theorem exists_fixed_point_of_two_group_odd {B X : Type*} [Group B] [Fintype B] [Fintype X]
    (act : B →* Equiv.Perm X) (h2grp : ∃ k : ℕ, Fintype.card B = 2 ^ k)
    (hodd : Odd (Fintype.card X)) : ∃ x : X, ∀ b : B, act b x = x := by
  rcases h2grp with ⟨k, hk⟩
  have haux : ∀ (S : Finset X), (∀ b : B, ∀ x ∈ S, act b x ∈ S) → Odd S.card →
      ∃ x ∈ S, ∀ b : B, act b x = x := by
    intro S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | ind m ih =>
      intro hinv hm_odd
      have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hm_odd with ⟨t, ht⟩; omega)
      rcases hSne with ⟨x0, hx0⟩
      by_cases hfix : ∀ b : B, act b x0 = x0
      · exact ⟨x0, hx0, hfix⟩
      · let Stab : Subgroup B :=
          { carrier := {b | act b x0 = x0}
            one_mem' := by simp
            mul_mem' := fun {a b} ha hb => by
              show act (a * b) x0 = x0
              rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
            inv_mem' := fun {a} ha => by
              show act a⁻¹ x0 = x0
              rw [map_inv]
              have := congrArg ((act a)⁻¹ ·) ha
              simpa [Equiv.symm_apply_apply] using this.symm }
        set O := Finset.univ.image (fun b : B => act b x0)
        have hOsub : O ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
          exact hinv b x0 hx0
        have hfib : ∀ y ∈ O, (Finset.univ.filter (fun b : B => act b x0 = y)).card =
            Fintype.card Stab := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨b0, _, rfl⟩
          rw [Fintype.card_subtype]
          have hbij : Finset.univ.filter (fun b : B => act b x0 = act b0 x0) =
              (Finset.univ.filter (fun s : B => s ∈ Stab)).image (b0 * ·) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hb
              refine ⟨b0⁻¹ * b, ?_, _root_.mul_inv_cancel_left b0 b⟩
              show act (b0⁻¹ * b) x0 = x0
              rw [map_mul, map_inv, Equiv.Perm.mul_apply, hb]
              exact Equiv.symm_apply_apply (act b0) x0
            · rintro ⟨s, hs, rfl⟩
              rw [map_mul, Equiv.Perm.mul_apply, hs]
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => _root_.mul_left_cancel h)]
        have hOrbitEq : O.card * Fintype.card Stab = 2 ^ k := by
          rw [← hk]
          have h' : ∑ y ∈ O, (Finset.univ.filter (fun b : B => act b x0 = y)).card = Fintype.card B := by
            rw [← Finset.card_biUnion]
            · rw [show O.biUnion (fun y => Finset.univ.filter (fun b : B => act b x0 = y)) = Finset.univ by
                ext b; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact ⟨act b x0, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, rfl⟩]
              exact Finset.card_univ
            · intro y1 _ y2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro b h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.symm.trans h2)
          rw [← h', Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
        have hO_gt1 : 1 < O.card := by
          push Not at hfix
          rcases hfix with ⟨b0, hb0⟩
          have h1 : x0 ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
          have h2 : act b0 x0 ∈ O := Finset.mem_image.mpr ⟨b0, Finset.mem_univ _, rfl⟩
          have hpair : ({x0, act b0 x0} : Finset X) ⊆ O := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hpair
          rw [Finset.card_pair hb0.symm] at hle
          omega
        have hO_even : Even O.card := by
          have hdvd : O.card ∣ 2 ^ k := ⟨Fintype.card Stab, hOrbitEq.symm⟩
          have h2dvd : 2 ∣ O.card := by
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, _, hj⟩
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by rw [h0, pow_zero] at hj; omega
            rw [hj]; exact dvd_pow_self 2 (by omega)
          exact even_iff_two_dvd.mpr h2dvd
        set S' := S \ O
        have hS'_inv : ∀ b : B, ∀ x ∈ S', act b x ∈ S' := by
          intro b x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxO⟩
          refine Finset.mem_sdiff.mpr ⟨hinv b x hxS, fun hbxO => hxO ?_⟩
          rcases Finset.mem_image.mp hbxO with ⟨b1, _, hb1⟩
          refine Finset.mem_image.mpr ⟨b⁻¹ * b1, Finset.mem_univ _, ?_⟩
          rw [map_mul, map_inv, Equiv.Perm.mul_apply, hb1]
          exact Equiv.symm_apply_apply (act b) x
        have hcard_sdiff : S'.card + O.card = m := by
          rw [← hn]; exact Finset.card_sdiff_add_card_eq_card hOsub
        have hS'_odd : Odd S'.card := by
          rcases hm_odd with ⟨t, ht⟩
          rcases hO_even with ⟨r, hr⟩
          exact ⟨t - r, by omega⟩
        rcases ih S'.card (by omega) S' rfl hS'_inv hS'_odd with ⟨x, hxS', hxf⟩
        exact ⟨x, (Finset.mem_sdiff.mp hxS').1, hxf⟩
  rcases haux Finset.univ (fun _ _ _ => Finset.mem_univ _) (by simpa using hodd) with ⟨x, _, hxf⟩
  exact ⟨x, hxf⟩

/-- **Corollary 6 (`cor:strict`)**:
Under the assumptions of Proposition 3, if `Nucleus Q = {1}`, then `assocProb Q < 43 / 64`. -/
theorem cor_strict [Fintype Q] [Fintype G] [Fintype V]
    (hnotnuc : ¬ ∀ w : V, E.e.symm (1, w) ∈ Nucleus Q)
    (hN1 : Nucleus Q = {1}) :
    assocProb Q < 43 / 64 := by
  have hle := E.prop_affine hnotnuc
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hJne : E.J ≠ ⊤ := E.J_ne_top_of_not_nuclear hnotnuc
  have hlift := E.assocProb_le_half_add_half_goodProb
  have hgood := E.goodProb_le_eleven_thirtyseconds hJne
  have heq_lift : assocProb Q = 1 / 2 + 1 / 2 * E.goodProb := by linarith
  have heq_good : E.goodProb = 11 / 32 := by linarith
  -- Step 1: Pick (x0, y0) with Imem x0 y0 ∉ J; then (x0, y0, 1) is NOT good, forcing p = 2!
  have hgood_one_iff : ∀ x y : G, E.IsGood x y 1 ↔ E.Imem x y ∈ E.J := by
    intro x y
    constructor
    · intro hg; exact (E.good_imp_three hg).1
    · intro hJ
      refine LinearMap.ext fun ⟨u, v, w⟩ => ?_
      simp only [assocDefect, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        split_mul_def, E.pL_one_right, mul_one, map_add]
      have hfix := hJ w
      have hsp := (assoc_iff_Fmap_fix (E.ιG x) (E.ιG y) ⟨1, w⟩).mpr hfix
      have hv := congrArg SplitLoop.v hsp
      simp only [split_mul_def, ιG, map_zero, zero_add, E.pL_one_right, mul_one] at hv
      have hsub : E.qL (x * y) 1 w - E.qL x y (E.qL y 1 w) = 0 := sub_eq_zero.mpr hv
      rw [← hsub]; abel
  have hex_notJ : ∃ x0 y0 : G, E.Imem x0 y0 ∉ E.J := by
    by_contra h; push Not at h
    apply hJne; rw [eq_top_iff]; rintro ⟨σ, hσ⟩ _
    refine Subgroup.closure_induction (p := fun σ hσ => (⟨σ, hσ⟩ : E.D0) ∈ E.J) ?_ ?_ ?_ ?_ hσ
    · rintro _ ⟨x, y, rfl⟩; exact h x y
    · exact E.J.one_mem
    · intro σ τ hσ hτ ih1 ih2; exact E.J.mul_mem ih1 ih2
    · intro σ hσ ih; exact E.J.inv_mem ih
  rcases hex_notJ with ⟨x0, y0, hxy0⟩
  have hp2 : p = 2 := (hlift.2 heq_lift x0 y0 1 (fun hg => hxy0 ((hgood_one_iff x0 y0).mp hg))).1
  subst hp2
  -- Step 2: Every generator I(x, y) mod J has order dividing 2!
  set B := E.D0 ⧸ E.J
  let mkJ : E.D0 →* B := QuotientGroup.mk' E.J
  have hgen_sq : ∀ x y : G, mkJ (E.Imem x y) ^ 2 = 1 := by
    intro x y
    by_cases hJ : E.Imem x y ∈ E.J
    · rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hJ, one_pow]
    · have hbad : ¬ E.IsGood x y 1 := fun hg => hJ ((hgood_one_iff x y).mp hg)
      have hrank : Fintype.card (LinearMap.range (E.assocDefect x y 1)) = 2 := by
        simpa only [Nat.card_eq_fintype_card] using (hlift.2 heq_lift x y 1 hbad).2
      set f : V ≃ₗ[ZMod 2] V := E.fiberAct 1 (E.Imem x y)
      have hdef_eq : ∀ u v w : V,
          E.assocDefect x y 1 (u, v, w) = - E.qL (x * y) 1 (f w - w) := by
        intro u v w
        have hf_eq : E.qL (x * y) 1 (f w) = E.qL x y (E.qL y 1 w) := by
          have h1 : (E.ιG (x * y) * (E.I x y ⟨1, w⟩)).v = (E.ιG x * (E.ιG y * ⟨1, w⟩)).v := by
            congr 1
            simp only [I, Fmap, Equiv.Perm.mul_apply, L_apply, L_symm_apply, E.ιG_mul,
              mul_inv_cancel_left]
          have hg1 : (E.I x y ⟨1, w⟩).g = 1 := E.I_preserves_g x y 1 w
          have hIw : E.I x y ⟨1, w⟩ = ⟨1, f w⟩ := SplitLoop.ext hg1 rfl
          rw [hIw] at h1
          simpa [split_mul_def, ιG] using h1
        simp only [assocDefect, LinearMap.coe_mk, AddHom.coe_mk, split_mul_def,
          E.pL_one_right, mul_one, map_add, map_sub, hf_eq]
        abel
      have hrank_f : Fintype.card (LinearMap.range (f.toLinearMap - LinearMap.id)) = 2 := by
        let eqv : LinearMap.range (f.toLinearMap - LinearMap.id) ≃
            LinearMap.range (E.assocDefect x y 1) :=
          { toFun := fun ⟨z, hz⟩ => ⟨-E.qL (x * y) 1 z, by
              rcases hz with ⟨w, hw⟩
              exact ⟨(0, 0, w), by rw [hdef_eq, ← hw]; rfl⟩⟩
            invFun := fun ⟨z, hz⟩ => ⟨-(E.qL (x * y) 1).symm z, by
              rcases hz with ⟨⟨u, v, w⟩, hw⟩
              refine ⟨w, ?_⟩
              rw [hdef_eq] at hw
              have h1 := congrArg (fun a => -(E.qL (x * y) 1).symm a) hw
              simpa using h1⟩
            left_inv := fun ⟨z, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨z, _⟩ => Subtype.ext (by simp) }
        rw [Fintype.card_congr eqv, hrank]
      have hff := involution_of_rank_one_F2 f hrank_f
      rw [sq, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      intro w
      change E.I x y (E.I x y ⟨1, w⟩) = ⟨1, w⟩
      have h1 : E.I x y ⟨1, w⟩ = ⟨1, f w⟩ := SplitLoop.ext (E.I_preserves_g x y 1 w) rfl
      have h2 : E.I x y ⟨1, f w⟩ = ⟨1, f (f w)⟩ := SplitLoop.ext (E.I_preserves_g x y 1 (f w)) rfl
      rw [h1, h2, hff w]
  -- Step 3: Every element of B satisfies b ^ 4 = 1!
  have hB_exp4 : ∀ b : B, b ^ 4 = 1 := by
    have hB_ind : ∀ (P : B → Prop), (∀ x y : G, P (mkJ (E.Imem x y))) →
        P 1 → (∀ a b, P a → P b → P (a * b)) → (∀ a, P a → P a⁻¹) → ∀ b : B, P b := by
      intro P hgen h1 hmul hinv b
      rcases QuotientGroup.mk'_surjective E.J b with ⟨⟨σ, hσ⟩, rfl⟩
      refine Subgroup.closure_induction (p := fun σ hσ => P (mkJ ⟨σ, hσ⟩)) ?_ ?_ ?_ ?_ hσ
      · rintro _ ⟨x, y, rfl⟩; exact hgen x y
      · exact h1
      · intro σ τ hσ hτ ih1 ih2; exact hmul _ _ ih1 ih2
      · intro σ hσ ih; exact hinv _ ih
    by_cases hab : ∀ a b : B, a * b = b * a
    · have hsq : ∀ b : B, b ^ 2 = 1 := by
        refine hB_ind (fun b => b ^ 2 = 1) hgen_sq (by simp) ?_ ?_
        · intro a b ha hb
          calc (a * b) ^ 2 = a * b * (a * b) := sq (a * b)
            _ = (a * a) * (b * b) := by rw [mul_assoc, ← mul_assoc b a b, hab b a]; group
            _ = a ^ 2 * b ^ 2 := by rw [sq, sq]
            _ = 1 := by rw [ha, hb, mul_one]
        · intro a ha; rw [inv_pow, ha, _root_.inv_one]
      intro b; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq b, one_pow]
    · have hidx4 := hgood.2 hab heq_good
      simp only [Nat.card_eq_fintype_card] at hidx4
      change 4 * Fintype.card (Subgroup.center B) = Fintype.card B at hidx4
      have hBdivZ : Fintype.card (B ⧸ Subgroup.center B) = 4 := by
        have h := Subgroup.card_mul_index (Subgroup.center B)
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Nat.card_eq_fintype_card] at h
        have hpos : 0 < Fintype.card (Subgroup.center B) :=
          Fintype.card_pos_iff.mpr ⟨⟨1, (Subgroup.center B).one_mem⟩⟩
        have : Fintype.card (Subgroup.center B) * Fintype.card (B ⧸ Subgroup.center B) =
            Fintype.card (Subgroup.center B) * 4 := by omega
        exact Nat.eq_of_mul_eq_mul_left hpos this
      have hBZ_ab := CheinLoop.abelian_of_card_four hBdivZ
      have hcomm_cent : ∀ a b : B, ⁅a, b⁆ ∈ Subgroup.center B := by
        intro a b
        rw [← QuotientGroup.eq_one_iff]
        let qZ : B →* B ⧸ Subgroup.center B := QuotientGroup.mk' (Subgroup.center B)
        change qZ ⁅a, b⁆ = 1
        simp only [commutatorElement_def, map_mul, map_inv]
        rw [hBZ_ab (qZ a) (qZ b)]; group
      have hcomm_l : ∀ a b c : B, ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
        intro a b c
        have heq1 : a * ⁅b, c⁆ = ⁅b, c⁆ * a := Subgroup.mem_center_iff.mp (hcomm_cent b c) a
        calc ⁅a * b, c⁆ = a * b * c * b⁻¹ * a⁻¹ * c⁻¹ := by simp [commutatorElement_def, mul_assoc]
          _ = a * (b * c * b⁻¹ * c⁻¹) * c * a⁻¹ * c⁻¹ := by group
          _ = (a * ⁅b, c⁆) * (c * a⁻¹ * c⁻¹) := by simp [commutatorElement_def, mul_assoc]
          _ = (⁅b, c⁆ * a) * (c * a⁻¹ * c⁻¹) := by rw [heq1]
          _ = ⁅b, c⁆ * ⁅a, c⁆ := by simp [commutatorElement_def, mul_assoc]
          _ = ⁅a, c⁆ * ⁅b, c⁆ := (Subgroup.mem_center_iff.mp (hcomm_cent b c) ⁅a, c⁆).symm
      have hcomm_sq1 : ∀ a b : B, ⁅a, b⁆ ^ 2 = 1 := by
        have h1 : ∀ a b : B, a ^ 2 = 1 → ⁅a, b⁆ ^ 2 = 1 := by
          intro a b ha2
          rw [sq, ← hcomm_l, ← sq, ha2]; simp [commutatorElement_def]
        intro a b
        refine hB_ind (fun a => ⁅a, b⁆ ^ 2 = 1) (fun x y => h1 _ b (hgen_sq x y))
          (by simp [commutatorElement_def]) ?_ ?_ a
        · intro u v hu hv
          rw [hcomm_l]
          have hcv := Subgroup.mem_center_iff.mp (hcomm_cent v b) ⁅u, b⁆
          calc (⁅u, b⁆ * ⁅v, b⁆) ^ 2 = ⁅u, b⁆ * ⁅v, b⁆ * (⁅u, b⁆ * ⁅v, b⁆) := sq _
            _ = (⁅u, b⁆ * ⁅u, b⁆) * (⁅v, b⁆ * ⁅v, b⁆) := by
                rw [mul_assoc, ← mul_assoc ⁅v, b⁆ ⁅u, b⁆, ← hcv]; group
            _ = ⁅u, b⁆ ^ 2 * ⁅v, b⁆ ^ 2 := by rw [sq, sq]
            _ = 1 := by rw [hu, hv, mul_one]
        · intro u hu
          have hinv : ⁅u⁻¹, b⁆ = ⁅u, b⁆⁻¹ := by
            have h0 := hcomm_l u u⁻¹ b
            rw [mul_inv_cancel] at h0
            have hone : ⁅(1 : B), b⁆ = 1 := by simp [commutatorElement_def]
            rw [hone] at h0
            exact eq_inv_of_mul_eq_one_right h0.symm
          rw [hinv, inv_pow, hu, _root_.inv_one]
      have hder_sq : ∀ c ∈ commutator B, c ∈ Subgroup.center B ∧ c ^ 2 = 1 := by
        intro c hc
        refine Subgroup.closure_induction (p := fun c _ => c ∈ Subgroup.center B ∧ c ^ 2 = 1)
          ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨a, _, b, _, rfl⟩; exact ⟨hcomm_cent a b, hcomm_sq1 a b⟩
        · exact ⟨(Subgroup.center B).one_mem, by simp⟩
        · rintro u v _ _ ⟨huZ, hu2⟩ ⟨hvZ, hv2⟩
          refine ⟨(Subgroup.center B).mul_mem huZ hvZ, ?_⟩
          have hcuv := Subgroup.mem_center_iff.mp hvZ u
          calc (u * v) ^ 2 = u * v * (u * v) := sq _
            _ = (u * u) * (v * v) := by rw [mul_assoc, ← mul_assoc v u, ← hcuv]; group
            _ = u ^ 2 * v ^ 2 := by rw [sq, sq]
            _ = 1 := by rw [hu2, hv2, mul_one]
        · rintro u _ ⟨huZ, hu2⟩
          exact ⟨(Subgroup.center B).inv_mem huZ, by rw [inv_pow, hu2, _root_.inv_one]⟩
      have hsq_der : ∀ b : B, b ^ 2 ∈ commutator B := by
        refine hB_ind (fun b => b ^ 2 ∈ commutator B)
          (fun x y => by rw [hgen_sq]; exact (commutator B).one_mem)
          (by simp [(commutator B).one_mem]) ?_ ?_
        · intro u v hu hv
          rw [← QuotientGroup.eq_one_iff]
          let q : B →* B ⧸ commutator B := QuotientGroup.mk' (commutator B)
          change q ((u * v) ^ 2) = 1
          have hqab : ∀ a b : B, q a * q b = q b * q a := fun a b => by
            have h1 : q ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
            simp only [commutatorElement_def, map_mul, map_inv] at h1
            have := congrArg (· * q b * q a) h1
            simpa [mul_assoc] using this
          have hqu : q (u ^ 2) = 1 := (QuotientGroup.eq_one_iff _).mpr hu
          have hqv : q (v ^ 2) = 1 := (QuotientGroup.eq_one_iff _).mpr hv
          rw [sq, map_mul, map_mul, mul_assoc, ← mul_assoc (q v) (q u), hqab v u]
          calc q u * (q u * q v * q v) = (q u * q u) * (q v * q v) := by group
            _ = q (u ^ 2) * q (v ^ 2) := by rw [sq, sq, map_mul, map_mul]
            _ = 1 := by rw [hqu, hqv, mul_one]
        · intro u hu; rw [inv_pow]; exact (commutator B).inv_mem hu
      intro b
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact (hder_sq (b ^ 2) (hsq_der b)).2
  -- Step 4: B is a 2-group!
  have hB2 : ∃ k : ℕ, Fintype.card B = 2 ^ k := card_eq_two_pow_of_exp_four hB_exp4
  -- Step 5: B acts on V \ {0}, which has ODD cardinality |V| - 1!
  let actD0 : E.D0 →* Equiv.Perm V :=
    { toFun := fun A => (E.fiberAct 1 A).toEquiv
      map_one' := by ext v; rfl
      map_mul' := fun A1 A2 => by
        ext v
        change ((A1.1 * A2.1) ⟨1, v⟩).v = (A1.1 ⟨1, (A2.1 ⟨1, v⟩).v⟩).v
        have h2 : A2.1 ⟨1, v⟩ = ⟨1, (A2.1 ⟨1, v⟩).v⟩ :=
          SplitLoop.ext (E.D0_preserves_g A2 1 v) rfl
        rw [Equiv.Perm.mul_apply, h2] }
  have hJ_le_ker : E.J ≤ actD0.ker := fun A hA => by
    rw [MonoidHom.mem_ker]; ext v; exact congrArg SplitLoop.v (hA v)
  let actB : B →* Equiv.Perm V := QuotientGroup.lift E.J actD0 hJ_le_ker
  let X := {v : V // v ≠ 0}
  let actX : B →* Equiv.Perm X :=
    { toFun := fun b =>
        { toFun := fun ⟨v, hv⟩ => ⟨actB b v, fun h0 => hv (by
            have h0' : actB b 0 = 0 := by
              rcases QuotientGroup.mk'_surjective E.J b with ⟨A, rfl⟩
              exact map_zero (E.fiberAct 1 A)
            exact (actB b).injective (h0.trans h0'.symm))⟩
          invFun := fun ⟨v, hv⟩ => ⟨(actB b)⁻¹ v, fun h0 => hv (by
            have h0' : (actB b)⁻¹ 0 = 0 := by
              rcases QuotientGroup.mk'_surjective E.J b with ⟨A, rfl⟩
              rw [← map_inv]; exact map_zero (E.fiberAct 1 A⁻¹)
            exact (actB b)⁻¹.injective (h0.trans h0'.symm))⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (Equiv.symm_apply_apply (actB b) v)
          right_inv := fun ⟨v, _⟩ => Subtype.ext (Equiv.apply_symm_apply (actB b) v) }
      map_one' := by ext ⟨v, _⟩; simp
      map_mul' := fun b1 b2 => by ext ⟨v, _⟩; simp }
  -- Show |X| = |V| - 1 is ODD (since V is nontrivial finite ZMod 2-vector space, so 2 ∣ |V|)!
  have hV_nontriv : ∃ w0 : V, w0 ≠ 0 := by
    by_contra h; push Not at h
    apply hnotnuc; intro w; rw [h w, E.e_symm_one]; exact nucleus_one_mem
  rcases hV_nontriv with ⟨w0, hw0⟩
  have hV_even : Even (Fintype.card V) := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    have h2w0 : w0 + w0 = 0 := by
      calc w0 + w0 = (2 : ZMod 2) • w0 := (two_smul (ZMod 2) w0).symm
        _ = 0 := by rw [h2z, zero_smul]
    let M0 : Subgroup (Multiplicative V) :=
      { carrier := {Multiplicative.ofAdd 0, Multiplicative.ofAdd w0}
        one_mem' := by simp
        mul_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · left; rw [ha, hb]; exact one_mul _
          · right; rw [ha, hb]; exact one_mul _
          · right; rw [ha, hb]; exact mul_one _
          · left; rw [ha, hb]
            change Multiplicative.ofAdd (w0 + w0) = Multiplicative.ofAdd 0; rw [h2w0]
        inv_mem' := by
          rintro a (ha | ha)
          · left; rw [ha]; exact _root_.inv_one
          · right; rw [ha]
            change Multiplicative.ofAdd (-w0) = Multiplicative.ofAdd w0
            congr 1; exact (eq_neg_of_add_eq_zero_left h2w0).symm }
    have hM0_card : Fintype.card M0 = 2 := by
      rw [Fintype.card_subtype]
      have hf : Finset.univ.filter (fun v : Multiplicative V => v ∈ M0) =
          {Multiplicative.ofAdd 0, Multiplicative.ofAdd w0} := by ext v; simp [M0]
      have hne : Multiplicative.ofAdd (0 : V) ≠ Multiplicative.ofAdd w0 :=
        fun h => hw0 (Multiplicative.ofAdd.injective h).symm
      rw [hf, Finset.card_pair hne]
    have hdvd : Fintype.card M0 ∣ Fintype.card (Multiplicative V) := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M0
    have hcardMV : Fintype.card (Multiplicative V) = Fintype.card V :=
      Fintype.card_congr Multiplicative.toAdd
    rw [hM0_card, hcardMV] at hdvd
    exact even_iff_two_dvd.mpr hdvd
  have hX_odd : Odd (Fintype.card X) := by
    have hXcard : Fintype.card X + 1 = Fintype.card V := by
      rw [Fintype.card_subtype]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v : V => v ≠ 0)
      have h0 : (Finset.univ.filter (fun v : V => ¬ v ≠ 0)).card = 1 := by
        have hf : Finset.univ.filter (fun v : V => ¬ v ≠ 0) = {0} := by ext v; simp
        rw [hf, Finset.card_singleton]
      rw [h0, Finset.card_univ] at hcomp; exact hcomp
    rcases hV_even with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
      omega
    exact ⟨t - 1, by omega⟩
  rcases exists_fixed_point_of_two_group_odd actX hB2 hX_odd with ⟨⟨w, hw0'⟩, hwfix⟩
  have hw_nuc : E.e.symm (1, w) ∈ Nucleus Q := by
    rw [E.mem_nucleus_one_iff]
    intro A
    have hfixA := congrArg Subtype.val (hwfix (mkJ A))
    change (A.1 ⟨1, w⟩).v = w at hfixA
    exact SplitLoop.ext (E.D0_preserves_g A 1 w) hfixA
  rw [hN1] at hw_nuc
  have h1 : E.e (E.e.symm (1, w)) = E.e 1 := congrArg E.e hw_nuc
  rw [E.e.apply_symm_apply, E.e_one] at h1
  exact hw0' (congrArg Prod.snd h1)

end AffineExtension

end MoufangAssoc
