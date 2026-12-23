import FourClasses

/-! # Averaging on a prime cycle

A permutation of a prime cycle preserving a nonempty symmetric set of
differences of size below half the order is affine. We prove the polynomial
part by taking finite differences of functions satisfying the averaging law.
-/
namespace MoufangAssoc.Research.PrimeGraph
open Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def Harm (D : Finset (ZMod p)) (f : (ZMod p)[X]) : Prop :=
  ∀ z, ∑ t ∈ D, f.eval (z+t) = (D.card : ZMod p) * f.eval z

theorem interpolate (f : ZMod p → ZMod p) :
    ∃ P : (ZMod p)[X], P.natDegree < p ∧ ∀ i, P.eval i = f i := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  let g (i : ZMod p) := C (f i) * (1 - (X-C i)^(p-1))
  refine ⟨∑ i, g i,?_,?_⟩
  · suffices (∑ i, g i).natDegree ≤ p-1 by omega
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le _ _).trans
    simp
  · intro i
    rw [eval_finsetSum,Finset.sum_eq_single i]
    · simp [g,zero_pow (show p-1 ≠ 0 by omega)]
    · intro j _ ne
      simp [g,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr ne.symm)]
    · simp

theorem sub_drop {f g : (ZMod p)[X]} {n : ℕ} (hf : f.natDegree = n+1)
    (hg : g.natDegree = n+1) (eq : f.leadingCoeff = g.leadingCoeff) :
    (f-g).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  by_cases he : i = n+1
  · rw [he,← hf,coeff_natDegree,hf,← hg,coeff_natDegree,eq,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show g.natDegree < i by omega),sub_zero]

theorem diff_deg {f : (ZMod p)[X]} {n : ℕ}
    (hf : f.natDegree = n+1) (hp : n+1 < p) :
    (taylor 1 f - f).natDegree = n := by
  have h := natDegree_hasseDeriv_le f n
  have lin := eq_X_add_C_of_natDegree_le_one (show (hasseDeriv n f).natDegree ≤ 1 by omega)
  refine (sub_drop (by rw [natDegree_taylor,hf]) hf (leadingCoeff_taylor _ _)).antisymm ?_
  apply le_natDegree_of_ne_zero
  have hc : ((n+1 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) hp)
  have hn : f ≠ 0 := by intro e; simp [e] at hf
  rw [coeff_sub,taylor_coeff,lin,eval_add,eval_mul,eval_X,eval_C,eval_C,mul_one,
      hasseDeriv_coeff,hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,
      add_sub_cancel_right,Nat.add_comm 1,Nat.choose_succ_self_right,← hf,coeff_natDegree]
  exact mul_ne_zero (hf.symm ▸ hc) (leadingCoeff_ne_zero.mpr hn)

variable {D : Finset (ZMod p)} {f g : (ZMod p)[X]}

theorem Harm.lower (h : Harm D f) : Harm D (taylor 1 f - f) := by
  intro z
  have changeArg (t : ZMod p) : (taylor 1 f).eval t = f.eval (t+1) := by
    rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C]
  simp only [eval_sub,changeArg,Finset.sum_sub_distrib,h z,mul_sub]
  simp_rw [add_right_comm z _ (1 : ZMod p),h (z+1)]

theorem Harm.combine (h : Harm D f) (k : Harm D (g-C g.leadingCoeff * C f.leadingCoeff⁻¹ * f)) :
    Harm D g := by
  intro z
  have e := k z
  simp only [eval_sub,eval_mul,eval_C,Finset.sum_sub_distrib,← Finset.mul_sum,h z] at e
  linear_combination e

theorem Harm.down (h : Harm D f) (hp : f.natDegree < p) (le : g.natDegree ≤ f.natDegree) :
    Harm D g := by
  generalize he : f.natDegree = n at *
  induction n generalizing f g with
  | zero =>
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    intro x
    simp
  | succ n ih =>
    have dn := diff_deg he hp
    have low {b : (ZMod p)[X]} (hb : b.natDegree ≤ n) : Harm D b :=
      by
        apply ih h.lower <;> first | exact dn | omega
    by_cases hg : g.natDegree ≤ n
    · exact low hg
    have eg : g.natDegree = n+1 := by omega
    have hfl := leadingCoeff_ne_zero.mpr (show f ≠ 0 by intro e; simp [e] at he)
    have hgl := leadingCoeff_ne_zero.mpr (show g ≠ 0 by intro e; simp [e] at eg)
    apply h.combine
    apply low
    apply sub_drop eg
    · rw [← C_mul,natDegree_C_mul (mul_ne_zero hgl (inv_ne_zero hfl)),he]
    · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
        mul_assoc,inv_mul_cancel₀ hfl,mul_one]

end MoufangAssoc.Research.PrimeGraph
