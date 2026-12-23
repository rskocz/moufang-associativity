import OverlapSum

/-! # A subloop containing every square is normal

Use preservation by every sandwich, followed by the two-sandwich identity
to express the kernel relation by equality of translates.
-/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q]

theorem normal_of_squares (K : Set Q) (one : (1 : Q) ∈ K)
    (inv : ∀ {x : Q}, x ∈ K → x⁻¹ ∈ K)
    (mul : ∀ {x y : Q}, x ∈ K → y ∈ K → x*y ∈ K)
    (sq : ∀ a : Q, a*a ∈ K) : ∃ N : NormalSubloop Q, N.carrier = K := by
  have sand (a : Q) {k : Q} (hk : k ∈ K) : a*k*a ∈ K := by
    have e : a*k*a*k = (a*k)*(a*k) :=
      assoc_swap13 ((assoc_mul_self_iff k a k).mpr (assoc_self_outer k a))
    have h := mul (sq (a*k)) (inv hk)
    rwa [← e, MoufangLoop.mul_inv_cancel_right] at h
  have ss (a b : Q) : a*b*a ∈ K ↔ b ∈ K := by
    refine ⟨fun h => ?_,sand a⟩
    have := sand a⁻¹ h
    rwa [flexible a⁻¹, MoufangLoop.mul_inv_cancel_right, MoufangLoop.inv_mul_cancel_left] at this
  have turn (a b : Q) : a⁻¹*b ∈ K ↔ b*a ∈ K := by
    simpa using (ss a (a⁻¹*b)).symm
  have two (w a b : Q) : w*(a*b) ∈ K ↔ a⁻¹*(b⁻¹*w) ∈ K := by
    have e : w * (a * b) = b * (a * (a⁻¹ * (b⁻¹ * w)) * a) * b := by
      rw [mul_inv_cancel_left, ← MoufangLoop.moufang, mul_inv_cancel_left]
    rw [e,ss,ss]
  have test (a b : Q) : a*b⁻¹ ∈ K ↔ ∀ w, w*a ∈ K ↔ w*b ∈ K := by
    constructor
    · intro hab w
      have h : a = (a*b⁻¹)*b := (inv_mul_cancel_right a b).symm
      conv_lhs => rw [h,two]
      rw [← turn b w]
      exact ⟨fun h => by simpa only [mul_inv_cancel_left] using mul hab h,fun h => mul (inv hab) h⟩
    · intro eq
      have h' : b*a ∈ K := (eq b).mpr (sq b)
      exact (turn (b⁻¹) a).mp (by simpa using h')
  have trans {a b c : Q} (hab : a*b⁻¹ ∈ K) (hbc : b*c⁻¹ ∈ K) : a*c⁻¹ ∈ K :=
    (test a c).mpr fun w => ((test a b).mp hab w).trans ((test b c).mp hbc w)
  have rev {a b : Q} (hab : a*b⁻¹ ∈ K) : a⁻¹*b⁻¹⁻¹ ∈ K :=
    trans (sq a⁻¹) (trans hab (by simpa using sq b : b*b⁻¹⁻¹ ∈ K))
  have right {a b : Q} (hab : a*b⁻¹ ∈ K) (c : Q) : (a*c)*(b*c)⁻¹ ∈ K := by
    refine (test _ _).mpr (fun w => ?_)
    rw [two w a c,two w b c,turn a,turn b]
    exact (test a b).mp hab _
  refine ⟨⟨K, one, inv, @trans, ?_⟩,rfl⟩
  intro a b c d hab hcd
  apply trans (right hab c)
  simpa using rev (right (rev hcd) b⁻¹)

end MoufangAssoc.Research
