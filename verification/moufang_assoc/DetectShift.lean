import SixTable

/-! # Transporting a discrepancy by two successful translations -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] {x y a b s t z : Q}

/-- Two rows disagree in a column which is indexed by z. -/
def Detect (x y a b z : Q) : Prop := ¬ (Edge (cls x y a) (cls x y z) ↔
  Edge (cls x y b) (cls x y z))

theorem detect_left (hs : Assoc x y s) :
    Detect x y (s*a) (s*b) (s⁻¹*z) ↔ Detect x y a b z := by
  unfold Detect
  rw [← shift_cls hs,← shift_cls hs,← shift_cls (assoc_inv_right hs),edge_shift hs,edge_shift hs]

theorem detect_inv (hz : Assoc x y z) :
    Detect x y a⁻¹ b⁻¹ z ↔ Detect x y a b z := by
  have e (c : Q) : Edge (cls x y c⁻¹) (cls x y z) ↔ Edge (cls x y c) (cls x y z) := by
    rw [edge_cls,edge_cls]
    exact not_congr ⟨fun k => by simpa using inverse_rows (assoc_inv_right hz) k,
      inverse_rows (assoc_inv_right hz)⟩
  unfold Detect; rw [e,e]

theorem base_ok : ¬ Edge (cls x y 1) (cls x y t) ↔ Assoc x y t := by
  rw [edge_swap,edge_cls,inv_one,MoufangLoop.mul_one,not_not]

theorem pair_ok (hs : Assoc x y s) :
    ¬ Edge (cls x y s) (cls x y t) ↔ Assoc x y (s*t) := by
  rw [edge_swap,edge_cls,not_not]
  exact ⟨fun h => by simpa using assoc_inv_right (inverse_rows (assoc_inv_right hs) h),
    fun h => by
      have k := assoc_inv_right h
      rw [mul_inv_rev] at k
      simpa using inverse_rows (assoc_inv_right hs) k⟩

/-- The two starting rows become equal after right multiplication by s. -/
def Changed (x y s z : Q) : Prop :=
  ∃ a b, cls x y (a*s) = cls x y (b*s) ∧ Detect x y a b z

theorem Changed.place (hs : Assoc x y s) (d : Changed x y s z) :
    Edge (cls x y 1) (cls x y z) ∨ Edge (cls x y s) (cls x y z) := by
  obtain ⟨a,b,e,h⟩ := d
  by_contra! n
  have hz := base_ok.mp n.1
  have h' := (detect_left (assoc_inv_right hs)).mpr ((detect_inv hz).mpr h)
  rw [inv_inv,← mul_inv_rev,← mul_inv_rev, detect_inv ((pair_ok hs).mp n.2)] at h'
  exact h' (by rw [e])

theorem Changed.move (hs : Assoc x y s) (d : Changed x y s z)
    (ht : Assoc x y t) (hst : Assoc x y (s*t)) : Changed x y s (t⁻¹*z) := by
  obtain ⟨a,b,e,h⟩ := d
  refine ⟨t*a,t*b,?_,(detect_left ht).mpr h⟩
  have eq := congrArg (shift x y (s*t)) e
  rw [shift_cls hst,shift_cls hst,MoufangLoop.moufang,MoufangLoop.moufang,
      flexible,flexible] at eq
  exact cls_eq.mpr ((row_left hs _ _).mp (cls_eq.mp eq))

theorem detect_changed (hs : Assoc x y s) (e : cls x y a⁻¹ = cls x y b⁻¹)
    (h : Detect x y a b z) (ok : Assoc x y (s⁻¹*z)) : Changed x y s z := by
  have d : Changed x y s (s⁻¹*z) := by
    refine ⟨a⁻¹*s⁻¹,b⁻¹*s⁻¹,by rw [inv_mul_cancel_right,inv_mul_cancel_right,e],?_⟩
    rw [← detect_inv ok,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,inv_inv]
    exact (detect_left hs).mpr h
  simpa using d.move hs (assoc_inv_right hs) (by rw [mul_inv_self]; exact assoc_one_right _ _)

theorem shifted_test (ht : Assoc x y t) :
    Edge (cls x y s) (cls x y (t⁻¹*z)) ↔ Edge (cls x y (t⁻¹*s)) (cls x y z) := by
  have e := edge_shift ht (cls x y (t⁻¹*s)) (cls x y z)
  rwa [shift_cls ht,shift_cls (assoc_inv_right ht),mul_inv_cancel_left] at e

theorem Changed.hit (hs : Assoc x y s) (d : Changed x y s z)
    (ht : Assoc x y t) (hst : Assoc x y (s*t)) :
    Edge (cls x y t⁻¹) (cls x y z) ∨ Edge (cls x y (t⁻¹*s)) (cls x y z) := by
  have e := (d.move hs ht hst).place hs
  rwa [shifted_test ht,shifted_test ht,MoufangLoop.mul_one] at e

end MoufangAssoc.Research
