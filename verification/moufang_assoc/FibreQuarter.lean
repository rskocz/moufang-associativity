import FibreDistance

/-! # Four tests on a common fibre force associativity -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) {c d : LoopQuotient B.N}

variable {v : Q}

/-- The set excluded by this test injects into the reflection disagreement set. -/
theorem test_cost (v : Q) (f : Perm Q) (stay : ∀ z ∈ B.cell d, f z ∈ B.cell d) :
    ((B.cell d).filter fun z => (L v * R v) (f z) ≠ f z).card ≤
      (B.discord d 1 v).card := by
  apply Finset.card_le_card_of_injOn (fun z => (f z)⁻¹) _
    (show Function.Injective (fun z => (f z)⁻¹) from
      (inversionPerm Q).injective.comp f.injective).injOn
  intro z hz
  obtain ⟨l,k⟩ := Finset.mem_filter.mp hz
  apply (B.mem_discord).mpr
  constructor
  · rw [LoopQuotient.mk_inv,B.self]
    exact B.mem_cell.mp (stay z l)
  · simpa only [reflAt,inv_inv,MoufangLoop.one_mul,MoufangLoop.mul_one,
      flexible,Equiv.Perm.mul_apply,L_apply,R_apply,ne_comm] using k

/-- At the two endpoints there are two tests each. Fewer than a quarter
of the points fail any one test, leaving a point on which all four pass. -/
theorem close_adjoint (p : B.CloseOn d 1 a) (q : B.CloseOn d 1 v) (hb : b ∈ B.N) :
    Assoc a b v := by
  obtain ⟨ha,ap⟩ := B.close_origin p
  obtain ⟨hv,vp⟩ := B.close_origin q
  let f : Perm Q := (R a)⁻¹
  let g : Perm Q := L b * f
  let h : Perm Q := (R v)⁻¹ * g
  have right {u z : Q} (hu : u ∈ B.N) (hz : z ∈ B.cell d) : (R u)⁻¹ z ∈ B.cell d := by
    rw [mem_cell,R_symm_apply,LoopQuotient.mk_mul,LoopQuotient.mk_inv,
      (LoopQuotient.mk_eq_one_iff _).mpr hu,inv_one,MoufangLoop.mul_one]
    exact hz |> B.mem_cell.mp
  have sf (z) (hz : z ∈ B.cell d) : f z ∈ B.cell d := right ha hz
  have sg (z) (hz : z ∈ B.cell d) : g z ∈ B.cell d := by
    change b * f z ∈ B.cell d
    rw [mem_cell,LoopQuotient.mk_mul,(LoopQuotient.mk_eq_one_iff _).mpr hb,
      MoufangLoop.one_mul]
    exact B.mem_cell.mp (sf z hz)
  have sh (z) (hz : z ∈ B.cell d) : h z ∈ B.cell d := right hv (sg z hz)
  let bad := fun (w : Q) (k : Perm Q) =>
    (B.cell d).filter fun z => (L w * R w) (k z) ≠ k z
  have e1 : (bad v 1).card ≤ (B.discord d 1 v).card := B.test_cost v 1 (fun _ e => e)
  have e2 : (bad v f).card ≤ (B.discord d 1 v).card := B.test_cost v f sf
  have e3 : (bad a g).card ≤ (B.discord d 1 a).card := B.test_cost a g sg
  have e4 : (bad a h).card ≤ (B.discord d 1 a).card := B.test_cost a h sh
  have pick : ∃ z ∈ B.cell d, z ∉ (bad v 1 ∪ bad v f) ∪ (bad a g ∪ bad a h) := by
    by_contra! cover
    have le := Finset.card_le_card (show B.cell d ⊆ _ from fun z => cover z)
    have s1 := Finset.card_union_le (bad v 1) (bad v f)
    have s2 := Finset.card_union_le (bad a g) (bad a h)
    have s3 := Finset.card_union_le (bad v 1 ∪ bad v f) (bad a g ∪ bad a h)
    omega
  obtain ⟨u,hu,ok⟩ := pick
  simp only [bad,Finset.mem_union,Finset.mem_filter,hu,true_and,not_or,not_ne_iff] at ok
  obtain ⟨⟨k1,k2⟩,k3,k4⟩ := ok
  have eq : L (a*b*v) u = L (a*(b*v)) u := by
    rw [L_mul_eq_Rinv_L_P (a*b) v,L_mul_eq_P_L_Rinv a b,
      L_mul_eq_P_L_Rinv a (b*v),L_mul_eq_Rinv_L_P b v,
      mul_assoc _ (L v) (R v),mul_assoc _ (L v) (R v)]
    simp only [h,g,f,Equiv.Perm.mul_apply,Perm.one_apply] at k1 k2 k3 k4 ⊢
    rw [k1,k2,k3,k4]
  exact mul_right_cancel eq

end BinaryBlocks
end MoufangAssoc.Research
