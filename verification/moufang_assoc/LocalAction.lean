import NoCore

/-! # Right multiplication by stabilizer elements

It fixes every successful row, and on columns the accompanying
permutation is a sandwich. At least one right multiplier acts nontrivially.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] {x y k : Q}

noncomputable def roll (x y k : Q) (i : Vertex x y) := cls x y (rep i * k)

theorem right_pattern (hk : k ∈ fixedSetStabilizer x y) (a z : Q) :
    Assoc x y (a*k*z) ↔ Assoc x y (a*(k*(z*k))) := by
  rw [← moufang_right]
  exact (hk _).symm

theorem roll_cls (hk : k ∈ fixedSetStabilizer x y) (a : Q) :
    roll x y k (cls x y a) = cls x y (a*k) := by
  apply cls_eq.mpr
  ext z
  change Assoc x y (rep (cls x y a)*k*z) ↔ Assoc x y (a*k*z)
  rw [right_pattern hk,right_pattern hk]
  exact Set.ext_iff.mp (cls_eq.mp (cls_rep _)) _

theorem roll_undo (hk : k ∈ fixedSetStabilizer x y) (i : Vertex x y) :
    roll x y k⁻¹ (roll x y k i) = i := by
  unfold roll at *
  change roll x y k⁻¹ (cls x y (rep i * k)) = i
  rw [roll_cls (stabilizer_inv hk),MoufangLoop.mul_inv_cancel_right,cls_rep]

theorem roll_fix (hk : k ∈ fixedSetStabilizer x y) (i : Vertex x y)
    (hi : ¬ Edge (cls x y 1) i) : roll x y k i = i := by
  obtain ⟨a,rfl⟩ := cls_onto _ _ i
  rw [edge_swap,edge_cls,inv_one,MoufangLoop.mul_one,not_not] at hi
  rw [roll_cls hk,← shift_cls hi,cls_eq.mpr ((row_unit x y k).mpr hk),
    shift_cls hi,MoufangLoop.mul_one]

theorem roll_edge (hk : k ∈ fixedSetStabilizer x y) (i j : Vertex x y) :
    Edge (roll x y k i) (shift x y k (roll x y k j)) ↔ Edge i j := by
  obtain ⟨a,rfl⟩ := cls_onto _ _ i
  obtain ⟨b,rfl⟩ := cls_onto _ _ j
  rw [roll_cls hk,roll_cls hk,shift_cls (stabilizer_subset_fixed hk),edge_cls,edge_cls,
    mul_inv_rev,mul_inv_rev]
  rw [right_pattern hk]
  simp only [inv_mul_cancel_right,mul_inv_cancel_left]

theorem edge_pattern_eq {i j : Vertex x y} (h : ∀ z, Edge z i ↔ Edge z j) : i = j := by
  rw [← cls_rep i,← cls_rep j]
  apply cls_eq.mpr
  ext t
  have e := h (cls x y t⁻¹)
  conv_lhs at e => rw [edge_swap,← cls_rep i,edge_cls,inv_inv]
  conv_rhs at e => rw [edge_swap,← cls_rep j,edge_cls,inv_inv]
  exact not_iff_not.mp e

variable [Fintype Q]

theorem Obstruction.roll_moves (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2*cardSet (S_xy x y)) :
    ∃ k ∈ fixedSetStabilizer x y, ∃ i, roll x y k i ≠ i := by
  by_contra! all
  have left (u : Q) (hu : u ∈ fixedSetStabilizer x y) (a : Q) :
      cls x y (u*a) = cls x y a := by
    rw [← shift_cls (stabilizer_subset_fixed hu)]
    apply edge_pattern_eq
    intro z
    simpa only [all u hu] using roll_edge hu z (cls x y a)
  have same (a b : Q) (e : cls x y a = cls x y b) :
      cls x y a⁻¹ = cls x y b⁻¹ := by
    let K := Finset.univ.filter (· ∈ fixedSetStabilizer x y)
    let D := Finset.univ.filter (fun t => row x y t = row x y b)
    have sub : K.image (b * ·) ⊆ D := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      have h : t ∈ fixedSetStabilizer x y := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cls_eq.mp (by rw [← roll_cls h,all t h])⟩
    have sz : D.card = K.card := by
      simpa only [D,K,cardSet_eq_card_filter,Set.mem_ofPred_eq] using row_card hm b
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h),sz])
    have ha : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cls_eq.mp e⟩
    rw [← eq] at ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    rw [mul_inv_rev,left _ (stabilizer_inv (Finset.mem_filter.mp ht).2)]
  obtain ⟨N,hN⟩ := normal_of_inverse_classes hm same
  exact obs.not_normal hp hm N hN

/-- A nonidentity permutation of the rows supported within one
neighbourhood. Its partner on columns preserves incidence. -/
theorem Obstruction.local_action (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2*cardSet (S_xy x y)) :
    ∃ f g : Equiv.Perm (Vertex x y), (∃ i, f i ≠ i) ∧
      (∀ i, ¬ Edge (cls x y 1) i → f i = i) ∧
      ∀ i j, Edge (f i) (g j) ↔ Edge i j := by
  obtain ⟨t,ht,i,hi⟩ := obs.roll_moves hp hm
  have inj : Function.Injective (roll x y t) := Function.LeftInverse.injective (roll_undo ht)
  let f := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  let g := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    ((shift_inj (stabilizer_subset_fixed ht)).comp inj))
  exact ⟨f,g,⟨i,hi⟩,roll_fix ht,roll_edge ht⟩

end MoufangAssoc.Research
