import OneFibre

/-! # A large proper fixed set cannot be saturated by a nontrivial normal subloop -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem reflection_pair (hm : Fintype.card Q < 2*cardSet (S_xy x y)) (a : Q) :
    ∃ t, Assoc x y t ∧ Assoc x y (reflAt a t) := by
  let p := R a * L a * inversionPerm Q
  let D := Finset.univ.filter (· ∈ S_xy x y)
  have nd : ¬ Disjoint D (D.image p) := by
    intro dis
    have le := Finset.card_le_univ (D ∪ D.image p)
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ p.injective] at le
    rw [cardSet_eq_card_filter] at hm
    unfold D at le
    omega
  obtain ⟨z,hz,ht⟩ := Finset.not_disjoint_iff.mp nd
  obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨t,(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp hz).2⟩

theorem Obstruction.unsaturated (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (N : NormalSubloop Q) (sat : Saturated N (S_xy x y)) : N = ⊥ := by
  by_contra ne
  have group := obs.minimal.2 N ne
  let π := LoopQuotient.mk N
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro a
  apply (assoc_iff_Fmap_fix x y a).mpr
  symm
  obtain ⟨t,ht,hs⟩ := reflection_pair hm a
  refine obs.one_fibre N (d := π t) ?_ ?_
  · change π a = (π x * π y)⁻¹ * (π x * (π y * π a))
    rw [← group (π x) (π y) (π a),MoufangLoop.inv_mul_cancel_left]
  · intro z hz
    have one : Assoc x y z := sat _ ht _ hz
    have two : Assoc x y (reflAt a z) := sat _ hs _ (by
      simp only [reflAt,LoopQuotient.mk_mul,LoopQuotient.mk_inv,hz]; rfl)
    have e := inner_symmetry x y a z
    rw [(assoc_iff_Fmap_fix _ _ _).mp one,(assoc_iff_Fmap_fix _ _ _).mp two] at e
    exact e

theorem Obstruction.no_core (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (N : NormalSubloop Q) (sub : N.carrier ⊆ fixedSetStabilizer x y) : N = ⊥ := by
  apply obs.unsaturated hp hm N
  intro u hu v e
  have h := sub ((LoopQuotient.mk_eq_iff N).mp e)
  have he := (stabilizer_inv_mul_iff (stabilizer_inv h) u).mpr hu
  simpa [S_xy] using he

theorem Obstruction.not_normal (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (N : NormalSubloop Q) (e : N.carrier = fixedSetStabilizer x y) : False := by
  have bot := obs.no_core hp hm N e.subset
  have hx : x ∈ N := show x ∈ N.carrier from e.symm ▸
    (show x ∈ fixedSetStabilizer x y from fun w => mem_S_xy_mul_H_x_iff y w (H_x_self_mem x))
  rw [bot,NormalSubloop.mem_bot] at hx
  exact proper_majority_noncommuting hm hp (by rw [hx,MoufangLoop.one_mul,MoufangLoop.mul_one])

/-- Invariance of row equivalence under inversion would make the
stabilizer normal. -/
theorem normal_of_inverse_classes (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (rev : ∀ i j : Q, cls x y i = cls x y j → cls x y i⁻¹ = cls x y j⁻¹) :
    ∃ N : NormalSubloop Q, N.carrier = fixedSetStabilizer x y := by
  let D := fun a b => cls x y a = cls x y b
  have left {s : Q} (hs : Assoc x y s) {a b : Q} (h : D a b) : D (s*a) (s*b) :=
    cls_eq.mpr ((row_left hs a b).mpr (cls_eq.mp h))
  have right {s : Q} (hs : Assoc x y s) {a b : Q} (h : D a b) : D (a*s) (b*s) := by
    simpa only [D,mul_inv_rev,inv_inv] using rev _ _ (left (assoc_inv_right hs) (rev _ _ h))
  have ll (u : Q) {a b : Q} (h : D a b) : D (u*a) (u*b) := by
    obtain ⟨s,t,hs,ht,rfl⟩ := exists_mul_associating hm u
    change D (L (s*t) a) (L (s*t) b)
    rw [L_mul_eq_P_L_Rinv]
    exact left hs (right hs (left ht (right (assoc_inv_right hs) h)))
  have rr (u : Q) {a b : Q} (h : D a b) : D (a*u) (b*u) := by
    simpa only [D,mul_inv_rev,inv_inv] using rev _ _ (ll u⁻¹ (rev _ _ h))
  obtain ⟨N,hN⟩ := normal_of_relation D (fun _ => rfl) (fun h => Eq.symm h)
    (fun h k => Eq.trans h k) ll rr
  refine ⟨N,Set.ext fun t => ?_⟩
  change t ∈ N ↔ _
  rw [hN,← row_unit,← cls_eq]
  exact eq_comm

end MoufangAssoc.Research
