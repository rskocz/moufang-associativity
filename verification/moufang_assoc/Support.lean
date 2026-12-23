import SmallNormal

/-! # The common part of the support and its inverse -/
namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

theorem swing_le_move_on {g : Equiv.Perm Q} (hg : Symmetry g)
    (K : Set Q) (inv : ∀ {k : Q}, k ∈ K → k⁻¹ ∈ K) (moves : ∀ k ∈ K, g k ≠ k) :
    swing (g 1) + cardSet K ≤ 2 * moveDist g 1 := by
  classical
  have e : (∑ t : Q, if g t⁻¹ = t⁻¹ then 0 else 1) = moveDist g 1 :=
    Fintype.sum_equiv (inversionPerm Q) _ _ (fun _ => rfl)
  have f : cardSet K = ∑ t : Q, if t ∈ K then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,cardSet_eq_card_filter]
  rw [two_mul,← e,f]
  conv_rhs => lhs; rw [e]
  unfold swing moveDist
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [Equiv.Perm.one_apply,Equiv.Perm.mul_apply,L_apply,R_apply,← flexible]
  by_cases hk : t ∈ K
  · have hm := moves t hk
    have hi := moves _ (inv hk)
    split_ifs <;> first | omega | grind
  rw [ite_eq_right hk,add_zero]
  by_cases h : g t = t
  · by_cases hi : g t⁻¹ = t⁻¹
    · simp [reflect_move hg h hi]
    · simp [hi]; split <;> omega
  · simp [h]; split_ifs <;> omega

theorem Obstruction.support (obs : Obstruction Q) {x y : Q} (hp : S_xy x y ≠ Set.univ) :
    Fintype.card Q + 4*cardSet (fixedSetStabilizer x y) ≤ 8*cardSet (S_xy x y)ᶜ := by
  obtain ⟨u,hu⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  let p := (L u)⁻¹
  let g := p * Fmap x y * p⁻¹
  have hp' : Symmetry p := (left_symmetry u).inv
  have hg : Symmetry g := (hp'.mul (inner_symmetry x y)).mul hp'.inv
  have moves (k : Q) (hk : k ∈ fixedSetStabilizer x y) : g k ≠ k := by
    intro e
    have f : Fmap x y (u*k) = u*k := by
      have q := congrArg (fun t => u*t) e
      simp only [g,p,Equiv.Perm.mul_apply,L_symm_apply,mul_inv_cancel_left] at q
      exact q
    exact hu ((hk u).mp ((assoc_iff_Fmap_fix _ _ _).mpr f))
  have bound := swing_le_move_on hg _ (fun h => stabilizer_inv h) moves
  have low := obs.min_swing (moves 1 stabilizer_one)
  have he : moveDist g 1 = cardSet (S_xy x y)ᶜ :=
    (dist_conj p _).trans (dist_inner x y)
  omega

theorem Obstruction.two_cosets (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ) (N : NormalSubloop Q) (t : Q) (ht : t ∉ N)
    (sub : fixedSetStabilizer x y ⊆ N.carrier) :
    2*cardSet (fixedSetStabilizer x y) ≤ cardSet (S_xy x y)ᶜ := by
  classical
  obtain ⟨z,hz⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  obtain ⟨w,hw,hne⟩ := obs.spread hp N t ht z
  let K := Finset.univ.filter (· ∈ fixedSetStabilizer x y)
  let T := Finset.univ.filter (· ∈ (S_xy x y)ᶜ)
  have cov (a : Q) (ha : ¬ Assoc x y a) : K.image (a * ·) ⊆ T := by
    intro b hb
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    have h : s ∈ fixedSetStabilizer x y := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt (h a).mp ha⟩
  have proj (a : Q) (u : Q) (hu : u ∈ K.image (a * ·)) :
      LoopQuotient.mk N u = LoopQuotient.mk N a := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    rw [LoopQuotient.mk_mul,(LoopQuotient.mk_eq_one_iff N).mpr (sub (Finset.mem_filter.mp hs).2),
      MoufangLoop.mul_one]
  have dis : Disjoint (K.image (z * ·)) (K.image (w * ·)) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    exact hne ((proj w u hv).symm.trans (proj z u hu))
  have e := Finset.card_le_card (Finset.union_subset (cov z hz) (cov w hw))
  rw [Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h),
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h),← two_mul] at e
  rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
  exact e

theorem Obstruction.strict_stabilizer (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ) :
    cardSet (fixedSetStabilizer x y) < cardSet (S_xy x y)ᶜ := by
  have le := cardSet_fixedSetStabilizer_le_compl hp
  by_contra! h
  obtain ⟨N,hN⟩ := single_coset_normal (le.antisymm h)
  obtain ⟨z,hz⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  have hn : z ∉ N := fun he => hz (stabilizer_subset_fixed (hN ▸ (show z ∈ N.carrier from he)))
  have e := obs.two_cosets hp N z hn (by rw [hN])
  have pos : 0 < cardSet (fixedSetStabilizer x y) := by
    classical
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  omega

end MoufangAssoc.Research
