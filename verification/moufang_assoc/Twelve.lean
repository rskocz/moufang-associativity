import SingleCoset
import Index

/-! # A minimum of twelve failures in the remaining case -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

private theorem even_of_fixed_free {X : Type*} [Fintype X]
    (p : Equiv.Perm X) (h : ∀ a, p (p a) = a) (free : ∀ a, p a ≠ a) :
    Even (Fintype.card X) := by
  by_contra hn
  have hd : ¬ 2 ∣ Fintype.card X := fun e => hn (even_iff_two_dvd.mpr e)
  have hp : p ^ 2 ^ 1 = 1 := by
    rw [pow_one,pow_two]
    ext t
    exact h t
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hd hp
  exact free a ha

theorem even_complement (h : Even (cardSet (fixedSetStabilizer x y))) :
    Even (cardSet (S_xy x y)ᶜ) := by
  classical
  let U := {a : Q | a ∈ fixedSetStabilizer x y ∧ a ≠ 1}
  have ho : ¬ Even (Fintype.card U) := by
    have eq : Fintype.card U + 1 = cardSet (fixedSetStabilizer x y) := by
      rw [cardSet_eq_card_filter]
      let A := Finset.univ.filter (· ∈ fixedSetStabilizer x y)
      have h1 : (1 : Q) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩
      have hA : Finset.univ.filter (· ∈ U) = A.erase 1 := by
        ext a
        simp [A,U,and_comm]
      rw [Fintype.card_subtype (· ∈ U),hA]
      exact Finset.card_erase_add_one h1
    obtain ⟨k,hk⟩ := h
    rintro ⟨j,hj⟩
    omega
  let p : U → U := fun t => ⟨t.val⁻¹, stabilizer_inv t.property.1, fun e =>
    t.property.2 (by simpa using congrArg Inv.inv e)⟩
  have pi : Function.Involutive p := fun t => Subtype.ext (inv_inv _)
  have ex : ∃ a : U, p a = a := by
    by_contra! hf
    exact ho (even_of_fixed_free (Function.Involutive.toPerm p pi) pi hf)
  obtain ⟨a,ha⟩ := ex
  have hai : a.val⁻¹ = a.val := congrArg Subtype.val ha
  let T := (S_xy x y)ᶜ
  let q : T → T := fun t => ⟨t.val * a.val, mt (a.property.1 t.val).mp t.property⟩
  have qi : Function.Involutive q := fun t => Subtype.ext (show t.val*a.val*a.val = t.val by
    simpa only [hai] using MoufangLoop.mul_inv_cancel_right t.val a.val)
  have free (t : T) : q t ≠ t := by
    intro e
    have he : t.val * a.val = t.val := congrArg Subtype.val e
    exact a.property.2 (mul_left_cancel (he.trans (MoufangLoop.mul_one t.val).symm))
  have ev := even_of_fixed_free (Function.Involutive.toPerm q qi) qi free
  change Even (cardSet T)
  rwa [cardSet_eq_card_filter,← Fintype.card_subtype]

theorem stabilizer_twice (hp : S_xy x y ≠ Set.univ) :
    2 * cardSet (H_x x) ≤ cardSet (fixedSetStabilizer x y) := by
  classical
  let K := fixedSetStabilizer x y
  have hsub (u : Q) (hu : u ∈ H_x x) : u ∈ K := fun w => mem_S_xy_mul_H_x_iff y w hu
  have hy : y ∈ K := fun w => assoc_mul_right_self_iff x y w
  have hout : y ∉ H_x x := fun e => hp (Set.eq_univ_iff_forall.mpr e)
  let A := Finset.univ.filter (· ∈ H_x x)
  let B := Finset.univ.filter (· ∈ K)
  have sub : A ∪ A.image (y * ·) ⊆ B := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp ha with h | h
    · exact hsub _ (Finset.mem_filter.mp h).2
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact stabilizer_mul hy (hsub _ (Finset.mem_filter.mp hu).2)
  have dis : Disjoint A (A.image (y * ·)) := by
    rw [Finset.disjoint_left]
    intro a ha he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    apply hout
    simpa using H_x_mul_mem (Finset.mem_filter.mp ha).2
      (H_x_inv_mem (Finset.mem_filter.mp hu).2)
  have hh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h),← two_mul] at hh
  rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
  exact hh

private theorem factor_aux {x y : Q} (hp : S_xy x y ≠ Set.univ)
    (hi : x⁻¹ ≠ x) :
    ∃ h : ℕ, 3 ≤ h ∧ 2*h ≤ cardSet (fixedSetStabilizer x y) ∧
      h ∣ cardSet (fixedSetStabilizer x y) ∧ h ∣ cardSet (S_xy x y)ᶜ ∧ h ∣ Fintype.card Q := by
  classical
  let h := cardSet (H_x x)
  have h3 : 3 ≤ h := by
    have hx : x ≠ 1 := by intro e; exact hi (by simp [e])
    have hxi : x⁻¹ ≠ 1 := by intro e; exact hx (by simpa using congrArg Inv.inv e)
    let U : Finset Q := {x⁻¹, x, 1}
    have hU : U.card = 3 := by simp [U, hi, hx, hxi]
    unfold h
    rw [cardSet_eq_card_filter, ← hU]
    apply Finset.card_le_card
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact H_x_inv_mem (H_x_self_mem _)
    · exact H_x_self_mem _
    · exact H_x_one_mem _
  exact ⟨h,h3,stabilizer_twice hp,stabilizer_dvd_aux x y,
    cardSet_H_x_dvd_compl_S_xy x y,cardSet_H_x_dvd x⟩

private theorem factor_data (ep : ExceptionalPair x y) :
    ∃ h : ℕ, 3 ≤ h ∧ 2*h ≤ cardSet (fixedSetStabilizer x y) ∧
      h ∣ cardSet (fixedSetStabilizer x y) ∧ h ∣ cardSet (S_xy x y)ᶜ ∧ h ∣ Fintype.card Q := by
  have same {a b : Q} (e : S_xy a b = S_xy x y) (hi : a⁻¹ ≠ a) :
      ∃ h : ℕ, 3 ≤ h ∧ 2*h ≤ cardSet (fixedSetStabilizer x y) ∧
      h ∣ cardSet (fixedSetStabilizer x y) ∧ h ∣ cardSet (S_xy x y)ᶜ ∧ h ∣ Fintype.card Q := by
    have ks : fixedSetStabilizer a b = fixedSetStabilizer x y := by
      have he (t : Q) : Assoc a b t ↔ Assoc x y t := Set.ext_iff.mp e t
      ext u
      simp only [fixedSetStabilizer,Set.mem_ofPred_eq,he]
    rw [← e,← ks]
    exact factor_aux (by rw [e]; exact ep.proper) hi
  have swap (u v : Q) : S_xy u v = S_xy v u := by
    ext a
    exact ⟨fun h => assoc_swap12 h, fun h => assoc_swap12 h⟩
  by_cases hx : x⁻¹ = x
  · by_cases hy : y⁻¹ = y
    · have hxy : (x * y)⁻¹ ≠ x * y := by
        rw [mul_inv_rev, hx, hy]
        exact Ne.symm ep.noncommuting
      have e : S_xy (x*y) x = S_xy x y := by
        rw [swap (x*y)]
        ext a
        change Assoc x (x*y) a ↔ Assoc x y a
        exact ⟨fun h => assoc_cycle ((assoc_mul_self_iff a x y).mp (assoc_cycle2 h)),
          fun h => assoc_cycle ((assoc_mul_self_iff a x y).mpr (assoc_cycle2 h))⟩
      exact same e hxy
    · exact same (swap y x) hy
  · exact same rfl hx

theorem Obstruction.twelve (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    12 ≤ cardSet (S_xy x y)ᶜ := by
  obtain ⟨h,hh,ht,hk,hm,_⟩ := factor_data ep
  have le := cardSet_fixedSetStabilizer_le_compl ep.proper
  rcases le.eq_or_lt with e | elt
  · have hl := ep.large
    have maj : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
    obtain ⟨N,hN⟩ := single_coset_normal e
    have bad : ∃ a ∈ fixedSetStabilizer x y, ∃ b ∈ fixedSetStabilizer x y,
        ∃ c ∈ fixedSetStabilizer x y, ¬ Assoc a b c := by
      by_contra! ass
      have hbot := obs.no_group N (by
        intro a ha b hb c hc
        exact ass a (hN ▸ (show a ∈ N.carrier from ha)) b (hN ▸ (show b ∈ N.carrier from hb))
          c (hN ▸ (show c ∈ N.carrier from hc)))
      have hmem : compC x y ∈ N.carrier := by rw [hN]; exact stabilizer_contains_companion _ _
      rw [hbot] at hmem
      exact ep.nontrivial.2 hmem
    have := nonassoc_stabilizer_large ep.proper maj bad
    omega
  · have he : Even (cardSet (fixedSetStabilizer x y)) → Even (cardSet (S_xy x y)ᶜ) :=
      even_complement
    obtain ⟨k,hk⟩ := hk
    obtain ⟨m,hm⟩ := hm
    by_contra! hsmall
    have he' : h ≤ 5 := by omega
    simp only [even_iff_two_dvd] at he
    interval_cases h <;> omega

theorem Obstruction.order38 (obs : Obstruction Q) : 38 ≤ Fintype.card Q := by
  classical
  obtain ⟨x,y,ep⟩ := obs.exceptional
  have ht := obs.twelve ep
  have hm := ep.large
  obtain ⟨k,hk⟩ := obs.order.1
  have e : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  omega

end MoufangAssoc.Research
