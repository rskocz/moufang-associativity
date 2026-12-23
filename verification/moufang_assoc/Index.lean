import Frontier

/-!
# A numerical obstruction visible before passing to a minimal quotient

Noncommutativity means that at least one of x, y and xy differs from
its inverse. Its adjoint subloop has size at least three and index at
least eight. Both restrictions pass to the index of the original nucleus.
-/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

/-- Fibre count from the quotient probability argument, extracted as divisibility. -/
theorem card_dvd_of_onto {Q' : Type*} [MoufangLoop Q'] [Fintype Q']
    (π : Q → Q') (hmul : ∀ a b, π (a * b) = π a * π b)
    (hsurj : Function.Surjective π) : Fintype.card Q' ∣ Fintype.card Q := by
  classical
  set K := Finset.univ.filter (fun k : Q => π k = 1)
  have hfiber : ∀ q' : Q', (Finset.univ.filter (fun x : Q => π x = q')).card = K.card := by
    intro q'
    rcases hsurj q' with ⟨x0, rfl⟩
    have hbij : Finset.univ.filter (fun x : Q => π x = π x0) = K.image (x0 * ·) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
      constructor
      · intro hy
        refine ⟨x0⁻¹ * y, ?_, mul_inv_cancel_left x0 y⟩
        have h1 := hmul x0 (x0⁻¹ * y)
        rw [mul_inv_cancel_left, hy] at h1
        exact mul_left_cancel (x := π x0) (by rw [MoufangLoop.mul_one]; exact h1.symm)
      · rintro ⟨k, hk, rfl⟩
        rw [hmul, hk, MoufangLoop.mul_one]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
  have hcard_Q : Fintype.card Q = K.card * Fintype.card Q' := by
    have h' : (∑ b : Q', (Finset.univ.filter (fun a : Q => π a = b)).card) =
        Fintype.card Q := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← h']
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact ⟨K.card, hcard_Q.trans (Nat.mul_comm _ _)⟩

noncomputable def nucleusIndex (Q : Type*) [MoufangLoop Q] [Fintype Q] : ℕ :=
  Fintype.card (LoopQuotient (nucleusNormalSubloop Q))

theorem nucleusIndex_dvd (Q : Type*) [MoufangLoop Q] [Fintype Q] :
    nucleusIndex Q ∣ Fintype.card Q :=
  card_dvd_of_onto _ (LoopQuotient.mk_mul (nucleusNormalSubloop Q))
    (LoopQuotient.mk_surjective _)

/-- Surjections to loops with trivial nucleus factor through the nucleus quotient. -/
theorem dvd_nucleusIndex {R : Type*} [MoufangLoop R] [Fintype R] (π : Q → R)
    (hm : ∀ a b, π (a * b) = π a * π b) (hs : Function.Surjective π)
    (hN : Nucleus R = {1}) : Fintype.card R ∣ nucleusIndex Q := by
  let N := nucleusNormalSubloop Q
  have kills (a : Q) (ha : a ∈ N) : π a = 1 := by
    have h : π a ∈ Nucleus R := by
      intro b c
      obtain ⟨u,rfl⟩ := hs b
      obtain ⟨v,rfl⟩ := hs c
      unfold Assoc
      rw [← hm, ← hm, ← hm, ← hm, show a * u * v = a * (u * v) from ha u v]
    rwa [hN, Set.mem_singleton_iff] at h
  let f : LoopQuotient N → R := Quotient.lift π (by
    intro a b hab
    have h := kills (a * b⁻¹) hab
    have he := hm (a * b⁻¹) b
    rw [inv_mul_cancel_right, h, MoufangLoop.one_mul] at he
    exact he)
  refine card_dvd_of_onto f ?_ ?_
  · intro a b
    obtain ⟨x,rfl⟩ := LoopQuotient.mk_surjective N a
    obtain ⟨y,rfl⟩ := LoopQuotient.mk_surjective N b
    exact hm x y
  · intro r
    obtain ⟨x,rfl⟩ := hs r
    exact ⟨LoopQuotient.mk N x,rfl⟩

def OrderObstruction (n : ℕ) : Prop :=
  Even n ∧ ∃ h k : ℕ, 3 ≤ h ∧ 8 ≤ k ∧ n = h * k

theorem OrderObstruction.of_dvd {m n : ℕ} (h : OrderObstruction m) (dh : m ∣ n)
    (pos : 0 < n) : OrderObstruction n := by
  obtain ⟨⟨b, hb⟩, h, k, hh, hk, he⟩ := h
  obtain ⟨l, rfl⟩ := dh
  have hl : 1 ≤ l := Nat.pos_of_mul_pos_left pos
  exact ⟨⟨b*l, by rw [hb, add_mul]⟩, h, k*l, hh, le_trans hk (Nat.le_mul_of_pos_right k hl),
    by rw [he, Nat.mul_assoc]⟩

private theorem big_adjoint {x y : Q} (hp : S_xy x y ≠ Set.univ)
    (hl : Fintype.card Q < 2 * cardSet (S_xy x y)) (hi : x⁻¹ ≠ x) :
    ∃ h k : ℕ, 3 ≤ h ∧ 8 ≤ k ∧ Fintype.card Q = h * k := by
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
  obtain ⟨k, hk⟩ := cardSet_H_x_dvd x
  refine ⟨h,k,h3,?_,hk⟩
  by_contra! hh
  apply hl.not_ge
  apply half_of_index_le_seven _ hp
  exact hk.le.trans (by rw [Nat.mul_comm 7]; exact Nat.mul_le_mul_left _ (by omega))

theorem ExceptionalPair.order_factor {x y : Q} (ep : ExceptionalPair x y) :
    ∃ h k : ℕ, 3 ≤ h ∧ 8 ≤ k ∧ Fintype.card Q = h * k := by
  have h := ep.large
  have hm : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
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
      exact big_adjoint (e.symm ▸ ep.proper) (e.symm ▸ hm) hxy
    · exact big_adjoint (by rw [swap y]; exact ep.proper) (by rw [swap y]; exact hm) hy
  · exact big_adjoint ep.proper hm hx

theorem index_obstruction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    OrderObstruction (nucleusIndex Q) := by
  obtain ⟨R, l, f, π, hm, hs, _, hN, he, _, _, _, x, y, ep⟩ := routeB hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hd := dvd_nucleusIndex π hm hs hN
  exact OrderObstruction.of_dvd ⟨he,ep.order_factor⟩ hd
    (Fintype.card_pos_iff.mpr ⟨1⟩)

/-- Classes of orders ruled out by the obstruction. -/
def SimpleSizes (n : ℕ) : Prop :=
  n < 24 ∨ Odd n ∨ ∃ p : ℕ, Nat.Prime p ∧ n = 2*p

theorem SimpleSizes.exclude {n : ℕ} (h : SimpleSizes n) : ¬ OrderObstruction n := by
  rintro ⟨he, a, b, ha, hb, hab⟩
  rcases h with small | odd | ⟨p,hp,hp'⟩
  · exact small.not_ge (le_trans (Nat.mul_le_mul ha hb) hab.ge)
  · exact (Nat.not_even_iff_odd.mpr odd) he
  · have dv : p ∣ a*b := by rw [← hab, hp']; exact dvd_mul_left p 2
    rcases hp.dvd_mul.mp dv with hd | hd
    · have ha' := Nat.le_of_dvd (by omega : 0 < a) hd
      have hmul := Nat.mul_le_mul ha' hb
      have := hp.pos
      omega
    · have hb' := Nat.le_of_dvd (by omega : 0 < b) hd
      have hmul := Nat.mul_le_mul ha hb'
      have := hp.pos
      omega

/-- Applies to the number of elements of Q or to the index of its nucleus. -/
theorem by_size (hn : ¬ IsAssociative Q)
    (size : SimpleSizes (Fintype.card Q) ∨ SimpleSizes (nucleusIndex Q)) :
    Conclusion Q := by
  by_contra fail
  have ho := index_obstruction hn fail
  rcases size with h | h
  · exact h.exclude (ho.of_dvd (nucleusIndex_dvd Q) (Fintype.card_pos_iff.mpr ⟨1⟩))
  · exact h.exclude ho

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.index_obstruction
#print axioms MoufangAssoc.Research.by_size
