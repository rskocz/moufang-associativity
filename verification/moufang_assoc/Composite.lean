import MaskSubgroup

/-! # Exclusions at composite orders

The additive hypothesis is explicit. The index of the subgroup of
hidden differences is binary. Every element of prime order in that
subgroup forces a hidden difference with order divisible by this prime.
For cyclic graphs the same holds for the full prime power.
-/
namespace MoufangAssoc.Research.AdditiveGraph
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
    {A : Type*} [AddCommGroup A] (G : AdditiveGraph x y A)

omit [Fintype Q] in
theorem mask_dvd {a b : A} (h : Masked (G.l a) (G.l b)) :
    addOrderOf (a-b) ∣ Nat.card G.subgroup := by
  rw [← AddSubgroup.addOrderOf_mk (a-b) (G.mask_mem h)]
  exact addOrderOf_dvd_natCard _

theorem odd_part (ep : ExceptionalPair x y) {n : ℕ} (ho : Odd n)
    (dvd : n ∣ Fintype.card (Vertex x y)) : n ∣ Nat.card G.subgroup := by
  have h := ep.large
  obtain ⟨e,split,_⟩ := G.block_split (by omega)
  rw [split] at dvd
  exact ((Nat.coprime_two_right.mpr ho).pow_right e).dvd_of_dvd_mul_left dvd

theorem prime_bound (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (dv : p ∣ Fintype.card (Vertex x y)) :
    p ≤ (nb (G.l 0)).card := by
  let : Fintype A := Fintype.ofEquiv _ G.l.symm
  have : Fact p.Prime := ⟨hp⟩
  have ph := G.odd_part ep ho dv
  rw [Nat.card_eq_fintype_card] at ph
  obtain ⟨t,ht⟩ := exists_prime_addOrderOf_dvd_card p ph
  let U := Finset.univ.filter (fun ab : A × A => Masked (G.l ab.1) (G.l ab.2))
  let m := U.prod (fun ab => addOrderOf (ab.1-ab.2))
  have dvd (a b : A) (h : Masked (G.l a) (G.l b)) : addOrderOf (a-b) ∣ m :=
    Finset.dvd_prod_of_mem (fun ab : A × A => addOrderOf (ab.1-ab.2))
      (show (a,b) ∈ U from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d := G.killed dvd t
  rw [ht] at d
  obtain ⟨⟨a,b⟩,hm,h⟩ := (hp.prime.dvd_finsetProd_iff (fun ab : A × A => addOrderOf (ab.1-ab.2))).mp d
  exact (Nat.le_of_dvd (addOrderOf_pos (a-b)) h).trans
    (G.order_bound obs ep (Finset.mem_filter.mp hm).2)

include G in
theorem exclude_small_cofactor (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (dv : p ∣ Fintype.card (Vertex x y))
    (small : Fintype.card (Vertex x y) ≤ 3*p) : False := by
  have h := G.prime_bound obs ep hp ho dv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,vert,deg⟩ := obs.four_classes ep
  rw [deg] at h
  omega

variable [IsAddCyclic A]

theorem prime_power_witness {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hd : p^j ∣ Nat.card G.subgroup) :
    ∃ a b : A, Masked (G.l a) (G.l b) ∧ p^j ∣ addOrderOf (a-b) := by
  let : Fintype A := Fintype.ofEquiv _ G.l.symm
  by_contra! none
  let m := Nat.card G.subgroup
  have kill (a b : A) (h : Masked (G.l a) (G.l b)) : addOrderOf (a-b) ∣ m / p := by
    obtain ⟨c,hc⟩ := G.mask_dvd h
    have pd : p ∣ c := by
      by_contra hn
      rw [hc] at hd
      exact none a b h (((hp.coprime_iff_not_dvd.mpr hn).pow_left j).dvd_of_dvd_mul_right hd)
    apply Nat.dvd_div_of_mul_dvd
    unfold m
    rw [hc,Nat.mul_comm p]
    exact Nat.mul_dvd_mul_left _ pd
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := G.subgroup)
  have dd := G.killed kill g
  rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg] at dd
  have pos : 0 < m := Nat.card_pos
  have pd : p ∣ m := (dvd_pow_self p hj.ne').trans hd
  have aux := Nat.mul_div_cancel' pd
  have ppos : 0 < m / p := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at aux
    omega
  exact (Nat.div_lt_self pos hp.one_lt).not_ge (Nat.le_of_dvd ppos dd)

theorem power_bound (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p j : ℕ} (hp : p.Prime) (ho : Odd p) (hj : 0 < j)
    (hd : p^j ∣ Fintype.card (Vertex x y)) :
    p^j ≤ (nb (G.l 0)).card := by
  let : Fintype A := Fintype.ofEquiv _ G.l.symm
  obtain ⟨a,b,h,d⟩ := G.prime_power_witness hp hj (G.odd_part ep ho.pow hd)
  exact (Nat.le_of_dvd (addOrderOf_pos _) d).trans (G.order_bound obs ep h)

theorem mixed_block (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p j : ℕ} (hp : p.Prime) : Nat.card G.subgroup ≠ p^j := by
  let : Fintype A := Fintype.ofEquiv _ G.l.symm
  intro h
  by_cases hj : 0 < j
  · obtain ⟨a,b,mask,dv⟩ := G.prime_power_witness hp hj h.symm.dvd
    exact (G.strict_order obs ep mask).not_ge (h ▸ Nat.le_of_dvd (addOrderOf_pos _) dv)
  have mask : Masked (G.l 0) (G.l 0) := ⟨G.l 0,fun _ _ => Iff.rfl⟩
  have lt := G.strict_order obs ep mask
  rw [h,Nat.eq_zero_of_not_pos hj,pow_zero,sub_self,addOrderOf_zero] at lt
  omega

include G in
theorem exclude_power (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p j : ℕ} (hp : p.Prime) (h : Fintype.card (Vertex x y) = p^j) : False := by
  have hi := ep.large
  obtain ⟨e,he,_⟩ := G.block_split (by omega)
  have dv : Nat.card G.subgroup ∣ p^j := by rw [← h,he]; exact dvd_mul_left _ _
  obtain ⟨_,_,eq⟩ := (Nat.dvd_prime_pow hp).mp dv
  exact G.mixed_block obs ep hp eq

include G in
theorem exclude_small_times_power (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {p j : ℕ} (hp : p.Prime) (ho : Odd p) (hj : 0 < j)
    (hd : p^j ∣ Fintype.card (Vertex x y))
    (small : Fintype.card (Vertex x y) ≤ 3*p^j) : False := by
  have h := G.power_bound obs ep hp ho hj hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,vert,deg⟩ := obs.four_classes ep
  rw [deg] at h
  omega

end MoufangAssoc.Research.AdditiveGraph
