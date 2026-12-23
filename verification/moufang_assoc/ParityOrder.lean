import OverlapParity

/-! # A necessary order test and the remaining composite case -/
namespace MoufangAssoc.Research
open scoped Classical
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y : Q}

def ParityOrder (n : ℕ) : Prop :=
  Even n ∧ ∃ k q : ℕ, 6 ≤ k ∧ 16 ≤ q ∧ ¬ Nat.Prime k ∧ ¬ Nat.Prime q ∧ n = k*q

theorem ParityOrder.ge {n : ℕ} (h : ParityOrder n) : 96 ≤ n := by
  obtain ⟨_,_,_,hk,hq,_,_,rfl⟩ := h
  exact Nat.mul_le_mul hk hq

theorem ParityOrder.graph {n : ℕ} (h : ParityOrder n) : GraphOrder n := by
  obtain ⟨he,k,q,hk,hq,_,c,e⟩ := h
  exact ⟨he,k,q,hk,by omega,c,e⟩

theorem ParityOrder.up {m n : ℕ} (h : ParityOrder m) (dv : m ∣ n) (hn : 0 < n) :
    ParityOrder n := by
  obtain ⟨⟨a,ha⟩,k,q,hk,hq,nk,nq,e⟩ := h
  obtain ⟨b,rfl⟩ := dv
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  refine ⟨⟨a*b,by rw [ha,add_mul]⟩,k*b,q,hk.trans (Nat.le_mul_of_pos_right k hb),
    hq,?_,nq,by rw [e,Nat.mul_right_comm]⟩
  intro p
  have he := (p.dvd_iff_eq (show k ≠ 1 by omega)).mp (dvd_mul_right k b)
  exact nk (he ▸ p)

theorem two_factors {n : ℕ} (h : 2 ≤ n) (p : ¬ Nat.Prime n) :
    2 ≤ n.primeFactorsList.length := by
  have e := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  cases eq : n.primeFactorsList with
  | nil => simp [eq] at e; omega
  | cons a l =>
    cases l with
    | nil =>
      have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [eq])
      simp [eq] at e
      exact False.elim (p (e ▸ ha))
    | cons => simp

theorem ParityOrder.four_factors {n : ℕ} (h : ParityOrder n) :
    4 ≤ n.primeFactorsList.length := by
  obtain ⟨_,k,q,hk,hq,nk,nq,rfl⟩ := h
  have a := two_factors (by omega) nk
  have b := two_factors (by omega) nq
  have e := (Nat.perm_primeFactorsList_mul (show k ≠ 0 by omega)
    (show q ≠ 0 by omega)).length_eq
  rw [List.length_append] at e
  omega

theorem stabilizer_composite (hp : S_xy x y ≠ Set.univ) :
    ¬ Nat.Prime (cardSet (fixedSetStabilizer x y)) := by
  have hx : x ∉ Nucleus Q := fun h => hp (Set.eq_univ_iff_forall.mpr (h y))
  have h := cardSet_nucleus_le_half_H_x hx
  have pos : 0 < cardSet (Nucleus Q) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nucleus_one_mem⟩⟩
  have low := stabilizer_twice hp
  intro p
  have eq := (p.dvd_iff_eq (show cardSet (H_x x) ≠ 1 by omega)).mp (stabilizer_dvd_aux x y)
  omega

theorem degree_even {r : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = r) :
    Even (Fintype.card (Vertex x y) * r) := by
  let D := Finset.univ.filter (fun p : Vertex x y × Vertex x y => Edge p.1 p.2)
  have size : D.card = Fintype.card (Vertex x y) * r := by
    unfold D
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have row (u : Vertex x y) : (∑ v, if Edge u v then 1 else 0) = r := by
      rw [← Finset.card_filter]; exact deg _
    simp_rw [row,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  let f : D → D := fun t => ⟨t.val.swap,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,edge_rev (Finset.mem_filter.mp t.property).2⟩⟩
  have inv : Function.Involutive f := fun _ => rfl
  have hp : (inv.toPerm f) ^ 2 ^ 1 = 1 := by
    rw [pow_one,pow_two]; exact Equiv.ext inv
  rw [← size,← Fintype.card_coe,even_iff_two_dvd]
  by_contra hn
  obtain ⟨t,ht⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hn hp
  have eq : t.val.1 = t.val.2 := congrArg (fun a : D => a.val.2) ht
  have e : Edge t.val.1 t.val.2 := (Finset.mem_filter.mp t.property).2
  obtain ⟨a,ha⟩ := cls_onto _ _ t.val.2
  rw [eq,← ha,edge_cls,mul_inv_self] at e
  exact e (assoc_one_right _ _)

/-- Fixed elements translate each row to a non-neighbour and preserve
all intersection sizes. The preimage of the base row is constrained by
the inverse-row identity. -/
theorem shift_witness {s : Vertex x y} (clear : ¬ Edge (cls x y 1) s) :
    ∃ j : Vertex x y, (∀ z, ¬ Edge (cls x y 1) z → (Edge s z ↔ Edge j z)) ∧
      ∃ f : Equiv.Perm (Vertex x y), f (cls x y 1) = s ∧ f j = cls x y 1 ∧
        (∀ i, ¬ Edge i (f i)) ∧
        ∀ i t, (nb (f i) ∩ nb (f t)).card = (nb i ∩ nb t).card := by
  obtain ⟨a,rfl⟩ := cls_onto _ _ s
  rw [edge_swap,edge_cls,inv_one,MoufangLoop.mul_one,not_not] at clear
  let f := Equiv.ofBijective (shift x y a) (Finite.injective_iff_bijective.mp (shift_inj clear))
  let g := Equiv.ofBijective (shift x y a⁻¹)
    (Finite.injective_iff_bijective.mp (shift_inj (assoc_inv_right clear)))
  have act (t : Q) : f (cls x y t) = cls x y (a*t) := shift_cls clear t
  refine ⟨cls x y a⁻¹,?_,f,by rw [act,MoufangLoop.mul_one],by rw [act,mul_inv_self],?_,?_⟩
  · intro z hz
    obtain ⟨t,rfl⟩ := cls_onto _ _ z
    rw [edge_cls,MoufangLoop.one_mul,not_not] at hz
    rw [edge_cls,edge_cls]
    exact not_congr ⟨inverse_rows hz,fun h => by simpa using inverse_rows hz h⟩
  · intro i
    obtain ⟨t,rfl⟩ := cls_onto _ _ i
    rw [act,edge_swap,edge_cls,MoufangLoop.mul_inv_cancel_right,not_not]
    exact clear
  · intro i t
    symm
    apply Finset.card_equiv g
    intro u
    rw [Finset.mem_inter,Finset.mem_inter,mem_nb,mem_nb,mem_nb,mem_nb]
    exact and_congr (edge_shift clear i u).symm (edge_shift clear t u).symm

/-- When the inverse pattern has only one candidate, each pair of
overlap counts must occur in reverse order at a non-neighbour. -/
theorem swap_test {s : Vertex x y} (clear : ¬ Edge (cls x y 1) s)
    (unique : ∀ j, (∀ z, ¬ Edge (cls x y 1) z → (Edge s z ↔ Edge j z)) → j = s)
    (v : Vertex x y) :
    ∃ w, ¬ Edge v w ∧
      (nb w ∩ nb s).card = (nb v ∩ nb (cls x y 1)).card ∧
      (nb w ∩ nb (cls x y 1)).card = (nb v ∩ nb s).card := by
  obtain ⟨j,hj,f,base,inv,free,keep⟩ := shift_witness clear
  rw [unique _ hj] at inv
  exact ⟨f v,free v,by simpa only [base] using keep v (cls x y 1),
    by simpa only [inv] using keep v s⟩

structure ParityPair (x y : Q) : Prop extends GraphPair x y where
  factors : ¬ Nat.Prime (cardSet (fixedSetStabilizer x y))
  counts : ∃ r : ℕ, (∀ i : Vertex x y, (nb i).card = r) ∧ 5 ≤ r ∧
    3*r < Fintype.card (Vertex x y) ∧ Even (Fintype.card (Vertex x y) * r)
  odd_masks : ∀ k : ℕ, Odd k → ∀ i : Vertex x y,
    Even (Finset.univ.filter (fun j => i ≠ j ∧ Masked i j ∧ (nb i ∩ nb j).card = k)).card
  full : ∀ B : BinaryBlocks x y, ∀ c, 0 < B.profile c
  swap : ∀ s : Vertex x y, ¬ Edge (cls x y 1) s →
    (∀ j, (∀ z, ¬ Edge (cls x y 1) z → (Edge s z ↔ Edge j z)) → j = s) →
    ∀ v, ∃ w, ¬ Edge v w ∧
      (nb w ∩ nb s).card = (nb v ∩ nb (cls x y 1)).card ∧
      (nb w ∩ nb (cls x y 1)).card = (nb v ∩ nb s).card
  cyclic : ∀ q : ℕ, [NeZero q] → AdditiveGraph x y (ZMod q) →
    ∀ p j : ℕ, Nat.Prime p → q ≠ p^j

theorem Obstruction.parity_pair (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    ParityPair x y := by
  have hi := ep.large
  obtain ⟨_,q,r,_,_,_,_,hr,lo,_,_,_,vert,deg⟩ := obs.five_classes ep
  refine ⟨obs.graph_pair ep,stabilizer_composite ep.proper,⟨r,deg,hr,by omega,degree_even deg⟩,
    odd_masked (by omega),fun B => B.profile_pos obs ep.proper,fun _ => swap_test,?_⟩
  intro n inst G p j hp e
  exact G.exclude_power obs ep hp ((Fintype.card_congr G.l).symm.trans ((ZMod.card _).trans e))

theorem Obstruction.parity_order (obs : Obstruction Q) : ParityOrder (Fintype.card Q) := by
  obtain ⟨a,b,ep⟩ := obs.exceptional
  obtain ⟨k,q,_,eq,hk,e,_,_,_,_,hq,nq,_⟩ := obs.five_classes ep
  exact ⟨obs.order.1,k,q,hk,hq,by rw [eq]; exact stabilizer_composite ep.proper,nq,e⟩

theorem parity_reduction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      96 ≤ Fintype.card R ∧ ∃ x y : R, ParityPair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs,dv,_,a,b,hp⟩ := graph_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  exact ⟨R,l,f,π,hm,hs,obs,dv,obs.parity_order.ge,a,b,obs.parity_pair hp.toExceptionalPair⟩

theorem parity_order_test (hn : ¬ IsAssociative Q)
    (h : ¬ ParityOrder (nucleusIndex Q) ∨ ¬ ParityOrder (Fintype.card Q)) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs,hd,_⟩ := parity_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hi := obs.parity_order.up hd (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact h.elim (fun h => h hi) (fun h => h (hi.up (nucleusIndex_dvd Q)
    (Fintype.card_pos_iff.mpr ⟨1⟩)))

theorem below_ninety_six (hn : ¬ IsAssociative Q)
    (h : Fintype.card Q < 96 ∨ nucleusIndex Q < 96) : Conclusion Q :=
  parity_order_test hn (h.elim (fun e => Or.inr (fun p => e.not_ge p.ge))
    (fun e => Or.inl (fun p => e.not_ge p.ge)))

theorem few_factors (hn : ¬ IsAssociative Q)
    (h : (Fintype.card Q).primeFactorsList.length ≤ 3 ∨
      (nucleusIndex Q).primeFactorsList.length ≤ 3) : Conclusion Q :=
  parity_order_test hn (h.elim (fun e => Or.inr (fun p => by have := p.four_factors; omega))
    (fun e => Or.inl (fun p => by have := p.four_factors; omega)))

theorem finish_parity
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ ParityPair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := parity_reduction hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
