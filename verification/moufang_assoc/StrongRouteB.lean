import ThreeClasses
import FromTable

/-!
# The remaining counting problem

The quantified hypotheses are displayed in the last two theorems.
No finite classification input is used.
-/

namespace MoufangAssoc.Research
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q]

/-- Necessary arithmetic conditions, inherited by all positive multiples. -/
def PossibleOrder (n : ℕ) : Prop :=
  Even n ∧ ∃ k q : ℕ, 6 ≤ k ∧ 10 ≤ q ∧ n = k*q

theorem PossibleOrder.ge {n : ℕ} (h : PossibleOrder n) : 60 ≤ n := by
  obtain ⟨_,k,q,hk,hq,rfl⟩ := h
  exact Nat.mul_le_mul hk hq

theorem PossibleOrder.up {m n : ℕ} (h : PossibleOrder m) (dv : m ∣ n) (hn : 0 < n) :
    PossibleOrder n := by
  obtain ⟨⟨a,ha⟩,k,q,hk,hq,he⟩ := h
  obtain ⟨b,rfl⟩ := dv
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  exact ⟨⟨a*b,by rw [ha,add_mul]⟩,k,q*b,hk,hq.trans (Nat.le_mul_of_pos_right q hb),
    by rw [he,Nat.mul_assoc]⟩

theorem stabilizer_six {x y : Q} (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    6 ≤ cardSet (fixedSetStabilizer x y) := by
  classical
  have h5 := proper_majority_stabilizer_card hm hp
  have h2 := stabilizer_twice hp
  have hx : x ∉ Nucleus Q := fun h => hp (Set.eq_univ_iff_forall.mpr (h y))
  have h := cardSet_nucleus_le_half_H_x hx
  have pos : 0 < cardSet (Nucleus Q) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nucleus_one_mem⟩⟩
  obtain ⟨k,hk⟩ := stabilizer_dvd_aux x y
  by_contra! hsmall
  have e : cardSet (H_x x) = 2 := by omega
  rw [e] at hk
  omega

structure RemainingPair (x y : Q) : Prop extends ExceptionalPair x y where
  outside : ∃ a : Q, a*a ∉ fixedSetStabilizer x y
  spread : ∀ N : NormalSubloop Q, ∀ t : Q, t ∉ N → ∀ z : Q,
    ∃ w, ¬ Assoc x y w ∧ LoopQuotient.mk N w ≠ LoopQuotient.mk N z
  sizes : ∃ k q r : ℕ, k = cardSet (fixedSetStabilizer x y) ∧ 6 ≤ k ∧
    Fintype.card Q = k*q ∧ cardSet (S_xy x y)ᶜ = k*r ∧
    3 ≤ r ∧ 3*r < q ∧ q+4 ≤ 8*r

theorem Obstruction.remaining (obs : Obstruction Q) {x y : Q} (ep : ExceptionalPair x y) :
    RemainingPair x y := by
  classical
  have hl := ep.large
  have hm : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
  have k6 := stabilizer_six ep.proper hm
  have h3 := obs.three_stabilizers ep.proper hl
  have hs := obs.support ep.proper
  have ht : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  obtain ⟨q,hq⟩ := stabilizer_dvd_order hm
  obtain ⟨r,hr⟩ := stabilizer_dvd_fail hm
  let k := cardSet (fixedSetStabilizer x y)
  have pos : 0 < k := by unfold k; omega
  refine ⟨ep,obs.square_outside ep.proper hm,fun N t hn z => obs.spread ep.proper N t hn z,
    k,q,r,rfl,k6,hq,hr,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pos
    unfold k
    rw [← hr,Nat.mul_comm _ 3]
    exact h3
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [Nat.mul_left_comm k 3]
    unfold k
    rw [← hr,← hq]
    omega
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add,Nat.mul_left_comm k 8,Nat.mul_comm k 4]
    unfold k
    rw [← hr,← hq]
    exact hs

theorem Obstruction.possible (obs : Obstruction Q) : PossibleOrder (Fintype.card Q) := by
  obtain ⟨x,y,hp⟩ := obs.exceptional
  obtain ⟨k,q,r,_,hk,hq,_,hr,hs,_⟩ := (obs.remaining hp).sizes
  exact ⟨obs.order.1,k,q,hk,by omega,hq⟩

/-- A failure of the conjecture must have a quotient with these restrictions. -/
theorem routeB_reduced (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      60 ≤ Fintype.card R ∧ ∃ x y : R, RemainingPair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs⟩ := counterexample hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  obtain ⟨x,y,ep⟩ := obs.exceptional
  exact ⟨R,l,f,π,hm,hs,obs,dvd_nucleusIndex π hm hs obs.nucleus,obs.possible.ge,
    x,y,obs.remaining ep⟩

theorem by_order_test (hn : ¬ IsAssociative Q)
    (h : ¬ PossibleOrder (nucleusIndex Q) ∨ ¬ PossibleOrder (Fintype.card Q)) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs⟩ := counterexample hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hd := dvd_nucleusIndex π hm hs obs.nucleus
  have hi := obs.possible.up hd (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact h.elim (fun h => h hi) (fun h => h (hi.up (nucleusIndex_dvd Q)
    (Fintype.card_pos_iff.mpr ⟨1⟩)))

theorem below_sixty (hn : ¬ IsAssociative Q)
    (h : Fintype.card Q < 60 ∨ nucleusIndex Q < 60) : Conclusion Q :=
  by_order_test hn (h.elim (fun e => Or.inr (fun p => e.not_ge p.ge))
    (fun e => Or.inl (fun p => e.not_ge p.ge)))

theorem small_multiple_prime {n : ℕ} (h : ∃ p a : ℕ, Nat.Prime p ∧ a ≤ 5 ∧ n = a*p) :
    ¬ PossibleOrder n := by
  obtain ⟨p,a,hp,ha,rfl⟩ := h
  rintro ⟨_,k,q,hk,hq,e⟩
  have d : p ∣ k*q := by rw [← e]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp d with dv | dv
  · have h1 := Nat.le_of_dvd (by omega : 0 < k) dv
    have h2 := Nat.mul_le_mul h1 hq
    have h3 := Nat.mul_le_mul_right p ha
    have := hp.pos
    omega
  · have h1 := Nat.le_of_dvd (by omega : 0 < q) dv
    have h2 := Nat.mul_le_mul hk h1
    have h3 := Nat.mul_le_mul_right p ha
    have := hp.pos
    omega

theorem finish_reduced
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ RemainingPair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := routeB_reduced hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
