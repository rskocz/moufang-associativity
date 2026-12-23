import PrimeExclusion

/-! # Consequences of the graph argument for the order and the nucleus index -/
namespace MoufangAssoc.Research
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q]

/-- A necessary divisibility test on any positive multiple of the order of
the minimal quotient. The factor q is composite and at least fourteen. -/
def GraphOrder (n : ℕ) : Prop :=
  Even n ∧ ∃ k q : ℕ, 6 ≤ k ∧ 14 ≤ q ∧ ¬ Nat.Prime q ∧ n = k*q

theorem GraphOrder.ge {n : ℕ} (h : GraphOrder n) : 84 ≤ n := by
  obtain ⟨_,k,q,hk,hq,_,rfl⟩ := h
  exact Nat.mul_le_mul hk hq

theorem GraphOrder.up {m n : ℕ} (h : GraphOrder m) (dv : m ∣ n) (hn : 0 < n) :
    GraphOrder n := by
  obtain ⟨⟨a,ha⟩,k,q,hk,hq,hc,he⟩ := h
  obtain ⟨b,rfl⟩ := dv
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  exact ⟨⟨a*b,by rw [ha,add_mul]⟩,k*b,q,hk.trans (Nat.le_mul_of_pos_right k hb),
    hq,hc,by rw [he,Nat.mul_right_comm]⟩

theorem GraphOrder.possible {n : ℕ} (h : GraphOrder n) : PossibleOrder n := by
  obtain ⟨he,k,q,hk,hq,_,e⟩ := h
  exact ⟨he,k,q,hk,by omega,e⟩

theorem GraphOrder.prime_multiple {n p a : ℕ} (h : GraphOrder n) (hp : Nat.Prime p)
    (ha : n = a*p) : 12 ≤ a := by
  obtain ⟨_,k,q,hk,hq,hc,e⟩ := h
  have d : p ∣ k*q := by rw [← e,ha]; exact dvd_mul_left _ _
  have eq := ha.symm.trans e
  apply Nat.le_of_mul_le_mul_right _ hp.pos
  rw [eq]
  rcases hp.dvd_mul.mp d with dv | dv
  · rw [Nat.mul_comm 12]
    exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) dv) (by omega)
  · obtain ⟨b,eb⟩ := dv
    have two : 2 ≤ b := by
      by_contra! hs
      rcases (show b = 0 ∨ b = 1 by omega) with h | h
      · simp [h] at eb
        omega
      · simp [h] at eb
        exact hc (eb.symm ▸ hp)
    have h12 : 12 ≤ k*b := Nat.mul_le_mul hk two
    rw [eb,Nat.mul_comm p,← Nat.mul_assoc k]
    exact Nat.mul_le_mul_right _ h12

structure GraphPair (x y : Q) : Prop extends RemainingPair x y where
  composite : ¬ Nat.Prime (Fintype.card (Vertex x y))
  graph_sizes : ∃ k q r : ℕ, k = cardSet (fixedSetStabilizer x y) ∧ 6 ≤ k ∧
    Fintype.card Q = k*q ∧ cardSet (S_xy x y)ᶜ = k*r ∧
    4 ≤ r ∧ 3*r < q ∧ q+4 ≤ 8*r ∧ 14 ≤ q ∧ ¬ Nat.Prime q ∧
    Fintype.card (Vertex x y) = q ∧ ∀ U : Vertex x y, (nb U).card = r
  connected : ∀ a b : Vertex x y, Relation.EqvGen (Share 1) a b

theorem Obstruction.graph_pair (obs : Obstruction Q) {x y : Q} (ep : ExceptionalPair x y) :
    GraphPair x y := by
  obtain ⟨k,q,r,hk,h6,card,failures,r4,lo,hi,vert,deg⟩ := obs.four_classes ep
  have h := ep.large
  have hc := obs.not_prime_classes ep
  have nq : ¬ Nat.Prime q := by rwa [← vert]
  have ne : q ≠ 13 := by intro he; rw [he] at nq; exact nq (by decide)
  exact ⟨obs.remaining ep,hc,⟨k,q,r,hk,h6,card,failures,r4,lo,hi,by omega,nq,vert,deg⟩,
    obs.graph_connected ep.proper (by omega) deg (by omega)⟩

theorem Obstruction.graph_order (obs : Obstruction Q) : GraphOrder (Fintype.card Q) := by
  obtain ⟨x,y,hp⟩ := obs.exceptional
  obtain ⟨k,q,_,_,hk,hq,_,_,_,_,lo,hc,_⟩ := (obs.graph_pair hp).graph_sizes
  exact ⟨obs.order.1,k,q,hk,lo,hc,hq⟩

theorem graph_reduction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      84 ≤ Fintype.card R ∧ ∃ x y : R, GraphPair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs,dv,_,x,y,hp⟩ := routeB_reduced hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  exact ⟨R,l,f,π,hm,hs,obs,dv,obs.graph_order.ge,x,y,obs.graph_pair hp.toExceptionalPair⟩

theorem graph_order_test (hn : ¬ IsAssociative Q)
    (h : ¬ GraphOrder (nucleusIndex Q) ∨ ¬ GraphOrder (Fintype.card Q)) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs,hd,_⟩ := graph_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hi := obs.graph_order.up hd (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact h.elim (fun h => h hi) (fun h => h (hi.up (nucleusIndex_dvd Q)
    (Fintype.card_pos_iff.mpr ⟨1⟩)))

theorem below_eighty_four (hn : ¬ IsAssociative Q)
    (h : Fintype.card Q < 84 ∨ nucleusIndex Q < 84) : Conclusion Q :=
  graph_order_test hn (h.elim (fun e => Or.inr (fun p => e.not_ge p.ge))
    (fun e => Or.inl (fun p => e.not_ge p.ge)))

theorem finish_graph
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ GraphPair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := graph_reduction hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
