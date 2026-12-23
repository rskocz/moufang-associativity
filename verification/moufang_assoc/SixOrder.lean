import DegreeFive

/-! # A necessary order test and the remaining composite case -/
namespace MoufangAssoc.Research
open scoped Classical
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y : Q}

def SixOrder (n : ℕ) : Prop :=
  Even n ∧ ∃ k q : ℕ, 6 ≤ k ∧ 20 ≤ q ∧ ¬ Nat.Prime k ∧ ¬ Nat.Prime q ∧ n = k*q

theorem SixOrder.ge {n : ℕ} (h : SixOrder n) : 120 ≤ n := by
  obtain ⟨_,_,_,hk,hq,_,_,rfl⟩ := h
  exact Nat.mul_le_mul hk hq

theorem SixOrder.parity {n : ℕ} (h : SixOrder n) : ParityOrder n := by
  obtain ⟨he,k,q,hk,hq,b,c,e⟩ := h
  exact ⟨he,k,q,hk,by omega,b,c,e⟩

theorem SixOrder.up {m n : ℕ} (h : SixOrder m) (dv : m ∣ n) (hn : 0 < n) :
    SixOrder n := by
  obtain ⟨⟨a,ha⟩,k,q,hk,hq,nk,nq,e⟩ := h
  obtain ⟨b,rfl⟩ := dv
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  refine ⟨⟨a*b,by rw [ha,add_mul]⟩,k*b,q,hk.trans (Nat.le_mul_of_pos_right k hb),
    hq,?_,nq,by rw [e,Nat.mul_right_comm]⟩
  intro p
  have he := (p.dvd_iff_eq (show k ≠ 1 by omega)).mp (dvd_mul_right k b)
  exact nk (he ▸ p)

theorem Obstruction.six_classes (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    ∃ k q r : ℕ, k = cardSet (fixedSetStabilizer x y) ∧ 6 ≤ k ∧
    Fintype.card Q = k*q ∧ cardSet (S_xy x y)ᶜ = k*r ∧
    6 ≤ r ∧ 3*r < q ∧ q+4 ≤ 8*r ∧ 20 ≤ q ∧ ¬ Nat.Prime q ∧
    Fintype.card (Vertex x y) = q ∧ ∀ U : Vertex x y, (nb U).card = r := by
  obtain ⟨k,q,r,hk,h6,hq,hr,r5,lo,hi,_,comp,vert,deg⟩ := obs.five_classes ep
  have ne : r ≠ 5 := by
    intro eq
    exact Pent.impossible (x := x) (y := y) ⟨obs,ep,fun u => (deg u).trans eq,by omega⟩
  have n19 : q ≠ 19 := by intro h; rw [h] at comp; exact comp (by decide)
  exact ⟨k,q,r,hk,h6,hq,hr,by omega,lo,hi,by omega,comp,vert,deg⟩

structure SixPair (x y : Q) : Prop extends ParityPair x y where
  high : ∃ r : ℕ, (∀ i : Vertex x y, (nb i).card = r) ∧ 6 ≤ r ∧
    3*r < Fintype.card (Vertex x y) ∧ 20 ≤ Fintype.card (Vertex x y)
  faithful : ∀ N : NormalSubloop Q, N.carrier ⊆ fixedSetStabilizer x y → N = ⊥
  motion : ∃ p : PairMove x y, p.f.support.Nonempty ∧ p.f.support ⊆ nb (cls x y 1)

theorem Obstruction.six_pair (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    SixPair x y := by
  have hi := ep.large
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  obtain ⟨_,q,r,_,_,_,_,hr,lo,_,hq,_,vert,deg⟩ := obs.six_classes ep
  refine ⟨obs.parity_pair ep,⟨r,deg,hr,by omega,by omega⟩,obs.no_core ep.proper hm,?_⟩
  obtain ⟨f,g,⟨i,hi⟩,quiet,act⟩ := obs.local_action ep.proper hm
  refine ⟨⟨(f,g),fun a b => (act a b).symm⟩,⟨i,Equiv.Perm.mem_support.mpr hi⟩,?_⟩
  intro t ht
  rw [mem_nb]
  exact Classical.byContradiction fun k => Equiv.Perm.mem_support.mp ht (quiet t k)

theorem Obstruction.six_order (obs : Obstruction Q) : SixOrder (Fintype.card Q) := by
  obtain ⟨a,b,ep⟩ := obs.exceptional
  obtain ⟨k,q,_,eq,hk,e,_,_,_,_,hq,nq,_⟩ := obs.six_classes ep
  exact ⟨obs.order.1,k,q,hk,hq,by rw [eq]; exact stabilizer_composite ep.proper,nq,e⟩

theorem six_reduction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      120 ≤ Fintype.card R ∧ ∃ x y : R, SixPair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs,dv,_,a,b,hp⟩ := graph_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  exact ⟨R,l,f,π,hm,hs,obs,dv,obs.six_order.ge,a,b,obs.six_pair hp.toExceptionalPair⟩

theorem six_order_test (hn : ¬ IsAssociative Q)
    (h : ¬ SixOrder (nucleusIndex Q) ∨ ¬ SixOrder (Fintype.card Q)) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs,hd,_⟩ := six_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hi := obs.six_order.up hd (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact h.elim (fun h => h hi) (fun h => h (hi.up (nucleusIndex_dvd Q)
    (Fintype.card_pos_iff.mpr ⟨1⟩)))

theorem below_one_twenty (hn : ¬ IsAssociative Q)
    (h : Fintype.card Q < 120 ∨ nucleusIndex Q < 120) : Conclusion Q :=
  six_order_test hn (h.elim (fun e => Or.inr (fun p => e.not_ge p.ge))
    (fun e => Or.inl (fun p => e.not_ge p.ge)))

theorem finish_six
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ SixPair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := six_reduction hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
