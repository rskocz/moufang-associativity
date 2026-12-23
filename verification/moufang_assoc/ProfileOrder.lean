import ProfileBound

/-! # The order consequences of the full block and singleton constraints -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

def FitsProfile (q r : ℕ) : Prop :=
  3*r < q ∧ q+2 ≤ 4*r ∧ ∃ n b : ℕ, q = 2^n*b ∧ 4 ≤ b ∧
     2*2^n + b ≤ r+3 ∧ 2^n + b ≤ r+1

theorem FitsProfile.bounds {q r : ℕ} (h : FitsProfile q r) : 21 ≤ r ∧ 64 ≤ q ∧ 4 ∣ q := by
  obtain ⟨lo,_,_,_,size,pos,cap,occ⟩ := h
  exact stronger_arithmetic lo size pos cap occ

structure ProfilePair (x y : Q) : Prop extends DensePair x y where
  shape : ∃ r : ℕ, (∀ i : Vertex x y, (nb i).card = r) ∧ 21 ≤ r ∧
    FitsProfile (Fintype.card (Vertex x y)) r
  labels : ∃ B : BinaryBlocks x y, ∃ c : LoopQuotient B.N, B.part c ⊆ nb (cls x y 1) ∧
    (∀ i j, B.lab i = B.lab j ↔ Block i j) ∧ ∃ h : LoopQuotient B.N,
      ∀ d, B.profile d = 1 → B.part (h*d) ⊆ nb (cls x y 1)

theorem Obstruction.profile_pair (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    ProfilePair x y := by
  have P := obs.dense_pair ep
  obtain ⟨r,deg,_,lo,up,_⟩ := P.overlap
  have h : FitsProfile (Fintype.card (Vertex x y)) r := ⟨lo,up,P.profile_bound obs deg lo⟩
  refine ⟨P,⟨r,deg,h.bounds.1,h⟩,?_⟩
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by have := ep.large; omega
  obtain ⟨B,e⟩ := binary_quotient hm
  obtain ⟨a,b,D⟩ := P.ambiguous
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.spots.card from lt_of_lt_of_le (by decide) (D.two deg))
  refine ⟨B,B.lab i,?_,e,B.lab (cls x y a),fun _ => B.single_forces_full hm deg lo D e ep.large⟩
  intro j hj
  exact D.total_failure hm deg lo ep.large hi ((e i j).mp (Finset.mem_filter.mp hj).2.symm)

def ProfileOrder (m : ℕ) : Prop :=
  SixOrder m ∧ ∃ k q r : ℕ, 6 ≤ k ∧ ¬ Nat.Prime k ∧ FitsProfile q r ∧ m = k*q

theorem ProfileOrder.ge {m : ℕ} (h : ProfileOrder m) : 384 ≤ m := by
  obtain ⟨_,_,_,_,hk,_,shape,rfl⟩ := h
  exact Nat.mul_le_mul hk shape.bounds.2.1

theorem ProfileOrder.four {m : ℕ} (h : ProfileOrder m) : 4 ∣ m := by
  obtain ⟨_,k,_,_,_,_,shape,rfl⟩ := h
  exact dvd_mul_of_dvd_right shape.bounds.2.2 k

theorem ProfileOrder.up {m n : ℕ} (h : ProfileOrder m) (dv : m ∣ n) (hn : 0 < n) :
    ProfileOrder n := by
  refine ⟨h.1.up dv hn,?_⟩
  obtain ⟨k,q,r,hk,nk,p,e⟩ := h.2
  obtain ⟨b,rfl⟩ := dv
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  refine ⟨k*b,q,r,hk.trans (Nat.le_mul_of_pos_right k hb),?_,p,by rw [e,Nat.mul_right_comm]⟩
  intro pr
  have he := (pr.dvd_iff_eq (show k ≠ 1 by omega)).mp (dvd_mul_right k b)
  exact nk (he ▸ pr)

theorem Obstruction.profile_order (obs : Obstruction Q) : ProfileOrder (Fintype.card Q) := by
  obtain ⟨x,y,ep⟩ := obs.exceptional
  obtain ⟨r,_,_,shape⟩ := (obs.profile_pair ep).shape
  obtain ⟨k,q,_,hk,lo,card,_,_,_,_,_,_,v,_⟩ := obs.six_classes ep
  rw [v] at shape
  exact ⟨obs.six_order,k,q,r,lo,by rw [hk]; exact stabilizer_composite ep.proper,shape,card⟩

theorem profile_reduction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      384 ≤ Fintype.card R ∧ ∃ x y : R, ProfilePair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs,dv,_,a,b,hp⟩ := dense_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  exact ⟨R,l,f,π,hm,hs,obs,dv,obs.profile_order.ge,a,b,obs.profile_pair hp.toExceptionalPair⟩

theorem profile_order_test (hn : ¬ IsAssociative Q)
    (h : ¬ ProfileOrder (nucleusIndex Q) ∨ ¬ ProfileOrder (Fintype.card Q)) :
    Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs,hd,_⟩ := profile_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  have hi := obs.profile_order.up hd (Fintype.card_pos_iff.mpr ⟨1⟩)
  exact h.elim (fun h => h hi) (fun h => h (hi.up (nucleusIndex_dvd Q)
    (Fintype.card_pos_iff.mpr ⟨1⟩)))

theorem below_384 (hn : ¬ IsAssociative Q)
    (h : Fintype.card Q < 384 ∨ nucleusIndex Q < 384) : Conclusion Q :=
  profile_order_test hn (h.elim (fun e => Or.inr (fun p => e.not_ge p.ge))
    (fun e => Or.inl (fun p => e.not_ge p.ge)))

theorem outside_four (hn : ¬ IsAssociative Q)
    (h : ¬ 4 ∣ Fintype.card Q ∨ ¬ 4 ∣ nucleusIndex Q) : Conclusion Q :=
  profile_order_test hn (h.elim (fun e => Or.inr (fun p => e p.four))
    (fun e => Or.inl (fun p => e p.four)))

theorem finish_profile
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ ProfilePair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := profile_reduction hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
