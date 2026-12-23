import AllDegrees

/-! # A product-free subset associated with each distinguishing column -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z : Q}

noncomputable def choices (x y z : Q) :=
  Finset.univ.filter (fun t => Assoc x y t ∧ Assoc x y (t⁻¹*z))

@[simp] theorem mem_choices : t ∈ choices x y z ↔ Assoc x y t ∧ Assoc x y (t⁻¹*z) := by
  simp [choices]

theorem many_choices (large : 2*Fintype.card Q < 3*cardSet (S_xy x y)) (z : Q) :
    Fintype.card Q < 3*(choices x y z).card := by
  let A := Finset.univ.filter (fun t => Assoc x y t)
  let B := Finset.univ.filter (fun t => Assoc x y (t⁻¹*z))
  have eq : A ∩ B = choices x y z := by ext; simp [A,B]
  have sz : B.card = A.card := by
    apply Finset.card_equiv (R z * inversionPerm Q)
    intro i; simp [A,B,inversionPerm]
  have e := Finset.card_union_add_card_inter A B
  rw [eq,sz] at e
  have l := Finset.card_le_univ (A ∪ B)
  rw [cardSet_eq_card_filter] at large
  change 2*Fintype.card Q < 3*A.card at large
  omega

theorem SplitRows.free (D : SplitRows x y a b) (h : cls x y z ∈ D.spots)
    (p : s ∈ choices x y z) (q : t ∈ choices x y z) : s*t ∉ choices x y z := by
  intro e
  obtain ⟨hs,k⟩ := mem_choices.mp p
  obtain ⟨ht,l⟩ := mem_choices.mp q
  obtain ⟨hst,j⟩ := mem_choices.mp e
  have d : Detect x y a b z := (delta_test _ _ _).mp h
  have m := changed_free hs D.same d k hst j
  rw [MoufangLoop.inv_mul_cancel_left] at m
  exact m ht l

/-- High overlap forces right multiplication to respect row equality. -/
theorem respects_right {r : ℕ} (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (hs : Assoc x y s)
    (high : 4*r < Fintype.card (Vertex x y) + 2*(nb (cls x y 1) ∩ nb (cls x y s)).card)
    (same : cls x y a = cls x y b) : cls x y (a*s) = cls x y (b*s) := by
  apply edge_pattern_eq
  intro z
  obtain ⟨t,rfl⟩ := cls_onto _ _ z
  rw [edge_swap,edge_swap _ (cls x y (b*s))]
  by_contra e
  have d : Changed x y s⁻¹ t := ⟨a*s,b*s,by
    rw [MoufangLoop.mul_inv_cancel_right,MoufangLoop.mul_inv_cancel_right,same],e⟩
  have k := (d.count hm deg (assoc_inv_right hs)).1
  rw [overlap_inv_eq hs] at k
  omega

theorem dense_reduction (hn : ¬ IsAssociative Q) (fail : ¬ Conclusion Q) :
    ∃ (R : Type u) (_ : MoufangLoop R) (_ : Fintype R) (π : Q → R),
      (∀ a b, π (a*b) = π a * π b) ∧ Function.Surjective π ∧
      Obstruction R ∧ Fintype.card R ∣ nucleusIndex Q ∧
      120 ≤ Fintype.card R ∧ ∃ x y : R, DensePair x y := by
  obtain ⟨R,l,f,π,hm,hs,obs,dv,lo,a,b,hp⟩ := six_reduction hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  exact ⟨R,l,f,π,hm,hs,obs,dv,lo,a,b,obs.dense_pair hp.toExceptionalPair⟩

theorem finish_dense
    (elim : ∀ (R : Type u) [MoufangLoop R] [Fintype R], Obstruction R →
      ∀ x y : R, ¬ DensePair x y)
    (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,_,_,_,obs,_,_,x,y,ep⟩ := dense_reduction hn fail
  exact elim R obs x y ep

end MoufangAssoc.Research
