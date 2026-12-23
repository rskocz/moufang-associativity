import Motion

/-! # The minimum movement of a reflection symmetry -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

open Classical in
noncomputable def reflDist (a b : Q) : ℕ :=
  ∑ t : Q, if reflAt a t = reflAt b t then 0 else 1

theorem reflDist_preserved (p : Equiv.Perm Q) (hp : Symmetry p) (a b : Q) :
    reflDist (p a) (p b) = reflDist a b := by
  classical
  symm
  unfold reflDist
  refine Fintype.sum_equiv p _ _ (fun t => ?_)
  rw [← hp,← hp]
  simp

theorem swing_dist (a : Q) : reflDist 1 a = swing a := by
  classical
  unfold reflDist swing moveDist
  refine Fintype.sum_equiv (inversionPerm Q) _ _ (fun t => ?_)
  simp [inversionPerm,reflAt,flexible,eq_comm]

def Step (u v : Q) : Prop := 4 * reflDist u v < Fintype.card Q

theorem step_transfer {u v : Q} (h : Relation.EqvGen Step u v)
    (p : Equiv.Perm Q) (hp : Symmetry p) : Relation.EqvGen Step (p u) (p v) := by
  induction h with
  | rel u v h =>
    exact .rel _ _ (by unfold Step; rwa [reflDist_preserved _ hp])
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

theorem step_swing {u v : Q} (h : Step u v) :
    4 * swing (u⁻¹*v) < Fintype.card Q := by
  have eq := reflDist_preserved _ (left_symmetry u⁻¹) u v
  rw [L_apply,L_apply,inv_mul_self,swing_dist] at eq
  rwa [eq]

theorem step_adjoint (a : Q)
    (h : ∀ t : Q, 4 * swing t < Fintype.card Q → t ∈ H_x a)
    {u v : Q} (he : Relation.EqvGen Step u v) :
    Fmap a v = Fmap a u := by
  induction he with
  | rel u v hstep => exact (Fmap_eq_iff_inv_mul_mem_H_x _ _ _).mpr (h _ (step_swing hstep))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ik.trans ih

theorem step_group :
    ∃ N : NormalSubloop Q, (∀ t, t ∈ N ↔ Relation.EqvGen Step 1 t) ∧
      ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, Assoc x y z := by
  obtain ⟨N,hN⟩ := normal_of_relation (Relation.EqvGen (Step (Q := Q)))
    (fun _ => .refl _) (fun h => .symm _ _ h) (fun h k => .trans _ _ _ h k)
    (fun a _ _ h => step_transfer h (L a) (left_symmetry _))
    (fun a _ _ h => step_transfer h (R a) (right_symmetry _))
  have extH (a : Q) (small : ∀ t : Q, 4 * swing t < Fintype.card Q → t ∈ H_x a) :
      ∀ u ∈ N, u ∈ H_x a := by
    intro u hu
    have e := step_adjoint a small ((hN _).mp hu)
    simpa using (Fmap_eq_iff_inv_mul_mem_H_x _ _ _).mp e
  have per (a : Q) (ha : 4 * swing a < Fintype.card Q) : ∀ u ∈ N, u ∈ H_x a := by
    apply extH
    intro c hc b
    apply assoc_swap23
    by_contra he
    have := swing_pair he
    omega
  refine ⟨N,hN,?_⟩
  intro a ha b hb c _
  exact extH a (fun t ht z => assoc_swap12 (per t ht a ha z)) b hb c

theorem Obstruction.min_swing (obs : Obstruction Q) {a : Q} (ha : a ≠ 1) :
    Fintype.card Q ≤ 4 * swing a := by
  by_contra! h
  obtain ⟨N,hN,hgN⟩ := step_group (Q := Q)
  have hm : a ∈ N := (hN a).mpr (.rel _ _ (by unfold Step; rwa [swing_dist]))
  rw [obs.no_group N hgN,NormalSubloop.mem_bot] at hm
  exact ha hm

theorem Obstruction.min_move (obs : Obstruction Q) (g : Equiv.Perm Q)
    (hg : Symmetry g) (hne : g ≠ 1) : Fintype.card Q ≤ 8 * moveDist g 1 := by
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬ ∀ u, g u = u from fun h => hne (Equiv.ext h))
  let p := L u⁻¹
  have hp : Symmetry p := left_symmetry _
  have e : (p*g*p⁻¹) 1 = u⁻¹*g u := by simp [p]; rfl
  have m := swing_le_move ((hp.mul hg).mul hp.inv)
  rw [e,dist_conj] at m
  have h := obs.min_swing (a := u⁻¹*g u)
    (fun q => hu (mul_left_cancel (x := u⁻¹) (by rw [q,inv_mul_self])))
  omega

theorem Obstruction.seven_eighths (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ) : Fintype.card Q ≤ 8 * cardSet (S_xy x y)ᶜ := by
  rw [← dist_inner]
  apply obs.min_move _ (inner_symmetry x y)
  intro h
  exact hp (Set.eq_univ_iff_forall.mpr fun t =>
    (assoc_iff_Fmap_fix _ _ _).mpr (by rw [h]; rfl))

end MoufangAssoc.Research
