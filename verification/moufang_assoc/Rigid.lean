import Agreement

/-! # In the obstruction the stabilizer cannot contain every square -/
namespace MoufangAssoc.Research
variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

theorem agree_transfer {N : NormalSubloop Q} {u v : Q}
    (h : Relation.EqvGen (Agree N) u v) (p : Q → Q)
    (hp : ∀ a b, Agree N a b → Agree N (p a) (p b)) :
    Relation.EqvGen (Agree N) (p u) (p v) := by
  induction h with
  | rel u v h => exact .rel _ _ (hp u v h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

theorem agree_adjoint {N : NormalSubloop Q} (a : Q)
    (h : ∀ t : Q, Agree N 1 t → t ∈ H_x a)
    {u v : Q} (he : Relation.EqvGen (Agree N) u v) :
    Fmap a v = Fmap a u := by
  induction he with
  | rel u v hstep =>
    apply (Fmap_eq_iff_inv_mul_mem_H_x _ _ _).mpr
    apply h
    simpa using hstep.left u⁻¹
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ik.trans ih

theorem agree_group (N : NormalSubloop Q) :
    ∃ U : NormalSubloop Q, (∀ t, t ∈ U ↔ Relation.EqvGen (Agree N) 1 t) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Assoc x y z := by
  obtain ⟨U,hU⟩ := normal_of_relation (Relation.EqvGen (Agree N))
    (fun _ => .refl _) (fun h => .symm _ _ h) (fun h k => .trans _ _ _ h k)
    (fun a _ _ h => agree_transfer h (a * ·) (fun _ _ g => g.left _))
    (fun a _ _ h => agree_transfer h (· * a) (fun _ _ g => g.right _))
  have extH (a : Q) (small : ∀ t : Q, Agree N 1 t → t ∈ H_x a) :
      ∀ u ∈ U, u ∈ H_x a := by
    intro u hu
    have e := agree_adjoint a small ((hU _).mp hu)
    simpa using (Fmap_eq_iff_inv_mul_mem_H_x _ _ _).mp e
  have per (a : Q) (ha : Agree N 1 a) : ∀ u ∈ U, u ∈ H_x a :=
    extH a (fun _ hc => ha.adjoint hc)
  refine ⟨U,hU,?_⟩
  intro a ha b hb c _
  exact extH a (fun t ht z => assoc_swap12 (per t ht a ha z)) b hb c

theorem Obstruction.rigid (obs : Obstruction Q) {N : NormalSubloop Q} {u v : Q}
    (h : Agree N u v) : u = v := by
  obtain ⟨U,hU,hu⟩ := agree_group N
  have hm : u⁻¹*v ∈ U := (hU _).mpr (.rel _ _ (by simpa using h.left u⁻¹))
  rw [obs.no_group U hu,NormalSubloop.mem_bot] at hm
  exact mul_left_cancel (x := u⁻¹) (by rw [inv_mul_self,hm])

theorem Obstruction.square_outside (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    ∃ s : Q, s*s ∉ fixedSetStabilizer x y := by
  by_contra! sq
  obtain ⟨N,hN⟩ := normal_of_squares (fixedSetStabilizer x y) stabilizer_one
    (fun h => stabilizer_inv h) (fun h g => stabilizer_mul h g) sq
  let π := LoopQuotient.mk N
  have kills (k : Q) (hk : k ∈ fixedSetStabilizer x y) : π k = 1 :=
    (LoopQuotient.mk_eq_one_iff N).mpr (show k ∈ N.carrier by rw [hN]; exact hk)
  have px := kills x (fun w => mem_S_xy_mul_H_x_iff y w (H_x_self_mem x))
  have py := kills y (fun w => assoc_mul_right_self_iff x y w)
  have pi (t : Q) : (π t)⁻¹ = π t :=
    mul_left_cancel (x := π t) (by rw [mul_inv_self]; exact (kills _ (sq t)).symm)
  have comm (u v : Q) : π u * π v = π v * π u := by
    have he := pi (u*v)
    change (π u * π v)⁻¹ = π u * π v at he
    rw [mul_inv_rev,pi,pi] at he
    exact he.symm
  have sat : Saturated N (S_xy x y) := by
    intro u hu v hev
    have e : v*u⁻¹ ∈ N.carrier := (LoopQuotient.mk_eq_iff N).mp hev
    rw [hN] at e
    have h := (stabilizer_inv_mul_iff (stabilizer_inv e) u).mpr hu
    change Assoc x y v
    simpa only [inv_inv,inv_mul_cancel_right] using h
  have same (u t : Q) : π (reflAt u t) = π t := by
    change (π u * (π t)⁻¹) * π u = π t
    rw [pi,comm u t]
    simpa only [pi] using MoufangLoop.mul_inv_cancel_right (π t) (π u)
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro u
  apply (assoc_iff_Fmap_fix x y u).mpr
  symm
  refine obs.rigid (N := N) ⟨?_,S_xy x y,sat,hm,?_⟩
  · change π u = (π x * π y)⁻¹ * (π x * (π y * π u))
    rw [px,py]
    simp
  · intro t ht
    have h := inner_symmetry x y u t
    have he := (assoc_iff_Fmap_fix x y _).mp (show Assoc x y (reflAt u t) from
      sat t ht _ (same u t))
    rw [he,(assoc_iff_Fmap_fix x y t).mp ht] at h
    exact h

end MoufangAssoc.Research
