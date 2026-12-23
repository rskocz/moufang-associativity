import Fibre

/-! # Counting points moved by a permutation -/
namespace MoufangAssoc.Research
variable {Q : Type*} [Fintype Q]

open Classical in
noncomputable def moveDist (f g : Equiv.Perm Q) : ℕ :=
  ∑ t : Q, if f t = g t then 0 else 1

theorem dist_sym (f g : Equiv.Perm Q) : moveDist f g = moveDist g f := by
  classical
  unfold moveDist
  apply Finset.sum_congr rfl
  intro t _
  simp [eq_comm]

theorem dist_tri (f g h : Equiv.Perm Q) :
    moveDist f h ≤ moveDist f g + moveDist g h := by
  classical
  unfold moveDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs <;> first | omega | grind

theorem dist_L (f g h : Equiv.Perm Q) :
    moveDist (f*g) (f*h) = moveDist g h := by
  classical
  simp [moveDist,Equiv.Perm.mul_apply]

theorem dist_R (f g h : Equiv.Perm Q) :
    moveDist (f*h) (g*h) = moveDist f g := by
  classical
  unfold moveDist
  exact Fintype.sum_equiv h _ _ (fun t => rfl)

theorem dist_mul (a b c d : Equiv.Perm Q) :
    moveDist (a*b) (c*d) ≤ moveDist a c + moveDist b d := by
  have h := dist_tri (a*b) (c*b) (c*d)
  rwa [dist_R,dist_L] at h

theorem dist_conj (p g : Equiv.Perm Q) :
    moveDist (p*g*p⁻¹) 1 = moveDist g 1 := by
  have e := dist_R (p*g) (p*1) p⁻¹
  rw [dist_L] at e
  simpa using e

variable [MoufangLoop Q]

theorem dist_inner (x y : Q) :
    moveDist (Fmap x y) 1 = cardSet (S_xy x y)ᶜ := by
  classical
  rw [cardSet_eq_card_filter]
  unfold moveDist
  simp only [Equiv.Perm.one_apply,← assoc_iff_Fmap_fix,S_xy,Set.mem_compl_iff,
    Set.mem_ofPred_eq,← ite_not (Assoc x y _),← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one]

noncomputable def swing (a : Q) : ℕ := moveDist (L a * R a) 1

theorem swing_le_move {g : Equiv.Perm Q} (hg : Symmetry g) :
    swing (g 1) ≤ 2 * moveDist g 1 := by
  classical
  have e : (∑ t : Q, if g t⁻¹ = t⁻¹ then 0 else 1) = moveDist g 1 :=
    Fintype.sum_equiv (inversionPerm Q) _ _ (fun _ => rfl)
  rw [two_mul,← e]
  conv_rhs => lhs; rw [e]
  unfold swing moveDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [Equiv.Perm.one_apply,Equiv.Perm.mul_apply,L_apply,R_apply,← flexible]
  by_cases h : g t = t
  · by_cases hi : g t⁻¹ = t⁻¹
    · simp [reflect_move hg h hi]
    · simp [hi]; split <;> omega
  · simp [h]; split_ifs <;> omega

theorem swing_pair {a b c : Q} (bad : ¬ Assoc a b c) :
    Fintype.card Q ≤ 2 * (swing a + swing c) := by
  classical
  let p := (R c)⁻¹ * L b * (R a)⁻¹
  have full : moveDist (L (a*b*c)) (L (a*(b*c))) = Fintype.card Q := by
    have h (t : Q) : (a*b*c)*t ≠ (a*(b*c))*t := fun e => bad (mul_right_cancel e)
    simp [moveDist,h]
  have l : moveDist (L (a*b*c)) p ≤ swing a + swing c := by
    rw [L_mul_eq_Rinv_L_P (a*b) c, L_mul_eq_P_L_Rinv a b, mul_assoc _ (L c)]
    have e := dist_mul ((R c)⁻¹ * (L a * R a * L b * (R a)⁻¹))
      (L c * R c) p 1
    unfold p at *
    rw [mul_one,mul_assoc (R c)⁻¹ (L b),dist_L,dist_R] at e
    have q := dist_R (L a * R a) 1 (L b)
    rw [one_mul] at q
    rw [q] at e
    exact e
  have r : moveDist (L (a*(b*c))) p ≤ swing a + swing c := by
    rw [L_mul_eq_P_L_Rinv a (b*c),L_mul_eq_Rinv_L_P b c]
    unfold p
    rw [dist_R]
    have e := dist_mul (L a * R a) ((R c)⁻¹ * L b * (L c * R c))
      1 ((R c)⁻¹ * L b)
    rw [one_mul] at e
    rw [mul_assoc ((R c)⁻¹ * L b) (L c)]
    have q := dist_L ((R c)⁻¹ * L b) (L c * R c) 1
    rw [mul_one] at q
    rw [q] at e
    exact e
  have tr := dist_tri (L (a*b*c)) p (L (a*(b*c)))
  rw [full,dist_sym p] at tr
  omega

end MoufangAssoc.Research
