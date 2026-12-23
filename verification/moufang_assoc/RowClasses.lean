import Support

/-! # Partition by identical rows of the multiplication table of a fixed set

Left translations by fixed elements permute these classes. A strict majority
makes that action transitive, so each class has the size of the stabilizer.
-/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] {x y : Q}

def row (x y u : Q) : Set Q := {t | Assoc x y (u*t)}

theorem row_left {s : Q} (hs : Assoc x y s) (u v : Q) :
    row x y (s*u) = row x y (s*v) ↔ row x y u = row x y v := by
  have eq (w t : Q) : t*s ∈ row x y (s*w) ↔ t ∈ row x y w := by
    change Assoc x y (s*w*(t*s)) ↔ Assoc x y (w*t)
    rw [MoufangLoop.moufang,assoc_sandwich_iff hs]
  constructor
  · intro e
    ext t
    rw [← eq u,← eq v,e]
  · intro e
    ext w
    obtain ⟨t,rfl⟩ := (R s).surjective w
    rw [R_apply,eq,eq,e]

theorem row_unit (x y a : Q) :
    row x y a = row x y 1 ↔ a ∈ fixedSetStabilizer x y := by
  have hi (t : Q) : Assoc x y t ↔ Assoc x y t⁻¹ :=
    ⟨assoc_inv_right,fun h => by simpa using assoc_inv_right h⟩
  constructor
  · intro e t
    have h : Assoc x y (a * (t*a)⁻¹) ↔ Assoc x y (1 * (t*a)⁻¹) :=
      Set.ext_iff.mp e _
    rw [MoufangLoop.one_mul,mul_inv_rev,mul_inv_cancel_left,← mul_inv_rev,← hi,← hi] at h
    exact h.symm
  · intro h
    ext t
    change Assoc x y (a*t) ↔ Assoc x y (1*t)
    simpa using stabilizer_inv_mul_iff (stabilizer_inv h) t

variable [Fintype Q]

theorem row_card (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) (z : Q) :
    cardSet {u | row x y u = row x y z} = cardSet (fixedSetStabilizer x y) := by
  classical
  have same (s : Q) (hs : Assoc x y s) (a : Q) :
      cardSet {u | row x y u = row x y (s*a)} =
        cardSet {u | row x y u = row x y a} := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    symm
    exact Finset.card_equiv (L s) (by
      intro v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq,L_apply,row_left hs])
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_mul_associating hm z
  have h := same b hb 1
  rw [MoufangLoop.mul_one] at h
  rw [same a ha,h]
  congr 1
  exact Set.ext (fun t => row_unit _ _ _)

theorem stabilized_dvd (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) (U : Set Q)
    (sat : ∀ u v : Q, row x y u = row x y v → v ∈ U → u ∈ U) :
    cardSet (fixedSetStabilizer x y) ∣ cardSet U := by
  classical
  rw [cardSet_eq_card_filter U]
  let V := Finset.univ.filter (· ∈ U)
  rw [Finset.card_eq_sum_card_image (row x y) V]
  apply Finset.dvd_sum
  intro r hr
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
  have h := row_card hm z
  rw [cardSet_eq_card_filter {u | row x y u = row x y z}] at h
  have e : V.filter (fun v => row x y v = row x y z) =
      Finset.univ.filter (· ∈ {u | row x y u = row x y z}) := by
    ext a
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and, Set.mem_ofPred_eq]
    exact ⟨And.right,fun eq => ⟨sat a z eq (Finset.mem_filter.mp hz).2,eq⟩⟩
  rw [e,h]

theorem stabilizer_dvd_order (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    cardSet (fixedSetStabilizer x y) ∣ Fintype.card Q := by
  classical
  simpa [cardSet_eq_card_filter] using
    stabilized_dvd hm Set.univ (fun _ _ _ _ => Set.mem_univ _)

theorem stabilizer_dvd_fail (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    cardSet (fixedSetStabilizer x y) ∣ cardSet (S_xy x y)ᶜ := by
  apply stabilized_dvd hm
  intro u v e h
  have eq : Assoc x y (u*1) ↔ Assoc x y (v*1) := Set.ext_iff.mp e _
  rw [MoufangLoop.mul_one,MoufangLoop.mul_one] at eq
  exact mt eq.mp h

theorem Obstruction.two_stabilizers (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ) (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    2 * cardSet (fixedSetStabilizer x y) ≤ cardSet (S_xy x y)ᶜ := by
  obtain ⟨r,hr⟩ := stabilizer_dvd_fail hm
  have h := obs.strict_stabilizer hp
  rw [hr] at h ⊢
  have hr' : 2 ≤ r := by
    by_contra! hh
    exact h.not_ge (by simpa using Nat.mul_le_mul_left (cardSet (fixedSetStabilizer x y)) (show r ≤ 1 by omega))
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hr'

end MoufangAssoc.Research
