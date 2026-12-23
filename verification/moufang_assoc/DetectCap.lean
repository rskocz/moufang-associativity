import DetectCount
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] {x y a b s t z : Q}

theorem changed_free (hs : Assoc x y s) (e : cls x y a⁻¹ = cls x y b⁻¹)
    (h : Detect x y a b z) (ok : Assoc x y (s⁻¹*z)) (ht : Assoc x y t)
    (kt : Assoc x y (t⁻¹*z)) (hst : Assoc x y (s⁻¹*t)) : ¬ Assoc x y ((s⁻¹*t)⁻¹*z) := by
  have d := detect_changed hs e h ok
  have st : Assoc x y (s*t) := by simpa using inverse_rows ht hst
  have l := d.hit hs ht st
  have p := (pair_ok (assoc_inv_right ht)).mpr kt
  intro c
  have q := (pair_ok (assoc_inv_right hst)).mpr c
  rw [mul_inv_rev,inv_inv] at q
  exact l.elim p q

variable [Fintype Q] {r : ℕ}
variable (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))

theorem overlap_inv_eq (hs : Assoc x y s) :
    (nb (cls x y 1) ∩ nb (cls x y s⁻¹)).card =
    (nb (cls x y 1) ∩ nb (cls x y s)).card := by
  let p := Equiv.ofBijective (shift x y s⁻¹) (Finite.injective_iff_bijective.mp
    (shift_inj (assoc_inv_right hs)))
  apply Finset.card_equiv p
  intro j
  have c := edge_shift hs (cls x y 1) j
  have b := edge_shift hs (cls x y s⁻¹) j
  rw [shift_cls hs,MoufangLoop.mul_one] at c
  rw [shift_cls hs,mul_inv_self] at b
  simp only [Finset.mem_inter,mem_nb]
  exact ⟨fun h => ⟨b.mpr h.2,c.mpr h.1⟩,fun h => ⟨c.mp h.2,b.mp h.1⟩⟩

include hm deg in
theorem detect_cap (hs : Assoc x y s) (e : cls x y a⁻¹ = cls x y b⁻¹)
    (h : Detect x y a b z) (ok : Assoc x y (s*z)) :
    let o := cls x y 1
    let q := Fintype.card (Vertex x y)
    let u := (nb o ∩ nb (cls x y s)).card
    let v := (nb o ∩ nb (cls x y z)).card
    q + 2*u ≤ 4*r ∧ q + u + 2*v ≤ 4*r := by
  have d := detect_changed (assoc_inv_right hs) e h (by simpa)
  have l := d.count hm deg (assoc_inv_right hs)
  dsimp only at l ⊢
  rwa [overlap_inv_eq hs] at l

omit [Fintype Q] in
theorem detect_place (e : cls x y a⁻¹ = cls x y b⁻¹) (h : Detect x y a b z) :
    Edge (cls x y 1) (cls x y z) := by
  by_contra p
  exact (detect_inv (base_ok.mp p)).mpr h (by rw [e])

include hm deg in
theorem detect_light (e : cls x y a⁻¹ = cls x y b⁻¹) (h : Detect x y a b z) :
    Fintype.card (Vertex x y) + 2*(nb (cls x y 1) ∩ nb (cls x y z)).card ≤ 4*r := by
  obtain ⟨s,t,hs,ht,hst⟩ := exists_mul_associating hm z
  have p := (detect_cap hm deg (assoc_inv_right hs) e h (by
    rw [← hst,MoufangLoop.inv_mul_cancel_left]; exact ht)).2
  omega

include hm deg big in
theorem detect_heavy {i : Vertex x y} (hi : i ∉ nb (cls x y 1))
    (high : r ≤ 2*(nb (cls x y 1) ∩ nb i).card)
    (e : cls x y a⁻¹ = cls x y b⁻¹) (h : Detect x y a b z) : cls x y z ∈ nb i := by
  obtain ⟨s,rfl⟩ := cls_onto _ _ i
  rw [mem_nb] at hi ⊢
  by_contra n
  have hs := base_ok.mp hi
  have p := (detect_cap hm deg hs e h ((pair_ok hs).mp n)).1
  omega

theorem Obstruction.ambiguity (obs : Obstruction Q)
    (hp : S_xy x y ≠ Set.univ) (major : Fintype.card Q < 2*cardSet (S_xy x y)) :
    ∃ a b, cls x y a⁻¹ = cls x y b⁻¹ ∧ cls x y a ≠ cls x y b := by
  by_contra! no
  obtain ⟨N,hN⟩ := normal_of_inverse_classes major (fun i j e =>
    no _ _ (by simpa using e : cls x y i⁻¹⁻¹ = cls x y j⁻¹⁻¹))
  exact obs.not_normal hp major N hN
end MoufangAssoc.Research
