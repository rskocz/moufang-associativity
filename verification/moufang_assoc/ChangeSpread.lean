import DenseReduction

/-! # Propagation of detectable discrepancies along masked edges -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

noncomputable def good (x y s : Q) :=
  Finset.univ.filter fun t => Assoc x y t ∧ Assoc x y (s*t)

@[simp] theorem mem_good : t ∈ good x y s ↔ Assoc x y t ∧ Assoc x y (s*t) := by
  simp [good]

theorem many_good (large : 2*Fintype.card Q < 3*cardSet (S_xy x y)) (s : Q) :
    Fintype.card Q < 3*(good x y s).card := by
  let A := Finset.univ.filter (fun t => Assoc x y t)
  let B := Finset.univ.filter (fun t => Assoc x y (s*t))
  have eq : A ∩ B = good x y s := by ext; simp [A,B]
  have sz : B.card = A.card := by
    apply Finset.card_equiv (L s)
    intro i; simp [A,B]
  have e := Finset.card_union_add_card_inter A B
  rw [eq,sz] at e
  have l := Finset.card_le_univ (A ∪ B)
  rw [cardSet_eq_card_filter] at large
  change 2*Fintype.card Q < 3*A.card at large
  omega

theorem Changed.not_good (hs : Assoc x y s) (d : Changed x y s z) : z ∉ good x y s := by
  rw [mem_good,← base_ok,← pair_ok hs]
  exact fun h => (d.place hs).elim h.1 h.2

theorem Changed.stable (hs : Assoc x y s) (ht : t ∈ good x y s) :
    Changed x y s (t⁻¹*z) ↔ Changed x y s z := by
  obtain ⟨ht,hst⟩ := mem_good.mp ht
  have hst' : Assoc x y (s*t⁻¹) := (pair_ok hs).mp (by
    rw [edge_cls,inv_inv]; exact not_not.mpr hst)
  exact ⟨fun d => by simpa using d.move hs (assoc_inv_right ht) hst',
    fun d => d.move hs ht hst⟩

variable {r : ℕ}
variable (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))

include hm deg big
theorem Changed.separate (hs : Assoc x y s) (d : Changed x y s z)
    (edge : Share ((r+1)/2) (cls x y z) (cls x y w)) : w ∉ good x y s := by
  intro hw
  have c := (Changed.stable hs hw).mpr d
  have hw' := assoc_inv_right (mem_good.mp hw).1
  have l := share_map _ _ (shift_inj (assoc_inv_right hw')) (fun i j => (edge_shift hw' i j).mpr) edge
  rw [shift_cls hw',shift_cls hw',inv_mul_self] at l
  have k := (c.count hm deg hs).2
  unfold Share at l
  rw [Finset.inter_comm] at l
  omega

theorem Changed.propagate (hs : Assoc x y s) (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    (d : Changed x y s z) (edge : Share ((r+1)/2) (cls x y z) (cls x y w)) :
    Changed x y s w := by
  by_contra n
  let A := good x y s
  let f := fun a t : Q => t⁻¹*a
  have inj (a) : Function.Injective (f a) := fun _ _ h =>
    (inversionPerm Q).injective (mul_right_cancel h)
  have one (a) {b} (h : b ∈ A.image (f a)) :
      Changed x y s b ↔ Changed x y s a := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact Changed.stable hs ht
  have uv : Disjoint (A.image (f z)) (A.image (f w)) := by
    rw [Finset.disjoint_left]
    exact fun _ a b => n ((one _ b).mp ((one _ a).mpr d))
  have dis : Disjoint A (A.image (f z) ∪ A.image (f w)) := by
    rw [Finset.disjoint_left]
    intro b hb h
    rcases Finset.mem_union.mp h with h|h
    · exact ((one _ h).mpr d).not_good hs hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    have ht' := assoc_inv_right (mem_good.mp ht).1
    have l := share_map _ _ (shift_inj (assoc_inv_right ht')) (fun i j => (edge_shift ht' i j).mpr) edge
    rw [shift_cls ht',shift_cls ht'] at l
    exact ((Changed.stable hs ht).mpr d).separate hm deg big hs l hb
  have size := Finset.card_le_univ (A ∪ (A.image (f z) ∪ A.image (f w)))
  rw [Finset.card_union_of_disjoint dis,Finset.card_union_of_disjoint uv,
    Finset.card_image_of_injective _ (inj z),Finset.card_image_of_injective _ (inj w)] at size
  have : Fintype.card Q < 3*A.card := many_good large s
  omega
end MoufangAssoc.Research
