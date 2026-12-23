import DetectShift

/-! # A bound on both overlaps, independent of degree -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] {x y a b s t z : Q}

variable [Fintype Q] {r : ℕ}

noncomputable def pullRows (A : Finset (Vertex x y)) :=
  Finset.univ.filter (fun i => cls x y i ∈ A)

@[simp] theorem mem_pullRows {A : Finset (Vertex x y)} :
    a ∈ pullRows A ↔ cls x y a ∈ A := by simp [pullRows]

theorem pull_count (hm : Fintype.card Q < 2*cardSet (S_xy x y)) (A : Finset (Vertex x y)) :
    (pullRows A).card = cardSet (fixedSetStabilizer x y) * A.card := by
  simpa only [pullRows,cardSet_eq_card_filter,Set.mem_ofPred_eq] using pulled_card hm A

theorem Changed.count (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r)
    (hs : Assoc x y s) (d : Changed x y s z) :
    let o := cls x y 1
    let q := Fintype.card (Vertex x y)
    let u := (nb o ∩ nb (cls x y s)).card
    let v := (nb o ∩ nb (cls x y z)).card
    q + 2*u ≤ 4*r ∧ q + u + 2*v ≤ 4*r := by
  intro o q u v
  let B := nb o ∪ nb (cls x y s)
  let A := Finset.univ \ B
  let C := nb (cls x y z) \ nb o
  have ok (t : Q) (e : t ∈ pullRows A) : Assoc x y t ∧ Assoc x y (s*t) := by
    have h := (Finset.mem_sdiff.mp (mem_pullRows.mp e)).2
    simp only [B,o,Finset.mem_union,mem_nb,not_or,base_ok,pair_ok hs] at h
    exact h
  have sub : (pullRows A).image (fun t => t⁻¹*z) ⊆ pullRows B := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ht,hst⟩ := ok t ht
    rw [mem_pullRows,Finset.mem_union,mem_nb,mem_nb]
    exact (d.move hs ht hst).place hs
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun t : Q => t⁻¹*z) from fun _ _ h => (inversionPerm Q).injective (mul_right_cancel h)),
    pull_count hm,pull_count hm] at size
  let f := fun t : Q => t⁻¹
  let g := fun t : Q => t⁻¹*s
  let D := (pullRows A).filter (fun t => f t ∈ pullRows C)
  have l : D.image f ⊆ pullRows C := Finset.image_subset_iff.mpr fun _ h =>
    (Finset.mem_filter.mp h).2
  have k : (pullRows A \ D).image g ⊆ pullRows C := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨ht,hst⟩ := ok t a
    have hp := (d.hit hs ht hst).resolve_left (fun h => b (Finset.mem_filter.mpr ⟨a,
      mem_pullRows.mpr (Finset.mem_sdiff.mpr ⟨(mem_nb _ _).mpr (edge_rev h),
        mt (mem_nb _ _).mp (base_ok.mpr (assoc_inv_right ht))⟩)⟩))
    have tg : Assoc x y (t⁻¹*s) := by simpa using assoc_inv_right (inverse_rows ht hst)
    exact mem_pullRows.mpr (Finset.mem_sdiff.mpr ⟨(mem_nb _ _).mpr (edge_rev hp),
      mt (mem_nb _ _).mp (base_ok.mpr tg)⟩)
  have ll := Finset.card_le_card l
  have kk := Finset.card_le_card k
  rw [Finset.card_image_of_injective _ (show Function.Injective f from (inversionPerm Q).injective)] at ll
  rw [Finset.card_image_of_injective _ (show Function.Injective g from
    fun _ _ h => (inversionPerm Q).injective (mul_right_cancel h)),
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at kk
  unfold D at ll
  have cap : (pullRows A).card ≤ (pullRows C).card + (pullRows C).card := by omega
  rw [pull_count hm,pull_count hm,← Nat.mul_add] at cap
  have pos : 0 < cardSet (fixedSetStabilizer x y) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  have n := Nat.le_of_mul_le_mul_left size pos
  have m := Nat.le_of_mul_le_mul_left cap pos
  have h1 : B.card + u = r + r := by
    unfold B u; rw [Finset.card_union_add_card_inter,deg,deg]
  have h2 : A.card + B.card = q := by
    unfold A q; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ B)
  have h3 : C.card + v = r := by
    unfold C v; rw [Finset.inter_comm,Finset.card_sdiff_add_card_inter,deg]
  omega
end MoufangAssoc.Research
