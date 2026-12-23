import FibreEighth

/-! # A nonempty set of changed columns occupies at least half the loop -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}


noncomputable def changes (x y s : Q) :=
  Finset.univ.filter (Changed x y s)

@[simp] theorem mem_changes : z ∈ changes x y s ↔ Changed x y s z := by
  simp [changes]

theorem Changed.forward (hs : Assoc x y s) (h : Changed x y s z) (e : t ∈ good x y s) :
    Changed x y s (t*z) :=
  (Changed.stable hs e).mp (by simpa using h)

/-- If there is a change, every unchanged element is the product of two
elements good for s. Otherwise three disjoint sets each occupy over a third. -/
theorem Changed.factor (hs : Assoc x y s)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    (h : Changed x y s z) (n : ¬ Changed x y s w) :
    ∃ t ∈ good x y s, ∃ u ∈ good x y s, w = t*u := by
  let A := good x y s
  let f := fun a t : Q => t⁻¹*a
  have inj (a) : Function.Injective (f a) := fun _ _ e =>
    (inversionPerm Q).injective (mul_right_cancel e)
  have same (a) {b} (e : b ∈ A.image (f a)) :
      Changed x y s b ↔ Changed x y s a := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp e
    exact Changed.stable hs ht
  have sep : Disjoint (A.image (f z)) (A.image (f w)) := by
    rw [Finset.disjoint_left]
    exact fun _ a b => n ((same _ b).mp ((same _ a).mpr h))
  have hit : ¬ Disjoint A (A.image (f w)) := by
    intro dis
    have cover : Disjoint A (A.image (f z) ∪ A.image (f w)) := by
      rw [Finset.disjoint_left]
      intro b hb m
      rcases Finset.mem_union.mp m with e|e
      · exact ((same _ e).mpr h).not_good hs hb
      · exact Finset.disjoint_left.mp dis hb e
    have size := Finset.card_le_univ (A ∪ (A.image (f z) ∪ A.image (f w)))
    rw [Finset.card_union_of_disjoint cover,Finset.card_union_of_disjoint sep,
      Finset.card_image_of_injective _ (inj z),Finset.card_image_of_injective _ (inj w)] at size
    have : Fintype.card Q < 3*A.card := many_good large s
    omega
  obtain ⟨u,hu,k⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp k
  exact ⟨t,ht,_,hu,(mul_inv_cancel_left _ _).symm⟩

variable {r : ℕ}
variable (B : BinaryBlocks x y)
    (path : ∀ i j, B.lab i = B.lab j ↔ Block i j)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))
    (hs : Assoc x y s)

include path large deg big hs

theorem Changed.translate (h : Changed x y s z) (n : ¬ Changed x y s w) :
    Changed x y s (w*z) := by
  obtain ⟨t,ht,u,hu,rfl⟩ := h.factor hs large n
  have d := (h.forward hs hu).forward hs ht
  refine d.block (by omega) deg big hs large ((path _ _).mp ?_)
  rw [B.project,B.project,LoopQuotient.mk_mul,LoopQuotient.mk_mul,
      LoopQuotient.mk_mul,LoopQuotient.mk_mul,B.assoc]

theorem Changed.half (h : Changed x y s z) :
    Fintype.card Q ≤ 2*(changes x y s).card := by
  let D := changes x y s
  have sub : (Finset.univ \ D).image (· * z) ⊆ D := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    exact mem_changes.mpr (h.translate B path large deg big hs
      (mt mem_changes.mpr (Finset.mem_sdiff.mp hw).2))
  have l := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h),
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at l
  change Fintype.card Q ≤ 2*D.card
  omega

end MoufangAssoc.Research
