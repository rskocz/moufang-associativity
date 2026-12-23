import ChangeHalf

/-! # At least a quarter of the loop lies in blocks of total failure -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y)

def entire (z : Q) : Prop :=
  ∀ w, LoopQuotient.mk B.N w = LoopQuotient.mk B.N z → ¬ Assoc x y w

noncomputable def fullLoss := Finset.univ.filter B.entire

@[simp] theorem mem_fullLoss : z ∈ B.fullLoss ↔ B.entire z := by
  simp [fullLoss]

end BinaryBlocks

variable {r : ℕ}
variable (B : BinaryBlocks x y)
    (path : ∀ i j, B.lab i = B.lab j ↔ Block i j)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))
    (hs : Assoc x y s)

include path large deg big hs

/-- If a changed column has a success in its block, take this success as
representative. Inverting the two rows and shifting by s⁻¹ produces split
rows detecting the translated column. Its whole block therefore fails. -/
theorem Changed.cover (h : Changed x y s z) :
    B.entire z ∨ B.entire (s*z) := by
  by_cases all : B.entire z
  · exact Or.inl all
  right
  unfold BinaryBlocks.entire at all
  push Not at all
  obtain ⟨w,p,hw⟩ := all
  have hw' : Changed x y s w := h.block (by omega) deg big hs large
    ((path _ _).mp (by rw [B.project,B.project,p]))
  obtain ⟨a,b,same,det⟩ := hw'
  have e := (detect_left (assoc_inv_right hs)).mpr ((detect_inv hw).mpr det)
  rw [inv_inv,← mul_inv_rev,← mul_inv_rev] at e
  let D : SplitRows x y (a*s)⁻¹ (b*s)⁻¹ :=
    ⟨by rw [inv_inv,inv_inv]; exact same,fun eq => e (by rw [eq])⟩
  have m : cls x y (s*w) ∈ D.spots := (delta_test _ _ _).mpr e
  intro v ev hv
  have k : cls x y v ∈ nb (cls x y 1) :=
    D.total_failure (by omega) deg big large m ((path _ _).mp (by
      rw [B.project,B.project,ev,LoopQuotient.mk_mul,LoopQuotient.mk_mul,p]))
  exact (base_ok.mpr hv) ((mem_nb _ _).mp k)

theorem Changed.full_quarter (h : Changed x y s z) :
    Fintype.card Q ≤ 4 * B.fullLoss.card := by
  have sub : changes x y s ⊆ B.fullLoss ∪ B.fullLoss.image (L s).symm := by
    intro w hw
    rcases (mem_changes.mp hw).cover B path large deg big hs with e|e
    · exact Finset.mem_union_left _ (B.mem_fullLoss.mpr e)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s*w,B.mem_fullLoss.mpr e,(L s).symm_apply_apply w⟩)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ ((L s).symm).injective] at size
  have := h.half B path large deg big hs
  omega
end MoufangAssoc.Research
