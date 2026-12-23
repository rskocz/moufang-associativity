import FibreSeparation

/-! # A proper fixed set misses at least an eighth of every binary fibre -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) {c d : LoopQuotient B.N}

noncomputable def losses (d : LoopQuotient B.N) :=
  (B.cell d).filter fun z => ¬ Assoc x y z

@[simp] theorem mem_losses : z ∈ B.losses d ↔ LoopQuotient.mk B.N z = d ∧ ¬ Assoc x y z := by
  simp [losses]

theorem inner_cost (a : Q) (c : LoopQuotient B.N) :
    (B.discord c a (Fmap x y a)).card ≤ 2*(B.losses c).card := by
  let E := (B.cell c).filter (fun z => ¬ Assoc x y (reflAt a z))
  have le : E.card ≤ (B.losses c).card := by
    have inj : Function.Injective (reflAt a) :=
      (R a * L a * inversionPerm Q).injective
    apply Finset.card_le_card_of_injOn (reflAt a) _ inj.injOn
    intro z hz
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hz
    exact B.mem_losses.mpr ⟨(B.refl_same a z).trans (B.mem_cell.mp p),q⟩
  have sub : B.discord c a (Fmap x y a) ⊆ B.losses c ∪ E := by
    intro z hz
    obtain ⟨p,q⟩ := B.mem_discord.mp hz
    by_cases k : Assoc x y z
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨B.mem_cell.mpr p,?_⟩)
      intro h
      have e := inner_symmetry x y a z
      rw [(assoc_iff_Fmap_fix _ _ _).mp h,(assoc_iff_Fmap_fix _ _ _).mp k] at e
      exact q e
    · exact Finset.mem_union_left _ (B.mem_losses.mpr ⟨p,k⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem eighth (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ) (c : LoopQuotient B.N) :
    (B.cell c).card ≤ 8*(B.losses c).card := by
  obtain ⟨a,h⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  have ne : a ≠ Fmap x y a := fun e => h ((assoc_iff_Fmap_fix _ _ _).mpr e.symm)
  have same : LoopQuotient.mk B.N a = LoopQuotient.mk B.N (Fmap x y a) := by
    let π := LoopQuotient.mk B.N
    change π a = (π x * π y)⁻¹ * (π x * (π y * π a))
    rw [← B.assoc (π x) (π y) (π a), MoufangLoop.inv_mul_cancel_left]
  have l := B.quarter obs same ne c
  have m := B.inner_cost a c
  omega
end BinaryBlocks
end MoufangAssoc.Research
