import StrictOverlap

/-! # A difference of one missing point cannot be minimal -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

namespace PairMove
variable {r : ℕ} (large : 5 ≤ r)
    (gap : ∀ i j : Vertex x y, i ≠ j → r ≤ (diffN i j).card + 1)
    (p : PairMove x y) (small : p.f.support.card ≤ r)
include large gap small in
theorem short_cycle (z : Vertex x y) : p.g (p.g z) = z := by
  by_contra e
  have m : p.g z ≠ z := fun k => e (by rw [k,k])
  have a := gap _ _ (Ne.symm m)
  have b := gap _ _ (Ne.symm (p.g.injective.ne m))
  let A := diffN z (p.g z)
  let B := diffN (p.g z) (p.g (p.g z))
  have sub : A ∪ B ⊆ p.f.support := Finset.union_subset (p.delta_sub _) (p.delta_sub _)
  have c : diffN z (p.g (p.g z)) ⊆ (A ∪ B) \ (A ∩ B) := by
    intro t
    simp only [A,B,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union,mem_diffN]
    tauto
  have l := Finset.card_le_card c
  rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)] at l
  have d := gap _ _ (Ne.symm e)
  have h := Finset.card_le_card sub
  have i := Finset.card_union_add_card_inter A B
  change r ≤ A.card + 1 at a
  change r ≤ B.card + 1 at b
  omega

include large gap small
theorem same_delta (z : Vertex x y) (m : p.g z ≠ z) :
    p.f.support = diffN z (p.g z) := by
  have a := gap _ _ m.symm
  have b := p.short_cycle large gap small z
  have sub : diffN z (p.g z) ⊆ p.f.support := p.delta_sub _
  have le := Finset.card_sdiff_of_subset sub
  apply Finset.Subset.antisymm _ sub
  intro i hi
  by_contra e
  have e' : p.f i ∉ diffN z (p.g z) := by
    rw [mem_diffN,not_not] at e
    have c := p.col i (p.g z)
    rw [b] at c
    rw [mem_diffN,not_not,p.col,c]
    exact e.symm
  have d : (p.f.support \ diffN z (p.g z)).card ≤ 1 := by omega
  exact Perm.mem_support.mp hi (Finset.card_le_one.mp d _
    (Finset.mem_sdiff.mpr ⟨Perm.apply_mem_support.mpr hi,e'⟩) _ (Finset.mem_sdiff.mpr ⟨hi,e⟩))

theorem on_support (i) (hi : i ∈ p.f.support) (t : Vertex x y) :
    p.g t = t ↔ (p.f i ∈ nb t ↔ i ∈ nb t) := by
  have k := p.col i (p.g t)
  rw [p.short_cycle large gap small t] at k
  rw [k]
  by_cases e : p.g t = t
  · rw [e]; simp
  have b := (mem_diffN t (p.g t) i).mp ((p.same_delta large gap small t e) ▸ hi)
  tauto

theorem no_singleton {a b c i : Vertex x y} (hi : i ∈ p.f.support)
    (sz : 3 ≤ p.f.support.card)
    (one : ∀ j, j = i ↔ ¬(j ∈ nb a ↔ ¬(j ∈ nb b ↔ j ∈ nb c))) : False := by
  obtain ⟨k,hk,nk⟩ : ∃ k ∈ p.f.support, k ∉ ({i,p.f.symm i} : Finset _) := by
    by_contra! e
    have le := Finset.card_le_card (show p.f.support ⊆ {i,p.f.symm i} from fun k => e k)
    have up := Finset.card_insert_le i ({p.f.symm i} : Finset _)
    rw [Finset.card_singleton] at up
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or,p.f.eq_symm_apply] at nk
  have test (t) := (p.on_support large gap small i hi t).symm.trans
    (p.on_support large gap small k hk t)
  have change {A B C D A' B' C' D' : Prop}
      (ab : (A ↔ B) ↔ (A' ↔ B')) (cd : (C ↔ D) ↔ (C' ↔ D')) :
      ((A ↔ C) ↔ (B ↔ D)) ↔ ((A' ↔ C') ↔ (B' ↔ D')) := by grind
  have t := change (test b) (test c)
  have d := change (test a) ((not_iff_not).trans (t.trans (not_iff_not).symm))
  have same_i := (one i).mp rfl
  have moved := mt (one (p.f i)).mpr (Perm.mem_support.mp hi)
  have l := mt (one k).mpr nk.1
  have m := mt (one (p.f k)).mpr nk.2
  exact same_i ((d.mpr (iff_of_true (not_not.mp m) (not_not.mp l))).mp (not_not.mp moved))
end PairMove
end MoufangAssoc.Research
