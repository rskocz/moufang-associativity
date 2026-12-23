import LocalFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

def Tight (i j : Vertex x y) : Prop := i ≠ j ∧ (nb i ∩ nb j).card = 4

theorem Tight.flip (h : Tight u v) : Tight v u :=
  ⟨h.1.symm,by rw [Finset.inter_comm,h.2]⟩

noncomputable def diffN (i j : Vertex x y) := (nb i \ nb j) ∪ (nb j \ nb i)

theorem mem_diffN (a b i : Vertex x y) :
    i ∈ diffN a b ↔ ¬ (i ∈ nb a ↔ i ∈ nb b) := by
  rw [mem_nb,mem_nb]; exact delta_test _ _ _

theorem meet_diffN (a b : Vertex x y) (A : Finset (Vertex x y)) :
    (A ∩ diffN a b).card + 2 * ((A ∩ nb a) ∩ (A ∩ nb b)).card =
      (A ∩ nb a).card + (A ∩ nb b).card := by
  let B := A ∩ nb a
  let C := A ∩ nb b
  have e : A ∩ diffN a b = (B \ C) ∪ (C \ B) := by
    ext; simp only [B,C,diffN,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]; tauto
  have dis : Disjoint (B \ C) (C \ B) := by
    rw [Finset.disjoint_left]
    exact fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  change _ + 2 * (B ∩ C).card = B.card + C.card
  rw [e,Finset.card_union_of_disjoint dis]
  have h := Finset.card_sdiff_add_card_inter B C
  have k := Finset.card_sdiff_add_card_inter C B
  rw [Finset.inter_comm] at k
  omega

namespace Pent
variable (G : Pent x y)
include G

theorem noT_size (h : ∀ i j : Vertex x y, ¬Tight i j) (p : PairMove x y)
    (small : p.f.support.card ≤ 5) (z : Vertex x y) (e : p.g z ≠ z) :
    (diffN z (p.g z)).card = 4 := by
  have l := Finset.card_le_card (p.delta_sub z)
  have d := delta_card z (p.g z)
  rw [G.deg,G.deg] at d
  have le := G.common_le e.symm
  have ne : (nb z ∩ nb (p.g z)).card ≠ 4 := fun a => h _ _ ⟨e.symm,a⟩
  unfold diffN; omega

theorem noT_square (h : ∀ i j : Vertex x y, ¬Tight i j) (p : PairMove x y)
    (small : p.f.support.card ≤ 5) (z : Vertex x y) : p.g (p.g z) = z := by
  by_contra e
  change p.g (p.g z) ≠ z at e
  have m : p.g z ≠ z := fun k => e (by rw [k,k])
  have a := G.noT_size h p small z m
  have b := G.noT_size h p small _ (p.g.injective.ne m)
  let A := diffN z (p.g z)
  let B := diffN (p.g z) (p.g (p.g z))
  have sub : A ∪ B ⊆ p.f.support := Finset.union_subset (p.delta_sub _) (p.delta_sub _)
  have c : diffN z (p.g (p.g z)) ⊆ (A ∪ B) \ (A ∩ B) := by
    intro t
    simp only [A,B,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union,mem_diffN]
    tauto
  have l := Finset.card_le_card c
  rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)] at l
  have d := delta_card z (p.g (p.g z))
  rw [G.deg,G.deg] at d
  have ne : (nb z ∩ nb (p.g (p.g z))).card ≠ 4 := fun k => h _ _ ⟨e.symm,k⟩
  have le := G.common_le e.symm
  have s := Finset.card_le_card sub
  have i := Finset.card_union_add_card_inter A B
  change A.card = 4 at a
  change B.card = 4 at b
  unfold A B diffN at l
  unfold A B diffN at s i
  unfold A diffN at a
  unfold B diffN at b
  omega

theorem noT_supp (h : ∀ i j : Vertex x y, ¬Tight i j) (p : PairMove x y)
    (small : p.f.support.card ≤ 5) (z : Vertex x y) (m : p.g z ≠ z) :
    p.f.support = diffN z (p.g z) := by
  have a := G.noT_size h p small z m
  have b := G.noT_square h p small z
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
end Pent
end MoufangAssoc.Research
