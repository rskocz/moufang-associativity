import AlignFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y} {s : Bool}

structure Shield (i j k : Vertex x y) : Prop where
  ne : i ≠ j
  far : ¬ Tight i j
  sub : diffN i j ⊆ nb k

theorem Shield.flip (h : Shield i j k) : Shield j i k := by
  refine ⟨h.ne.symm,fun t => h.far t.flip,?_⟩
  unfold diffN; rw [Finset.union_comm]; exact h.sub

namespace Pent
variable (G : Pent x y)
include G

theorem shield_size (h : Shield i j k) :
    (nb i \ nb j).card = 2 ∧ (diffN i j).card = 4 ∧ (nb k \ diffN i j).card = 1 := by
  have a := G.common_le h.ne
  have b : (nb i ∩ nb j).card ≠ 4 := fun e => h.far ⟨h.ne,e⟩
  have d := delta_card i j
  have l := Finset.card_le_card h.sub
  have e := Finset.card_sdiff_add_card_inter (nb i) (nb j)
  rw [Finset.card_sdiff_of_subset h.sub,G.deg]
  rw [G.deg] at l e
  rw [G.deg,G.deg] at d
  unfold diffN at *
  omega

theorem remote (h : Shield i j k) : i ≠ k ∧ ¬Tight i k := by
  have sub : nb j \ nb i ⊆ nb k \ nb i :=
    fun _ ha => Finset.mem_sdiff.mpr ⟨h.sub (Finset.mem_union.mpr (Or.inr ha)),
      (Finset.mem_sdiff.mp ha).2⟩
  have l := Finset.card_le_card sub
  rw [(G.shield_size h.flip).1] at l
  constructor
  · rintro rfl; simp at l
  · intro e
    have a := Finset.card_sdiff_add_card_inter (nb k) (nb i)
    rw [G.deg,e.flip.2] at a
    omega
end Pent

namespace Mark
variable (M : Mark x y s)

theorem profile5 (ha : a ∈ star5 (M.pt i)) (ne : a ≠ M.pt i) : a ∈ nb i ↔ s = false := by
  rw [← M.ordinary ne,← M.except i]
  exact ⟨fun e => M.whole e (star_symm ha),fun e => M.whole e ha⟩

theorem uniform_off (out : a ∉ star5 (M.pt i)) (h : b ∈ star5 a) :
    a ∈ nb i ↔ b ∈ nb i := by
  have l : a ≠ M.pt i := fun e => out (e.symm ▸ star_self _)
  have r : b ≠ M.pt i := fun e => out (star_symm (e ▸ h))
  rw [← M.ordinary l,← M.ordinary r]
  exact ⟨fun e => M.whole e h,fun e => M.whole e (star_symm h)⟩

theorem different (h : Shield i j k) : M.pt j ∉ star5 (M.pt i) := by
  intro e
  have eq := M.star_eq e
  have ne := M.pt.injective.ne h.ne
  let A := nb i \ nb j
  have size : A.card = 2 := (M.shield_size h).1
  have pi := M.at_pt i
  have pj := M.at_pt j
  have ti := M.profile5 e (Ne.symm ne)
  have tj := M.profile5 (star_symm e) ne
  have mark : ∃ a ∈ A, a ∈ star5 (M.pt i) := by
    by_cases t : s = true
    · exact ⟨_,Finset.mem_sdiff.mpr ⟨pi.mpr t,fun p => by have := tj.mp p; grind⟩,star_self _⟩
    · exact ⟨_,Finset.mem_sdiff.mpr ⟨ti.mpr (by simpa using t),mt pj.mp t⟩,e⟩
  have allin : A ⊆ star5 (M.pt i) := by
    intro a ha
    by_contra n
    have sub : star5 a ⊆ A := by
      intro b hb
      obtain ⟨l,r⟩ := Finset.mem_sdiff.mp ha
      have n' : a ∉ star5 (M.pt j) := by rwa [eq]
      exact Finset.mem_sdiff.mpr ⟨(M.uniform_off n hb).mp l,mt (M.uniform_off n' hb).mpr r⟩
    have full := Finset.eq_of_subset_of_card_le sub (by rw [size]; exact M.size_ge _)
    obtain ⟨w,hw,hw'⟩ := mark
    rw [← full] at hw
    exact n (M.star_step hw' (star_symm hw))
  have sub : A ⊆ {if s then M.pt i else M.pt j} := by
    intro a ha
    obtain ⟨l,r⟩ := Finset.mem_sdiff.mp ha
    have m := allin ha
    have m' : a ∈ star5 (M.pt j) := by rwa [eq]
    rw [Finset.mem_singleton]
    split
    · by_contra out
      have := (M.profile5 m out).mp l
      grind
    · by_contra out
      exact r ((M.profile5 m' out).mpr (by simp_all))
  have l := Finset.card_le_card sub
  rw [Finset.card_singleton,size] at l
  omega
end Mark
end MoufangAssoc.Research
