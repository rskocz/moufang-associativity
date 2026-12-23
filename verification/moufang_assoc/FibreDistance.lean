import ProfileTable

/-! # Reflection distance measured on one binary fibre

A fixed offset from the centres, measured in the binary quotient, follows
both left and right translations. This lets us use a strict quarter bound
on a single fibre, even when every other fibre behaves differently. -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) {c d : LoopQuotient B.N}

noncomputable def cell (d : LoopQuotient B.N) :=
  Finset.univ.filter (fun z => LoopQuotient.mk B.N z = d)

@[simp] theorem mem_cell : z ∈ B.cell d ↔ LoopQuotient.mk B.N z = d := by
  simp [cell]

noncomputable def discord (d : LoopQuotient B.N) (a b : Q) :=
  (B.cell d).filter fun z => reflAt a z ≠ reflAt b z

@[simp] theorem mem_discord :
    z ∈ B.discord d a b ↔ LoopQuotient.mk B.N z = d ∧ reflAt a z ≠ reflAt b z := by
  simp [discord]

/-- The offset is relative to the common image of the two centres. -/
def CloseOn (d : LoopQuotient B.N) (a b : Q) : Prop :=
  LoopQuotient.mk B.N a = LoopQuotient.mk B.N b ∧
  4*(B.discord (LoopQuotient.mk B.N a * d) a b).card <
    (B.cell (LoopQuotient.mk B.N a * d)).card

theorem close_flip (h : B.CloseOn d a b) : B.CloseOn d b a := by
  refine ⟨h.1.symm,?_⟩
  rw [← h.1]
  have e (m) : B.discord m b a = B.discord m a b := by
    ext z; rw [mem_discord,mem_discord,ne_comm]
  rw [e]; exact h.2

theorem close_map (f : Perm Q) (hf : Symmetry f) (h : B.CloseOn d a b)
    (same : LoopQuotient.mk B.N (f a) = LoopQuotient.mk B.N (f b))
    (map : ∀ z, LoopQuotient.mk B.N (f z) = LoopQuotient.mk B.N (f a) * d ↔
      LoopQuotient.mk B.N z = LoopQuotient.mk B.N a * d) :
    B.CloseOn d (f a) (f b) := by
  let i := LoopQuotient.mk B.N a * d
  let j := LoopQuotient.mk B.N (f a) * d
  have e : (B.cell i).card = (B.cell j).card :=
    Finset.card_equiv f (fun z => by rw [mem_cell,mem_cell]; exact (map z).symm)
  have p : (B.discord i a b).card = (B.discord j (f a) (f b)).card := by
    apply Finset.card_equiv f
    intro z
    rw [mem_discord,mem_discord,← hf,← hf,f.injective.ne_iff]
    exact and_congr (map z).symm Iff.rfl
  refine ⟨same,?_⟩
  change 4*(B.discord j (f a) (f b)).card < (B.cell j).card
  rw [← p,← e]; exact h.2

theorem close_left (s : Q) (h : B.CloseOn d a b) : B.CloseOn d (s*a) (s*b) := by
  apply B.close_map (L s) (left_symmetry s) h
  · rw [L_apply,L_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1]
  · intro z
    rw [L_apply,L_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,B.assoc]
    exact ⟨mul_left_cancel,congrArg _⟩

theorem close_right (s : Q) (h : B.CloseOn d a b) : B.CloseOn d (a*s) (b*s) := by
  apply B.close_map (R s) (right_symmetry s) h
  · rw [R_apply,R_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1]
  · intro z
    rw [R_apply,R_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,B.assoc,
      B.comm (LoopQuotient.mk B.N s) d,← B.assoc]
    exact ⟨mul_right_cancel,fun e => congrArg (· * _) e⟩

theorem close_origin (h : B.CloseOn d 1 a) :
    a ∈ B.N ∧ 4*(B.discord d 1 a).card < (B.cell d).card := by
  refine ⟨(LoopQuotient.mk_eq_one_iff B.N).mp h.1.symm,?_⟩
  simpa only [LoopQuotient.mk_one,MoufangLoop.one_mul] using h.2

end BinaryBlocks
end MoufangAssoc.Research
