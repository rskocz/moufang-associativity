import BlockBound
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) (hm : Fintype.card Q < 2*cardSet (S_xy x y))

theorem profile_sum (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ) :
    ∑ c, B.profile c = (nb (cls x y 1)).card := by
  have full : (nb (cls x y 1)).image B.lab = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro c
    obtain ⟨w,hw,h⟩ := B.hits_all obs hp c
    refine Finset.mem_image.mpr ⟨cls x y w,?_,(B.project w).trans hw⟩
    rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]
  exact ((Finset.card_eq_sum_card_image B.lab (nb (cls x y 1))).trans (by rw [full]; rfl)).symm

theorem full_profile {c : LoopQuotient B.N} (all : B.part c ⊆ nb (cls x y 1)) :
    B.profile c = (B.part c).card := by
  unfold profile weight
  congr 1
  ext i
  simp only [part,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨all (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩),e⟩⟩

include hm
theorem same_size (c d : LoopQuotient B.N) : (B.part c).card = (B.part d).card :=
  Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨1⟩)
    ((B.product_size hm c).symm.trans (B.product_size hm d))

theorem single_hit {i j : Vertex x y} (ne : i ≠ j) (eq : B.lab i = B.lab j)
    {c : LoopQuotient B.N} (h : B.profile c = 1) :
    ∃ t ∈ diffN i j, B.lab t = B.lab i * c := by
  have k : B.weight i (B.lab i * c) = 1 := by rw [B.weight_eq hm,B.cancel,h]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 <
    ((nb i).filter (fun u => B.lab u = B.lab i * c)).card from Nat.zero_lt_one.trans_le k.ge)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp ht
  refine ⟨t,Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨a,?_⟩)),b⟩
  intro l
  have d : ((nb t).filter (fun u => B.lab u = B.lab i)).card ≤ 1 := by
    change B.weight t (B.lab i) ≤ 1
    rw [B.weight_eq hm,b,B.comm (B.lab i * c),B.cancel,h]
  exact ne (Finset.card_le_one.mp d _ (Finset.mem_filter.mpr ⟨nb_swap.mp a,rfl⟩)
    _ (Finset.mem_filter.mpr ⟨nb_swap.mp l,eq.symm⟩))

variable {r : ℕ}
variable (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))

include deg big
theorem single_forces_full (D : SplitRows x y a b)
    (path : ∀ i j, B.lab i = B.lab j ↔ Block i j)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    {c : LoopQuotient B.N} (h : B.profile c = 1) :
    B.part (B.lab (cls x y a) * c) ⊆ nb (cls x y 1) := by
  have eq : B.lab (cls x y a) = B.lab (cls x y b) := by
    have l := congrArg B.lab D.same
    rwa [B.project,B.project,LoopQuotient.mk_inv,LoopQuotient.mk_inv,B.self,B.self,
      ← B.project,← B.project] at l
  obtain ⟨t,ht,lab⟩ := B.single_hit hm D.apart eq h
  intro i hi
  exact D.total_failure hm deg big large ht ((path t i).mp (lab.trans (Finset.mem_filter.mp hi).2.symm))

end BinaryBlocks
end MoufangAssoc.Research
