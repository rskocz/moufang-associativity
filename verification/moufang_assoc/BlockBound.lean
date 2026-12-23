import FullBlock

/-! # A full block and a failure in every remaining block -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y)
noncomputable def part (c : LoopQuotient B.N) :=
  Finset.univ.filter (fun i => B.lab i = c)

theorem product_size (hm : Fintype.card Q < 2*cardSet (S_xy x y)) (c : LoopQuotient B.N) :
    Fintype.card (Vertex x y) = Fintype.card (LoopQuotient B.N) * (B.part c).card := by
  have hk : 0 < cardSet (fixedSetStabilizer x y) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  have each (d : LoopQuotient B.N) :
      (Finset.univ.filter (fun i => B.lab i = d)).card = (B.part c).card :=
    Nat.eq_of_mul_eq_mul_left hk ((B.block_size hm d).trans (B.block_size hm c).symm)
  have full : Finset.univ.image B.lab = Finset.univ := by
    ext d
    simp [B.onto d]
  rw [← Finset.card_univ,Finset.card_eq_sum_card_image B.lab,full]
  rw [Finset.sum_congr rfl (fun u _ => each u),Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem occupied (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (c : LoopQuotient B.N) (all : B.part c ⊆ nb (cls x y 1)) :
    Fintype.card (LoopQuotient B.N) + (B.part c).card ≤ (nb (cls x y 1)).card + 1 := by
  let A := nb (cls x y 1) \ B.part c
  have sub : Finset.univ ⊆ insert c (A.image B.lab) := by
    intro d _
    by_cases e : d = c
    · simp [e]
    obtain ⟨w,hw,h⟩ := B.hits_all obs hp d
    have eq := (B.project w).trans hw
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨cls x y w,
      Finset.mem_sdiff.mpr ⟨?_,fun k => e (eq.symm.trans (Finset.mem_filter.mp k).2)⟩,eq⟩))
    rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_univ] at le
  have eq : A.card = (nb (cls x y 1)).card - (B.part c).card := Finset.card_sdiff_of_subset all
  have p := Finset.card_image_le (f := B.lab) (s := A)
  have := Finset.card_le_card all
  omega

end BinaryBlocks

/-- The sizes count distinct row classes. Both extremes of the block profile
are constrained at once. One block is full and all other blocks are nonempty. -/
theorem DensePair.block_bound (P : DensePair x y) (obs : Obstruction Q)
    {r : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = r)
    (big : 3*r < Fintype.card (Vertex x y)) :
    ∃ B : BinaryBlocks x y, ∃ c : LoopQuotient B.N, B.part c ⊆ nb (cls x y 1) ∧
      Fintype.card (Vertex x y) = Fintype.card (LoopQuotient B.N) * (B.part c).card ∧
      Fintype.card (LoopQuotient B.N) + (B.part c).card ≤ r+1 := by
  have h := P.large
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  obtain ⟨B,eq⟩ := binary_quotient hm
  obtain ⟨a,b,D⟩ := P.ambiguous
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.spots.card from lt_of_lt_of_le (by decide) (D.two deg))
  have sub : B.part (B.lab i) ⊆ nb (cls x y 1) := by
    intro j hj
    exact D.total_failure hm deg big h hi ((eq i j).mp (Finset.mem_filter.mp hj).2.symm)
  exact ⟨B,B.lab i,sub,B.product_size hm _,by
    simpa only [deg] using B.occupied obs P.proper _ sub⟩

theorem block_arithmetic {q r n b : ℕ} (lo : 3*r < q) (size : q = 2^n*b)
    (occ : 2^n+b ≤ r+1) : 12 ≤ r ∧ 40 ≤ q ∧ 4 ∣ q := by
  have h : 4 ≤ 2^n := by
    by_contra! l
    have e := Nat.mul_le_mul_right b (show 2^n ≤ 3 by omega)
    have f : 0 < 2^n := by positivity
    omega
  have div : 4 ∣ q := by
    have n2 : 2 ≤ n := by
      by_contra! k
      interval_cases n <;> norm_num at h
    rw [size]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 n2) b
  refine ⟨?_,?_,div⟩
  all_goals
    by_cases n4 : n < 4
    · interval_cases n <;> norm_num at size occ h <;> omega
    · have l := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ n by omega)
      norm_num at l
      omega
end MoufangAssoc.Research
