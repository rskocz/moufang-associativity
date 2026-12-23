import SingleBlock
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

theorem profile_arithmetic {A : Type*} [Fintype A] (f : A → ℕ) (p : Perm A)
    {b : ℕ} (large : 4 ≤ b) (pos : ∀ i, 0 < f i) (c : A) (full : f c = b)
    (push : ∀ i, f i = 1 → f (p i) = b) :
    2 * Fintype.card A + b ≤ (∑ i, f i) + 3 := by
  let g := fun i => if f i = b then 1 else 0
  have each (i) : 2 + (b-2)*g i ≤ f i + g (p i) := by
    have := pos i
    unfold g
    split
    · simp only [mul_one]; omega
    · simp only [mul_zero]
      have := push i
      split <;> omega
  have one : 1 ≤ ∑ i, g i := by
    have h := Finset.single_le_sum (f := g) (fun a _ => Nat.zero_le _) (Finset.mem_univ c)
    simpa only [g,full,ite_true] using h
  have l := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have eq := Fintype.sum_equiv p (fun i => g (p i)) g (fun _ => rfl)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Nat.mul_comm _ 2,← Finset.mul_sum,eq] at l
  have t := Nat.mul_le_mul_left (b-3) one
  rw [Nat.mul_one] at t
  have e : (b-2)*(∑ i, g i) = (b-3)*(∑ i, g i) + ∑ i, g i := by
    rw [show b-2 = b-3+1 by omega,Nat.add_mul,one_mul]
  omega

theorem DensePair.profile_bound (P : DensePair x y) (obs : Obstruction Q)
    {r : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = r)
    (big : 3*r < Fintype.card (Vertex x y)) :
    ∃ n b : ℕ, Fintype.card (Vertex x y) = 2^n*b ∧ 4 ≤ b ∧
      2*2^n + b ≤ r+3 ∧ 2^n + b ≤ r+1 := by
  have h := P.large
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  obtain ⟨B,eq⟩ := binary_quotient hm
  obtain ⟨a,b,D⟩ := P.ambiguous
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.spots.card from lt_of_lt_of_le (by decide) (D.two deg))
  have sub : B.part (B.lab i) ⊆ nb (cls x y 1) := by
    intro j hj
    exact D.total_failure hm deg big h hi ((eq i j).mp (Finset.mem_filter.mp hj).2.symm)
  have prod := B.product_size hm (B.lab i)
  have occ := B.occupied obs P.proper _ sub
  rw [deg] at occ
  have large : 4 ≤ (B.part (B.lab i)).card := by
    by_contra! n
    have l := Nat.mul_le_mul_left (Fintype.card (LoopQuotient B.N)) (show
      (B.part (B.lab i)).card ≤ 3 by omega)
    have p := B.order_le obs P.proper
    rw [deg] at p
    omega
  have up := profile_arithmetic B.profile (L (B.lab (cls x y a))) large
    (B.profile_pos obs P.proper) (B.lab i) (B.full_profile sub) (fun c hc =>
      (B.full_profile (B.single_forces_full hm deg big D eq h hc)).trans (B.same_size hm _ _))
  rw [B.profile_sum obs P.proper,deg] at up
  obtain ⟨n,hb⟩ := B.order
  rw [hb] at prod occ up
  exact ⟨n,_,prod,large,up,occ⟩

theorem stronger_arithmetic {q r n b : ℕ} (lo : 3*r < q) (size : q = 2^n*b)
    (pos : 4 ≤ b) (cap : 2*2^n+b ≤ r+3) (occ : 2^n+b ≤ r+1) :
    21 ≤ r ∧ 64 ≤ q ∧ 4 ∣ q := by
  obtain ⟨_,_,div⟩ := block_arithmetic lo size occ
  have h : 4 ≤ 2^n := by
    by_contra! l
    have e := Nat.mul_le_mul_right b (show 2^n ≤ 3 by omega)
    have f : 0 < 2^n := by positivity
    omega
  refine ⟨?_,?_,div⟩
  all_goals
    by_cases n4 : n < 4
    · interval_cases n <;> norm_num at size occ cap h <;> omega
    · have l := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ n by omega)
      norm_num at l
      omega
end MoufangAssoc.Research
