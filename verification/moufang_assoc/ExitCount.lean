import ParityFive

/-! # The boundary of a neighbourhood at arbitrary valency -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

noncomputable def rim (H : Vertex x y → Vertex x y → Prop) (i : Vertex x y) :=
  Finset.univ.filter (H i)

noncomputable def exits (H : Vertex x y → Vertex x y → Prop) (i : Vertex x y) :=
  (nb i ×ˢ (Finset.univ \ nb i)).filter (fun p => H p.1 p.2)

variable {H : Vertex x y → Vertex x y → Prop}

@[simp] theorem mem_rim : v ∈ rim H u ↔ H u v := by simp [rim]
@[simp] theorem mem_exits {p : Vertex x y × Vertex x y} :
    p ∈ exits H u ↔ p.1 ∈ nb u ∧ p.2 ∉ nb u ∧ H p.1 p.2 := by simp [exits,and_assoc]

def Respected (H : Vertex x y → Vertex x y → Prop) : Prop :=
  ∀ (p : PairMove x y) i j, H (p.f i) (p.f j) ↔ H i j

variable (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) (pres : Respected H)
include hm pres
theorem rim_uniform (i j : Vertex x y) : (rim H i).card = (rim H j).card := by
  obtain ⟨p,hp⟩ := PrimeGraph.pair_move hm i j
  change PairMove.f p i = j at hp
  rw [← hp]
  apply Finset.card_equiv (PairMove.f p)
  intro t
  rw [mem_rim,mem_rim,pres]

theorem exits_uniform (i j : Vertex x y) : (exits H i).card = (exits H j).card := by
  obtain ⟨p,hp⟩ := PrimeGraph.pair_move hm i j
  change PairMove.f p i = j at hp
  rw [← hp]
  let q := PairMove.dual p
  apply Finset.card_equiv (Equiv.prodCongr q.f q.f)
  rintro ⟨a,b⟩
  simp only [mem_exits,Equiv.prodCongr_apply,Prod.map_apply]
  change (_ ∧ _ ∧ _) ↔ q.f a ∈ nb (q.g i) ∧ q.f b ∉ nb (q.g i) ∧ _
  rw [q.col,q.col,pres]

theorem exits_count {d l : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = d)
    (shared : ∀ i j, H i j → (nb i ∩ nb j).card = l) (i : Vertex x y) :
    (exits H i).card + l * (rim H i).card = d * (rim H i).card := by
  let F := fun u z : Vertex x y => (rim H u \ nb z).card
  have row (u : Vertex x y) :
      (∑ z, if Edge u z then F u z else 0) = d * (rim H i).card - l * (rim H i).card := by
    rw [← Finset.sum_filter]
    change (∑ z ∈ nb u, (rim H u \ nb z).card) = _
    have e := Finset.sum_congr (s₁ := nb u) rfl (fun z _ =>
      Finset.card_sdiff_add_card_inter (rim H u) (nb z))
    rw [Finset.sum_add_distrib,overlap_count,Finset.sum_congr (s₁ := rim H u) rfl
      (fun j hj => shared u j (mem_rim.mp hj)),Finset.sum_const,Finset.sum_const,deg,
      smul_eq_mul,smul_eq_mul,rim_uniform hm pres u i,Nat.mul_comm _ l] at e
    omega
  have col (z : Vertex x y) :
      (∑ u, if Edge u z then F u z else 0) = (exits H i).card := by
    simp_rw [edge_swap _ z]
    rw [← Finset.sum_filter,← exits_uniform hm pres z i]
    unfold exits
    rw [Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.card_filter]
    unfold F
    congr 1
    ext; simp [and_comm]
  have eq := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u z => if Edge u z then F u z else 0)
  simp_rw [row,col,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  have val := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨i⟩) eq.symm
  have le : l * (rim H i).card ≤ d * (rim H i).card := by
    by_cases e : (rim H i).card = 0
    · simp [e]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
    exact Nat.mul_le_mul_right _ ((shared _ _ (mem_rim.mp hj)).symm.le.trans
      ((Finset.card_le_card Finset.inter_subset_left).trans (deg i).le))
  omega
end MoufangAssoc.Research
