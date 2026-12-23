import StarFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y}

theorem nb_swap : i ∈ nb j ↔ j ∈ nb i := by rw [mem_nb,mem_nb,edge_swap]

theorem star_self (i : Vertex x y) : i ∈ star5 i := mem_star5.mpr (Or.inl rfl)

theorem star_symm (h : j ∈ star5 i) : i ∈ star5 j := by
  rcases mem_star5.mp h with rfl|e
  · exact star_self _
  · exact mem_star5.mpr (Or.inr e.flip)

def Pin (pos : Bool) (i a : Vertex x y) : Prop :=
  ∀ c d, (c,d) ∈ exits Tight i → (if pos then c else d) = a

namespace Pent
variable (G : Pent x y)
include G

theorem star_step (h : j ∈ star5 i) (e : k ∈ star5 j) : k ∈ star5 i := by
  rcases mem_star5.mp h with rfl|p
  · exact e
  rcases mem_star5.mp e with rfl|q
  · exact h
  by_cases f : k = i
  · exact mem_star5.mpr (Or.inl f)
  exact mem_star5.mpr (Or.inr (G.clique p.flip q (Ne.symm f)))

theorem star_eq (h : j ∈ star5 i) : star5 j = star5 i :=
  Finset.Subset.antisymm (fun _ => G.star_step h) (fun _ => G.star_step (star_symm h))

theorem size_eq (i j : Vertex x y) : (star5 i).card = (star5 j).card := by
  rw [star5_size,star5_size,rim_uniform G.maj tight_respected i j]

theorem size_ge (i : Vertex x y) : 2 ≤ (star5 i).card := by
  obtain ⟨j,k,e⟩ := G.has_tight
  have h := Finset.card_pos.mpr (show (rim Tight j).Nonempty from ⟨k,mem_rim.mpr e⟩)
  rw [G.size_eq i j,star5_size]; omega

theorem boundary (i : Vertex x y) : ∃ a b, (a,b) ∈ exits Tight i := by
  have h := G.size_ge i
  rw [star5_size,← G.exit_size i i] at h
  obtain ⟨⟨a,b⟩,e⟩ := Finset.card_pos.mp (show 0 < (exits Tight i).card by omega)
  exact ⟨a,b,e⟩

theorem pin_exists (i : Vertex x y) :
    (∃ a, Pin true i a) ∨ ((∃ a, Pin false i a) ∧ 3 ≤ (star5 i).card) := by
  obtain ⟨a,b,h⟩ := G.boundary i
  obtain ⟨ha,hb,e⟩ := mem_exits.mp h
  let A := star5 a ∩ nb i
  let B := star5 a \ nb i
  have p : a ∈ A := Finset.mem_inter.mpr ⟨star_self _,ha⟩
  have q : b ∈ B := Finset.mem_sdiff.mpr ⟨mem_star5.mpr (Or.inr e),hb⟩
  have sub : A ×ˢ B ⊆ exits Tight i := by
    rintro ⟨c,d⟩ h'
    obtain ⟨l,r⟩ := Finset.mem_product.mp h'
    obtain ⟨l1,l2⟩ := Finset.mem_inter.mp l
    obtain ⟨r1,r2⟩ := Finset.mem_sdiff.mp r
    have ht := mem_star5.mp (G.star_step (star_symm l1) r1)
    exact mem_exits.mpr ⟨l2,r2,ht.resolve_left (fun u => r2 (u ▸ l2))⟩
  have sum : B.card + A.card = (star5 a).card := Finset.card_sdiff_add_card_inter _ _
  have eq : (exits Tight i).card + 1 = (star5 a).card := by rw [G.exit_size i a,star5_size]
  have pa := Finset.card_pos.mpr (show A.Nonempty from ⟨_,p⟩)
  have pb := Finset.card_pos.mpr (show B.Nonempty from ⟨_,q⟩)
  have le := Finset.card_le_card sub
  rw [Finset.card_product] at le
  have full := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_product]; nlinarith)
  by_cases t : A.card = 1
  · left; refine ⟨a,fun c d hd => ?_⟩
    rw [← full] at hd
    exact Finset.card_le_one.mp t.le _ (Finset.mem_product.mp hd).1 _ p
  · right
    have u : B.card ≤ 1 := by
      by_contra! k
      have h2 : 1 < A.card := by omega
      nlinarith
    refine ⟨⟨b,fun c d hd => ?_⟩,by rw [G.size_eq i a]; omega⟩
    rw [← full] at hd
    exact Finset.card_le_one.mp u _ (Finset.mem_product.mp hd).2 _ q
end Pent
end MoufangAssoc.Research
