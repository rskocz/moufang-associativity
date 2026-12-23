import ExitTrade
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y}

theorem Trade.rem (h : Trade i j a b) : nb j = insert b ((nb i).erase a) := by
  ext t
  rw [Finset.mem_insert,Finset.mem_erase,and_comm,h.same]
  have := h.right
  grind

namespace Pent
variable (G : Pent x y)
include G

theorem two_exits (p : Tight i j) (q : Tight i k) (ne : j ≠ k) (far : ¬Tight j k)
    (l : Trade i j a b) (r : Trade i k c d) :
    a ≠ c ∧ b ≠ d ∧ exits Tight i = {(a,d),(c,b)} ∧ (rim Tight i).card = 2 := by
  have low : (nb j ∩ nb k).card < 4 := by
    have le := G.common_le ne
    exact lt_of_le_of_ne le fun h => far ⟨ne,h⟩
  have ac : a ≠ c := by
    rintro rfl
    have s : (nb i).erase a ⊆ nb j ∩ nb k := by
      rw [l.rem,r.rem]
      exact Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have h := Finset.card_le_card s
    rw [Finset.card_erase_of_mem l.left,G.deg] at h
    omega
  have bd : b ≠ d := by
    rintro rfl
    have s : insert b (((nb i).erase a).erase c) ⊆ nb j ∩ nb k := by
      rw [l.rem,r.rem]
      intro t; simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_inter]; tauto
    have h := Finset.card_le_card s
    rw [Finset.card_insert_of_notMem (by simp [l.out]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ac.symm,r.left⟩),
      Finset.card_erase_of_mem l.left,G.deg] at h
    omega
  have sub : exits Tight i ⊆ {(a,d),(c,b)} := by
    rintro ⟨u,v⟩ e
    have e1 := G.cross l e
    have e2 := G.cross r e
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    grind
  have pair : ({j,k} : Finset _) ⊆ rim Tight i := by intro t ht; rw [mem_rim]; simp only [Finset.mem_insert,Finset.mem_singleton] at ht; grind
  have lo := Finset.card_le_card pair
  have hi := Finset.card_le_card sub
  simp only [Finset.card_insert_of_notMem,Finset.mem_singleton,ne,not_false_eq_true,
    Finset.card_singleton] at lo
  have sz : ({(a,d),(c,b)} : Finset _).card = 2 := by simp [ac]
  rw [sz,G.exit_size i i] at hi
  exact ⟨ac,bd,Finset.eq_of_subset_of_card_le sub (by rw [sz,G.exit_size i i]; omega),by omega⟩

theorem triangle_free (p : Tight i j) (q : Tight i k) (ne : j ≠ k) (far : ¬Tight j k)
    (two : (rim Tight i).card = 2) (hu : Tight u v) (hw : Tight u w) (vw : Tight v w) :
    False := by
  obtain ⟨r,hr⟩ := PrimeGraph.pair_move G.maj u i
  let f := PairMove.f r
  have h : rim Tight i = {j,k} := by
    symm; apply Finset.eq_of_subset_of_card_le (by intro t ht; rw [mem_rim]; simp only [Finset.mem_insert,Finset.mem_singleton] at ht; grind)
    simp [ne,two]
  have move (t) (e : Tight u t) : f t = j ∨ f t = k := by
    have a := (tight_respected r u t).mpr e
    change PairMove.f r u = i at hr
    rw [hr,← mem_rim (H := Tight),h,Finset.mem_insert,Finset.mem_singleton] at a
    exact a
  have b : Tight (f v) (f w) := (tight_respected r v w).mpr vw
  rcases move _ hu with e|e <;> rcases move _ hw with t|t <;> rw [e,t] at b
  · exact b.1 rfl
  · exact far b
  · exact far b.flip
  · exact b.1 rfl
end Pent
end MoufangAssoc.Research
