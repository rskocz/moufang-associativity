import LocalAction

/-! # Local permutations in the graph of a degree-five obstruction -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

structure Pent (x y : Q) : Prop where
  obs : Obstruction Q
  ep : ExceptionalPair x y
  deg : ∀ i : Vertex x y, (nb i).card = 5
  big : 15 < Fintype.card (Vertex x y)

abbrev PairMove (x y : Q) := ↥(PrimeGraph.twins x y)

namespace PairMove
variable (p : PairMove x y)
abbrev f := p.val.1
abbrev g := p.val.2
omit [Fintype Q] in
theorem act (i j : Vertex x y) : Edge (p.f i) (p.g j) ↔ Edge i j :=
  (p.property i j).symm
theorem col (i j : Vertex x y) : p.f i ∈ nb (p.g j) ↔ i ∈ nb j := by
  rw [mem_nb,mem_nb,edge_swap,edge_swap j,p.act]
theorem row (i j : Vertex x y) : p.g i ∈ nb (p.f j) ↔ i ∈ nb j := by
  rw [mem_nb,mem_nb,p.act]
def dual : PairMove x y :=
  ⟨(p.g,p.f),fun i j => (edge_swap _ _).trans ((p.property j i).trans (edge_swap _ _))⟩
theorem score (i j : Vertex x y) :
    (nb (p.f i) ∩ nb (p.f j)).card = (nb i ∩ nb j).card := by
  symm
  apply Finset.card_equiv p.g
  intro t
  rw [Finset.mem_inter,Finset.mem_inter,p.row,p.row]
theorem column_score (i j : Vertex x y) :
    (nb (p.g i) ∩ nb (p.g j)).card = (nb i ∩ nb j).card :=
  p.dual.score i j
theorem inert {i : Vertex x y} (hi : i ∉ p.f.support) (j : Vertex x y) :
    i ∈ nb (p.g j) ↔ i ∈ nb j := by
  simpa only [Perm.notMem_support.mp hi] using p.col i j

theorem delta_sub (z : Vertex x y) :
    (nb z \ nb (p.g z)) ∪ (nb (p.g z) \ nb z) ⊆ p.f.support := by
  intro t ht
  by_contra e
  rcases Finset.mem_union.mp ht with a|a
  · exact (Finset.mem_sdiff.mp a).2 ((p.inert e _).mpr (Finset.mem_sdiff.mp a).1)
  · exact (Finset.mem_sdiff.mp a).2 ((p.inert e _).mp (Finset.mem_sdiff.mp a).1)

theorem other_moves (h : p.f.support.Nonempty) : ∃ z, p.g z ≠ z := by
  obtain ⟨i,hi⟩ := h
  by_contra! all
  apply Perm.mem_support.mp hi
  apply nb_inj
  ext t
  simpa only [all] using p.row t i
end PairMove

namespace Pent
variable (G : Pent x y)
include G

theorem maj : Fintype.card Q < 2 * cardSet (S_xy x y) := by have := G.ep.large; omega

theorem local_move :
    ∃ p : PairMove x y, p.f.support.Nonempty ∧ p.f.support ⊆ nb (cls x y 1) := by
  obtain ⟨f,g,⟨i,hi⟩,quiet,act⟩ := G.obs.local_action G.ep.proper G.maj
  refine ⟨⟨(f,g),fun a b => (act a b).symm⟩,⟨i,Perm.mem_support.mpr hi⟩,?_⟩
  intro t ht
  rw [mem_nb]
  exact Classical.byContradiction fun k => Perm.mem_support.mp ht (quiet t k)

theorem at_row (i : Vertex x y) (p : PairMove x y)
    (sub : p.f.support ⊆ nb u) (ne : p.f.support.Nonempty) :
    ∃ r : PairMove x y, r.f.support ⊆ nb i ∧ r.f.support.card = p.f.support.card ∧
      r.f.support.Nonempty := by
  obtain ⟨q,hq⟩ := PrimeGraph.pair_move G.maj u i
  let s : PairMove x y := PairMove.dual q
  have eq : s.g u = i := hq
  let r : PairMove x y := s * p * s⁻¹
  have supp : r.f.support = p.f.support.map s.f.toEmbedding :=
    Perm.support_conj
  refine ⟨r,?_,by rw [supp,Finset.card_map],by rw [supp]; exact ne.map⟩
  rw [supp,← eq]
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
  exact (s.col t u).mpr (sub ht)

theorem common_le (ne : u ≠ v) : (nb u ∩ nb v).card ≤ 4 := by
  by_contra! lt
  have a := Finset.eq_of_subset_of_card_le (s := nb u ∩ nb v)
    Finset.inter_subset_left (by rw [G.deg]; omega)
  have b := Finset.eq_of_subset_of_card_le (s := nb u ∩ nb v)
    Finset.inter_subset_right (by rw [G.deg]; omega)
  exact ne (nb_inj (a.symm.trans b))

theorem large_mask (h : Masked u v) : 3 ≤ (nb u ∩ nb v).card := by
  obtain ⟨t,ht⟩ := h
  have sub : (nb u \ nb v) ∪ (nb v \ nb u) ⊆ nb t := by
    intro z hz
    rw [delta_test] at hz
    rw [mem_nb]
    exact Classical.byContradiction fun k => hz (ht z k)
  have le := Finset.card_le_card sub
  have e := delta_card u v
  rw [G.deg,G.deg] at e
  rw [G.deg] at le
  omega

theorem cover (A : Finset (Vertex x y)) (start : nb (cls x y 1) ⊆ A)
    (stay : ∀ i ∈ A, ∀ j, Masked i j → j ∈ A) : Fintype.card (Vertex x y) ≤ A.card := by
  have closed (j k : Vertex x y) (h : Block j k) : j ∈ A ↔ k ∈ A := by
    unfold Block at h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel a b m =>
      obtain ⟨t,ht⟩ := m
      exact ⟨fun h => stay _ h _ ⟨t,ht⟩,fun h => stay _ h _ ⟨t,fun z hz => (ht z hz).symm⟩⟩
  obtain ⟨B,hB⟩ := binary_quotient G.maj
  rw [← Finset.card_univ]
  apply Finset.card_le_card
  intro i _
  obtain ⟨t,ht,hf⟩ := B.hits_all G.obs G.ep.proper (B.lab i)
  refine (closed _ _ ((hB _ i).mp ((B.project t).trans ht))).mp (start ?_)
  rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]

end Pent
end MoufangAssoc.Research
