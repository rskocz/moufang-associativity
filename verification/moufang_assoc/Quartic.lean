import Composite

/-! # Degree four. Two kinds of links

Close rows differ by one deletion and one insertion. A line is a
triple of rows whose indicators sum to zero modulo two.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

structure Quartic (x y : Q) : Prop where
  obs : Obstruction Q
  ep : ExceptionalPair x y
  deg : ∀ u : Vertex x y, (nb u).card = 4
  big : 12 < Fintype.card (Vertex x y)

def Close (u v : Vertex x y) : Prop := u ≠ v ∧ Share 3 u v

def Line (u v w : Vertex x y) : Prop :=
  ∀ z, Edge w z ↔ ¬ (Edge u z ↔ Edge v z)

def Mate (u v : Vertex x y) : Prop := ∃ w, Line u v w

noncomputable def nearSet (u : Vertex x y) := Finset.univ.filter (Close u)
noncomputable def mates (u : Vertex x y) := Finset.univ.filter (Mate u)

@[simp] theorem mem_near : v ∈ nearSet u ↔ Close u v := by simp [nearSet]
@[simp] theorem mem_mates : v ∈ mates u ↔ Mate u v := by simp [mates]

theorem Close.flip (h : Close u v) : Close v u := ⟨h.1.symm,share_sym h.2⟩
omit [Fintype Q] in
theorem Line.swap (h : Line u v w) : Line v u w := by intro a; have := h a; tauto
omit [Fintype Q] in
theorem Line.turn (h : Line u v w) : Line u w v := by intro a; have := h a; tauto
theorem Line.unique (h : Line u v w) (k : Line u v z) : w = z := by
  apply nb_inj
  ext a
  rw [mem_nb,mem_nb,h a,k a]
omit [Fintype Q] in
theorem Line.mate (h : Line u v w) : Mate u v := ⟨w,h⟩
omit [Fintype Q] in
theorem Mate.flip (h : Mate u v) : Mate v u := ⟨_,h.choose_spec.swap⟩

theorem delta_test (a b i : Vertex x y) :
    i ∈ (nb a \ nb b) ∪ (nb b \ nb a) ↔ ¬ (Edge a i ↔ Edge b i) := by
  simp only [Finset.mem_union,Finset.mem_sdiff,mem_nb]
  tauto

theorem delta_card (a b : Vertex x y) :
    ((nb a \ nb b) ∪ (nb b \ nb a)).card + 2 * (nb a ∩ nb b).card =
      (nb a).card + (nb b).card := by
  have d : Disjoint (nb a \ nb b) (nb b \ nb a) := by
    rw [Finset.disjoint_left]
    exact fun _ h e => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp e).1
  have p := Finset.card_sdiff_add_card_inter (nb a) (nb b)
  have q := Finset.card_sdiff_add_card_inter (nb b) (nb a)
  rw [Finset.inter_comm] at q
  rw [Finset.card_union_of_disjoint d]
  omega

namespace Quartic
variable (G : Quartic x y)
include G

theorem maj : Fintype.card Q < 2 * cardSet (S_xy x y) := by
  have := G.ep.large
  omega

theorem close_size (h : Close u v) : (nb u ∩ nb v).card = 3 := by
  have p : 3 ≤ (nb u ∩ nb v).card := h.2
  by_contra k
  have a := Finset.eq_of_subset_of_card_le (s := nb u ∩ nb v)
    Finset.inter_subset_left (by rw [G.deg]; omega)
  have b := Finset.eq_of_subset_of_card_le (s := nb u ∩ nb v)
    Finset.inter_subset_right (by rw [G.deg]; omega)
  exact h.1 (nb_inj (a.symm.trans b))

theorem mate_size (h : Mate u v) : (nb u ∩ nb v).card = 2 := by
  obtain ⟨w,hw⟩ := h
  have e : (nb u \ nb v) ∪ (nb v \ nb u) = nb w := by
    ext i; rw [delta_test,mem_nb,hw i]
  have d := delta_card u v
  rw [e,G.deg,G.deg,G.deg] at d
  omega

theorem mate_ne (h : Mate u v) : u ≠ v := by
  intro e
  have k := G.mate_size h
  rw [e,Finset.inter_self,G.deg] at k
  contradiction

theorem separate (h : Close u v) (m : Mate u v) : False := by
  have := G.mate_size m
  have := G.close_size h
  omega

theorem split (ne : u ≠ v) (h : Masked u v) : Close u v ∨ Mate u v := by
  obtain ⟨w,hw⟩ := h
  by_cases high : Share 3 u v
  · exact Or.inl ⟨ne,high⟩
  have sub : (nb u \ nb v) ∪ (nb v \ nb u) ⊆ nb w := by
    intro z hz
    rw [delta_test] at hz
    rw [mem_nb]
    exact Classical.byContradiction fun e => hz (hw z e)
  have d := delta_card u v
  rw [G.deg,G.deg] at d
  unfold Share at high
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [G.deg]; omega)
  refine Or.inr ⟨w,fun z => ?_⟩
  rw [← mem_nb,← eq,delta_test]

/-- A component of at most three rows everywhere cannot meet every
block from the four neighbours of the base vertex. -/
theorem no_tiny (small : ∀ i : Vertex x y, ∃ D : Finset (Vertex x y),
    D.card ≤ 3 ∧ i ∈ D ∧ ∀ j ∈ D, ∀ k, Masked j k → k ∈ D) : False := by
  choose D size start stay using small
  have closed (i j k : Vertex x y) (h : Block j k) : j ∈ D i ↔ k ∈ D i := by
    unfold Block at h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel a b m =>
      obtain ⟨t,ht⟩ := m
      exact ⟨fun h => stay _ _ h _ ⟨t,ht⟩,fun h => stay _ _ h _ ⟨t,fun z hz => (ht z hz).symm⟩⟩
  obtain ⟨B,hB⟩ := binary_quotient G.maj
  let o := cls x y 1
  have cover : Finset.univ ⊆ (nb o).biUnion D := by
    intro i _
    obtain ⟨t,ht,hf⟩ := B.hits_all G.obs G.ep.proper (B.lab i)
    refine Finset.mem_biUnion.mpr ⟨cls x y t,?_,(closed _ _ _
      ((hB _ i).mp ((B.project t).trans ht))).mp (start _)⟩
    unfold o
    rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]
  have h := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul _ D 3 (fun i _ => size i))
  rw [Finset.card_univ,G.deg] at h
  exact G.big.not_ge h

end Quartic
end MoufangAssoc.Research
