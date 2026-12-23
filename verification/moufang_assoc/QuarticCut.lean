import QuarticCycle

/-! # A cut in the two-regular graph loses at least one undirected edge -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

def NearClosed (D : Finset (Vertex x y)) : Prop :=
  ∀ i ∈ D, ∀ j, Close i j → j ∈ D

namespace TwoNear
variable (G : TwoNear x y)
include G

theorem gap (D : Finset (Vertex x y)) (h : ¬ NearClosed D) :
    (links D).card + 2 ≤ 2*D.card := by
  unfold NearClosed at h
  push Not at h
  obtain ⟨i,hi,j,hj,hout⟩ := h
  have e : nearSet i ∩ D ⊂ nearSet i :=
    ⟨Finset.inter_subset_left,fun sub => hout (Finset.mem_inter.mp (sub (mem_near.mpr hj))).2⟩
  have lt : (nearSet i ∩ D).card < 2 := (Finset.card_lt_card e).trans_eq (G.two i)
  have le (u : Vertex x y) (_ : u ∈ D) : (nearSet u ∩ D).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (G.two u).le
  have sum := Finset.sum_lt_sum le ⟨i,hi,lt⟩
  rw [← links_sum,Finset.sum_const,smul_eq_mul] at sum
  obtain ⟨k,hk⟩ := links_even D
  omega

theorem short (D : Finset (Vertex x y)) (non : D.Nonempty) (size : D.card ≤ 3) :
    ¬ NearClosed D := by
  intro h
  obtain ⟨u,hu⟩ := non
  obtain ⟨v,w,ne,e⟩ := Finset.card_eq_two.mp (G.two u)
  have a : Close u v := mem_near.mp (by rw [e]; simp)
  have b : Close u w := mem_near.mp (by rw [e]; simp)
  have hv := h _ hu _ a
  have hw := h _ hu _ b
  have eq : ({u,v,w} : Finset _) = D := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hu,hv,hw]
    · simpa [a.1,b.1,ne] using size
  have sub : nearSet v ⊆ D.erase v := by
    intro t ht
    have k := mem_near.mp ht
    exact Finset.mem_erase.mpr ⟨k.1.symm,h _ hv _ k⟩
  have ev := Finset.eq_of_subset_of_card_le sub (by rw [G.two,Finset.card_erase_of_mem hv]; omega)
  exact G.triangle a b (mem_near.mp (by rw [ev]; exact Finset.mem_erase.mpr ⟨ne.symm,hw⟩))

theorem same_side (D : Finset (Vertex x y)) (h : NearClosed D)
    {u v : Vertex x y} (s : Share 1 u v) (hu : u ∈ D) : v ∈ D := by
  by_contra hv
  obtain ⟨z,hz⟩ := Finset.card_pos.mp s
  simp only [Finset.mem_inter,mem_nb] at hz
  let A := nb z ∩ D
  let B := nb z \ D
  have ha : u ∈ A := Finset.mem_inter.mpr ⟨(mem_nb _ _).mpr (edge_rev hz.1),hu⟩
  have hb : v ∈ B := Finset.mem_sdiff.mpr ⟨(mem_nb _ _).mpr (edge_rev hz.2),hv⟩
  have cnt : B.card + A.card = 4 := (Finset.card_sdiff_add_card_inter _ _).trans (G.deg _)
  have pa := Finset.card_pos.mpr (show A.Nonempty from ⟨u,ha⟩)
  have pb := Finset.card_pos.mpr (show B.Nonempty from ⟨v,hb⟩)
  have ga := G.gap A (G.short A ⟨u,ha⟩ (by omega))
  have gb := G.gap B (G.short B ⟨v,hb⟩ (by omega))
  have sub : links (nb z) ⊆ links A ∪ links B := by
    intro p hp
    obtain ⟨i,j,e⟩ := mem_links.mp hp
    by_cases hi : p.1 ∈ D
    · exact Finset.mem_union_left _ (mem_links.mpr
        ⟨Finset.mem_inter.mpr ⟨i,hi⟩,Finset.mem_inter.mpr ⟨j,h _ hi _ e⟩,e⟩)
    · exact Finset.mem_union_right _ (mem_links.mpr
        ⟨Finset.mem_sdiff.mpr ⟨i,hi⟩,Finset.mem_sdiff.mpr ⟨j,fun k => hi (h _ k _ e.flip)⟩,e⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [G.six] at le
  omega

theorem proper_gap (D : Finset (Vertex x y)) (non : D.Nonempty) (size : D.card ≤ 8) :
    (links D).card + 2 ≤ 2*D.card := by
  apply G.gap
  intro h
  have same {i j : Vertex x y} (p : Relation.EqvGen (Share 1) i j) : i ∈ D ↔ j ∈ D := by
    induction p with
    | refl _ => rfl
    | rel _ _ e => exact ⟨G.same_side D h e,G.same_side D h (share_sym e)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  obtain ⟨i,hi⟩ := non
  have sub : Finset.univ ⊆ D := fun j _ => (same (G.connected i j)).mp hi
  have le := Finset.card_le_card sub
  rw [Finset.card_univ] at le
  have := G.big
  omega

theorem no_thin {u v : Vertex x y} (e : Close u v) (m : Masked u v) : False := by
  obtain ⟨w,hw⟩ := m
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (nb u \ nb v).card by
    have h := Finset.card_sdiff_add_card_inter (nb u) (nb v)
    rw [G.close_size e,G.deg] at h
    omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (nb v \ nb u).card by
    have h := Finset.card_sdiff_add_card_inter (nb v) (nb u)
    rw [G.close_size e.flip,G.deg] at h
    omega)
  simp only [Finset.mem_sdiff,mem_nb] at ha hb
  have aw : Edge w a := by
    by_contra h
    exact ha.2 ((hw a h).mp ha.1)
  have bw : Edge w b := by
    by_contra h
    exact hb.2 ((hw b h).mpr hb.1)
  let A := nb a
  let B := nb b
  have ua : u ∈ A := (mem_nb _ _).mpr (edge_rev ha.1)
  have vb : v ∈ B := (mem_nb _ _).mpr (edge_rev hb.1)
  have wAB : w ∈ A ∩ B := Finset.mem_inter.mpr
    ⟨(mem_nb _ _).mpr (edge_rev aw),(mem_nb _ _).mpr (edge_rev bw)⟩
  have sum := Finset.card_union_add_card_inter A B
  have sa : A.card = 4 := G.deg _
  have sb : B.card = 4 := G.deg _
  have gu := G.proper_gap (A ∪ B) ⟨u,Finset.mem_union_left _ ua⟩ (by omega)
  have gi := G.proper_gap (A ∩ B) ⟨w,wAB⟩ (by omega)
  have eq : links A ∩ links B = links (A ∩ B) := by
    ext p; simp only [Finset.mem_inter,mem_links]; tauto
  have strict : links A ∪ links B ⊂ links (A ∪ B) := by
    constructor
    · intro p hp
      simp only [Finset.mem_union,mem_links] at hp ⊢
      tauto
    · intro sub
      have h := sub ((mem_links (p := (u,v))).mpr
        ⟨Finset.mem_union_left _ ua,Finset.mem_union_right _ vb,e⟩)
      rcases Finset.mem_union.mp h with h|h
      · exact ha.2 (edge_rev ((mem_nb _ _).mp (mem_links.mp h).2.1))
      · exact hb.2 (edge_rev ((mem_nb _ _).mp (mem_links.mp h).1))
  have lt := Finset.card_lt_card strict
  have tot := Finset.card_union_add_card_inter (links A) (links B)
  rw [eq,show (links A).card = 6 from G.six _,show (links B).card = 6 from G.six _] at tot
  omega

end TwoNear
end MoufangAssoc.Research
