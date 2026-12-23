import DetectCap

/-! # Strict overlap and order restrictions at every degree -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] {x y a b s t z : Q}

variable [Fintype Q] {i j u v : Vertex x y}

/-- A pair of distinct rows with equal inverse rows. -/
structure SplitRows (x y a b : Q) : Prop where
  same : cls x y a⁻¹ = cls x y b⁻¹
  apart : cls x y a ≠ cls x y b

namespace SplitRows
variable (D : SplitRows x y a b)
noncomputable def spots (_ : SplitRows x y a b) := diffN (cls x y a) (cls x y b)

theorem to_base : D.spots ⊆ nb (cls x y 1) := by
  intro z hz
  obtain ⟨w,rfl⟩ := cls_onto _ _ z
  exact (mem_nb _ _).mpr (detect_place D.same ((delta_test _ _ _).mp hz))

variable {r : ℕ} (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))
include deg in
theorem two : 2 ≤ D.spots.card := by
  have p := delta_card (cls x y a) (cls x y b)
  rw [deg,deg] at p
  have pos : D.spots.Nonempty := by
    by_contra h
    apply D.apart; apply nb_inj
    ext z
    exact Classical.byContradiction fun e => h ⟨z,(mem_diffN _ _ _).mpr e⟩
  have h := Finset.card_pos.mpr pos
  unfold spots diffN at *
  omega

include hm deg in
theorem low (mem : i ∈ D.spots) :
    Fintype.card (Vertex x y) + 2*(nb (cls x y 1) ∩ nb i).card ≤ 4*r := by
  obtain ⟨w,rfl⟩ := cls_onto _ _ i
  exact detect_light hm deg D.same ((delta_test _ _ _).mp mem)

include hm deg in
theorem outside (hi : i ∉ nb (cls x y 1)) (mem : j ∈ D.spots) (no : j ∉ nb i) :
    Fintype.card (Vertex x y) + 2*(nb (cls x y 1) ∩ nb i).card ≤ 4*r := by
  obtain ⟨s,rfl⟩ := cls_onto _ _ i
  obtain ⟨w,rfl⟩ := cls_onto _ _ j
  rw [mem_nb] at hi no
  have hs := base_ok.mp hi
  exact (detect_cap hm deg hs D.same ((delta_test _ _ _).mp mem) ((pair_ok hs).mp no)).1

include hm deg D in
theorem strict_order : Fintype.card (Vertex x y) + 2 ≤ 4*r := by
  by_contra n
  have low (i) (h : i ∈ D.spots) (v) (e : v ∈ nb i) : v ∉ nb (cls x y 1) := by
    intro a'
    have := D.low hm deg h
    have l := Finset.card_pos.mpr (show (nb (cls x y 1) ∩ nb i).Nonempty from
      ⟨v,Finset.mem_inter.mpr ⟨a',e⟩⟩)
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (D.two deg)
  have sub : nb i ⊆ nb j := by
    intro v hv
    by_contra h
    have p := D.outside hm deg (low i hi v hv) hj (mt nb_swap.mp h)
    have l := Finset.card_pos.mpr (show (nb (cls x y 1) ∩ nb v).Nonempty from
      ⟨i,Finset.mem_inter.mpr ⟨D.to_base hi,nb_swap.mp hv⟩⟩)
    omega
  exact ne (nb_inj (Finset.eq_of_subset_of_card_le sub (by rw [deg,deg])))

include hm deg big in
theorem proper : D.spots.card < r := by
  by_contra! le
  have all := Finset.eq_of_subset_of_card_le D.to_base (by rw [deg]; exact le)
  let o := cls x y 1
  obtain ⟨q,hq⟩ := PrimeGraph.pair_move hm (cls x y a) o
  let p : PairMove x y := q
  change p.f (cls x y a) = o at hq
  let v := p.f (cls x y b)
  have ne : o ≠ v := hq ▸ p.f.injective.ne D.apart
  have score : r ≤ 2*(nb (cls x y 1) ∩ nb v).card := by
    have a' : D.spots.card ≤ r := (Finset.card_le_card D.to_base).trans (deg _).le
    have b' := delta_card (cls x y a) (cls x y b)
    rw [deg,deg] at b'
    change r ≤ 2*(nb o ∩ nb (p.f (cls x y b))).card
    rw [← hq,p.score]
    unfold spots diffN at a'
    omega
  by_cases t : v ∈ nb (cls x y 1)
  · have k := D.low hm deg (show v ∈ D.spots by rwa [all])
    omega
  have sub : nb (cls x y 1) ⊆ nb v := by
    intro i hi
    by_contra e
    have k := D.outside hm deg t (show i ∈ D.spots by rwa [all]) e
    omega
  exact ne (nb_inj (Finset.eq_of_subset_of_card_le sub (by rw [deg,deg])))

end SplitRows
end MoufangAssoc.Research
