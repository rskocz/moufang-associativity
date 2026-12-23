import DeltaFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

theorem no_fixed_one (p : PairMove x y) {D : Finset (Vertex x y)}
    (sub : D ⊆ p.f.support) (stable : ∀ i ∈ D, p.f i ∈ D) : D.card ≠ 1 := by
  intro h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have a : i ∈ D := by simp [hi]
  exact Perm.mem_support.mp (sub a) (by simpa [hi] using stable i a)
namespace Pent
variable (G : Pent x y)
include G

theorem noT_even (h : ∀ i j : Vertex x y, ¬Tight i j) (p : PairMove x y)
    (s : p.f.support.card = 4) (t : Vertex x y) :
    (p.f.support ∩ nb t).card % 2 = 0 := by
  by_cases e : p.g t = t
  · have b := fun i => p.col i t
    simp only [e] at b
    have l := no_fixed_one p (D := p.f.support ∩ nb t) Finset.inter_subset_left
      (fun i hi => Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr (Finset.mem_inter.mp hi).1,
        (b i).mpr (Finset.mem_inter.mp hi).2⟩)
    have r := no_fixed_one p (D := p.f.support \ nb t) Finset.sdiff_subset
      (fun i hi => Finset.mem_sdiff.mpr ⟨Perm.apply_mem_support.mpr (Finset.mem_sdiff.mp hi).1,
        mt (b i).mp (Finset.mem_sdiff.mp hi).2⟩)
    have := Finset.card_sdiff_add_card_inter p.f.support (nb t)
    omega
  · have e' : p.f.support ∩ nb t = nb t \ nb (p.g t) := by
      rw [G.noT_supp h p (by omega) t e]
      ext; simp only [Finset.mem_inter,mem_diffN,Finset.mem_sdiff]; tauto
    rw [e']
    have := G.noT_size h p (by omega) t e
    unfold diffN at this
    have a := delta_card t (p.g t)
    have b := Finset.card_sdiff_add_card_inter (nb t) (nb (p.g t))
    rw [G.deg,G.deg] at a
    rw [G.deg] at b
    omega

theorem has_tight : ∃ i j : Vertex x y, Tight i j := by
  by_contra! h
  obtain ⟨p,ne,sub⟩ := G.local_move
  obtain ⟨z,hz⟩ := p.other_moves ne
  let o := cls x y 1
  have small := (Finset.card_le_card sub).trans (G.deg _).le
  have e := G.noT_supp h p small z hz
  have card : p.f.support.card = 4 := by rw [e,G.noT_size h p small z hz]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (nb o \ p.f.support).card = 1 by
    rw [Finset.card_sdiff_of_subset sub,G.deg,card])
  obtain ⟨u,hu⟩ := ne
  obtain ⟨r,hr⟩ := PrimeGraph.pair_move G.maj a u
  change r.val.1 a = u at hr
  let q : PairMove x y := r
  change q.f a = u at hr
  have lift : diffN (q.g z) (q.g (p.g z)) = (nb (q.g o)).erase u := by
    ext i
    obtain ⟨j,rfl⟩ := q.f.surjective i
    have d : (j ∈ nb o ∧ j ∉ diffN z (p.g z)) ↔ j = a := by
      rw [← e,← Finset.mem_sdiff,ha,Finset.mem_singleton]
    have b : j ∈ diffN z (p.g z) → j ∈ nb o := fun t => sub (e.symm ▸ t)
    rw [mem_diffN,q.col,q.col,← mem_diffN,Finset.mem_erase,← hr,q.f.injective.ne_iff,q.col]
    tauto
  have ua : u ∈ nb (q.g o) := by
    rw [← hr,q.col]
    exact (Finset.mem_sdiff.mp (show a ∈ nb o \ p.f.support by simp [ha])).1
  have count := meet_diffN (q.g z) (q.g (p.g z)) p.f.support
  have cut : p.f.support ∩ diffN (q.g z) (q.g (p.g z)) =
      (p.f.support ∩ nb (q.g o)).erase u := by rw [lift]; ext; simp; tauto
  rw [cut,Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hu,ua⟩)] at count
  have pos := Finset.card_pos.mpr (show (p.f.support ∩ nb (q.g o)).Nonempty from
    ⟨u,Finset.mem_inter.mpr ⟨hu,ua⟩⟩)
  have a1 := G.noT_even h p card (q.g z)
  have a2 := G.noT_even h p card (q.g (p.g z))
  have a3 := G.noT_even h p card (q.g o)
  omega
end Pent
end MoufangAssoc.Research
