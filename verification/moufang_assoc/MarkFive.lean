import PinFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y} {s : Bool}

theorem pin_map (p : PairMove x y) (h : Pin s i a) : Pin s (p.f i) (p.g a) := by
  intro c d e
  obtain ⟨u,rfl⟩ := p.g.surjective c
  obtain ⟨v,rfl⟩ := p.g.surjective d
  simp only [mem_exits,p.row] at e
  have l := h u v (mem_exits.mpr ⟨e.1,e.2.1,(tight_respected p.dual _ _).mp e.2.2⟩)
  rw [← l]; split <;> rfl

structure Mark (x y : Q) (s : Bool) extends Pent x y where
  pt : Perm (Vertex x y)
  pin : ∀ i, Pin s i (pt i)
  many : s = false → ∀ i : Vertex x y, 3 ≤ (star5 i).card

namespace Pent
variable (G : Pent x y)
include G

theorem marks : ∃ s, Nonempty (Mark x y s) := by
  let o := cls x y 1
  obtain ⟨s,a,h,large⟩ : ∃ s a, Pin s o a ∧ (s = false → ∀ i : Vertex x y, 3 ≤ (star5 i).card) := by
    rcases G.pin_exists o with ⟨a,h⟩|⟨⟨a,h⟩,l⟩
    · exact ⟨true,a,h,by simp⟩
    · exact ⟨false,a,h,fun _ i => l.trans (G.size_eq o i).le⟩
  have ex (i : Vertex x y) : ∃ b, Pin s i b := by
    obtain ⟨p,hp⟩ := PrimeGraph.pair_move G.maj o i
    change PairMove.f p o = i at hp
    exact ⟨PairMove.g p a,hp ▸ pin_map p h⟩
  choose f hf using ex
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨p,hp⟩ := PrimeGraph.pair_move G.maj a t
    let q := PairMove.dual p
    obtain ⟨c,d,e⟩ := G.boundary (q.f o)
    exact ⟨q.f o,((hf _ c d e).symm.trans (pin_map q h c d e)).trans hp⟩
  exact ⟨s,⟨G,Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto),hf,large⟩⟩
end Pent

namespace Mark
variable (M : Mark x y s)
theorem act (p : PairMove x y) (i : Vertex x y) : M.pt (p.f i) = p.g (M.pt i) := by
  obtain ⟨a,b,h⟩ := M.boundary (p.f i)
  exact ((M.pin _ _ _ h).symm.trans (pin_map p (M.pin i) _ _ h))

theorem at_pt (i : Vertex x y) : M.pt i ∈ nb i ↔ s = true := by
  obtain ⟨a,b,h⟩ := M.boundary i
  rw [← M.pin i _ _ h]
  split
  · exact iff_of_true (mem_exits.mp h).1 ‹_›
  · exact iff_of_false (mem_exits.mp h).2.1 ‹_›

theorem split_at (h : a ∈ nb i) (k : b ∉ nb i) (e : b ∈ star5 a) :
    (if s then a else b) = M.pt i := by
  exact M.pin i a b (mem_exits.mpr ⟨h,k,(mem_star5.mp e).resolve_left fun t => k (t ▸ h)⟩)

noncomputable def core (i : Vertex x y) :=
  if s then (nb i).erase (M.pt i) else insert (M.pt i) (nb i)

theorem core_size (i : Vertex x y) : (M.core i).card = if s then 4 else 6 := by
  unfold core; split
  · rw [Finset.card_erase_of_mem ((M.at_pt i).mpr ‹_›),M.deg]
  · rw [Finset.card_insert_of_notMem (mt (M.at_pt i).mp ‹_›),M.deg]

theorem except (i : Vertex x y) : M.pt i ∈ M.core i ↔ s = false := by
  unfold core; split <;> simp_all

theorem ordinary (h : a ≠ M.pt i) : a ∈ M.core i ↔ a ∈ nb i := by
  unfold core; split <;> simp [h]

theorem whole (h : a ∈ M.core i) : star5 a ⊆ M.core i := by
  intro b k
  by_contra e
  by_cases t : s = true
  · rw [core,ite_eq_left t,Finset.mem_erase] at h e
    by_cases n : b ∈ nb i
    · have q : b = M.pt i := Classical.byContradiction (fun l => e ⟨l,n⟩)
      obtain ⟨r,z,l⟩ := M.boundary i
      have f := M.pin _ _ _ l
      rw [ite_eq_left t] at f
      have r' := M.star_step k (show z ∈ star5 b by
        rw [q,← f]; exact mem_star5.mpr (Or.inr (mem_exits.mp l).2.2))
      exact h.1 ((ite_eq_left t).symm.trans (M.split_at h.2 (mem_exits.mp l).2.1 r'))
    exact h.1 ((ite_eq_left t).symm.trans (M.split_at h.2 n k))
  · rw [core,ite_eq_right t,Finset.mem_insert] at h e
    have n : b ∉ nb i := fun l => e (Or.inr l)
    have ne : b ≠ M.pt i := fun l => e (Or.inl l)
    rcases h with q|l
    · obtain ⟨r,z,l⟩ := M.boundary i
      have f := M.pin _ _ _ l
      rw [ite_eq_right t] at f
      have eq : a = z := q.trans f.symm
      have r' := M.star_step (show a ∈ star5 r by
        rw [eq]; exact mem_star5.mpr (Or.inr (mem_exits.mp l).2.2)) k
      exact ne ((ite_eq_right t).symm.trans (M.split_at (mem_exits.mp l).1 n r'))
    exact ne ((ite_eq_right t).symm.trans (M.split_at l n k))
end Mark
end MoufangAssoc.Research
