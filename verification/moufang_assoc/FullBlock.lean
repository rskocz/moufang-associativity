import ChangeSpread
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

variable {r : ℕ}
variable (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (big : 3*r < Fintype.card (Vertex x y))

variable {i j : Vertex x y}
include deg in
theorem Masked.high (m : Masked i j) : Share ((r+1)/2) i j := by
  obtain ⟨u,h⟩ := m
  have sub : diffN i j ⊆ nb u := by
    intro a ha
    rw [mem_nb]
    exact Classical.byContradiction fun e => (delta_test _ _ _).mp ha (h _ e)
  have l := Finset.card_le_card sub
  rw [deg] at l
  have e := delta_card i j
  rw [deg,deg] at e
  unfold Share
  unfold diffN at l
  omega

include deg big in
theorem joint_shift (z w : Q) :
    ∃ s, Assoc x y s ∧ Assoc x y (s*z) ∧ Assoc x y (s*w) := by
  let o := cls x y 1
  let A := nb o ∪ nb (cls x y z) ∪ nb (cls x y w)
  have l : A.card ≤ 3*r := by
    have b := Finset.card_union_le (nb o) (nb (cls x y z))
    have c := Finset.card_union_le (nb o ∪ nb (cls x y z)) (nb (cls x y w))
    rw [deg,deg] at b
    rw [deg] at c
    unfold A; omega
  obtain ⟨i,h⟩ : ∃ i, i ∉ A := by
    by_contra! n
    have p := Finset.card_le_card (show Finset.univ ⊆ A from fun i _ => n i)
    rw [Finset.card_univ] at p
    omega
  obtain ⟨s,rfl⟩ := cls_onto _ _ i
  simp only [A,o,Finset.mem_union,mem_nb,not_or,base_ok] at h
  exact ⟨s,h.1.1,(pair_ok h.1.1).mp (mt (edge_swap _ _).mp h.1.2),
    (pair_ok h.1.1).mp (mt (edge_swap _ _).mp h.2)⟩

include hm deg big
theorem Changed.block (hs : Assoc x y s) (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    (d : Changed x y s z) (path : Block (cls x y z) (cls x y w)) : Changed x y s w := by
  have const {c d : Q} (e : cls x y c = cls x y d) :
      Changed x y s c ↔ Changed x y s d := by unfold Changed Detect; rw [e]
  have chain {i j : Vertex x y} (p : Block i j) :
      Changed x y s (rep i) ↔ Changed x y s (rep j) := by
    unfold Block at p
    induction p with
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
    | rel i j e =>
      have edge : Share ((r+1)/2) (cls x y (rep i)) (cls x y (rep j)) := by
        rw [cls_rep,cls_rep]; exact e.high deg
      exact ⟨fun g => g.propagate hm deg big hs large edge,
        fun g => g.propagate hm deg big hs large (share_sym edge)⟩
  exact (const (cls_rep _)).mp ((chain path).mp ((const (cls_rep _)).mpr d))

theorem SplitRows.total_failure (D : SplitRows x y a b)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y)) (e : i ∈ D.spots)
    (p : Block i j) : j ∈ nb (cls x y 1) := by
  obtain ⟨z,rfl⟩ := cls_onto _ _ i
  obtain ⟨w,rfl⟩ := cls_onto _ _ j
  obtain ⟨s,hs,sz,sw⟩ := joint_shift deg big z w
  have m := detect_changed (assoc_inv_right hs) D.same
    (show Detect x y a b z from (delta_test _ _ _).mp e) (by simpa using sz)
  have n := (m.block hm deg big (assoc_inv_right hs) large p).not_good (assoc_inv_right hs)
  rw [mem_nb]
  by_contra h
  have hw := base_ok.mp h
  exact n (mem_good.mpr ⟨hw,inverse_rows hw sw⟩)
end MoufangAssoc.Research
