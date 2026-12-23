import Quartic

/-! # Counting the pairs with three common neighbours -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

noncomputable def links (D : Finset (Vertex x y)) :=
  (D ×ˢ D).filter (fun p => Close p.1 p.2)

@[simp] theorem mem_links {D : Finset (Vertex x y)} {p : Vertex x y × Vertex x y} :
    p ∈ links D ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ Close p.1 p.2 := by
  simp [links,and_assoc]

theorem links_even (D : Finset (Vertex x y)) : Even (links D).card := by
  let P := fun z : Vertex x y × Vertex x y => z ∈ links D
  let f : {z // P z} → {z // P z} := fun z =>
    ⟨z.val.swap,by
      obtain ⟨a,b,c⟩ := mem_links.mp z.property
      exact mem_links.mpr ⟨b,a,c.flip⟩⟩
  have h : Function.Involutive f := fun _ => rfl
  have hp : (h.toPerm f) ^ 2 ^ 1 = 1 := by
    rw [pow_one,pow_two]; exact Equiv.ext h
  rw [← Fintype.card_coe,even_iff_two_dvd]
  by_contra hn
  obtain ⟨z,hz⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hn hp
  exact (mem_links.mp z.property).2.2.1
    (congrArg (fun a : {z // P z} => a.val.2) hz)

theorem links_sum (D : Finset (Vertex x y)) :
    (links D).card = ∑ u ∈ D, (nearSet u ∩ D).card := by
  unfold links
  rw [Finset.card_filter,Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.card_filter]
  congr 1
  ext
  simp [and_comm]

theorem overlap_count (u : Vertex x y) (D : Finset (Vertex x y)) :
    ∑ z ∈ nb u, (D ∩ nb z).card = ∑ v ∈ D, (nb u ∩ nb v).card := by
  have cnt (a : Vertex x y) (B : Finset (Vertex x y)) :
      (B ∩ nb a).card = ∑ b ∈ B, if Edge a b then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext; simp
  simp_rw [cnt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [edge_swap]

namespace Quartic
variable (G : Quartic x y)
include G

theorem near_le (i j : Vertex x y) : (nearSet i).card ≤ (nearSet j).card := by
  obtain ⟨f,g,hf,hg,e,h⟩ := edge_transitive G.maj i j
  rw [← e]
  refine Finset.card_le_card_of_injOn f ?_ hf.injOn
  intro t ht
  obtain ⟨ne,share⟩ := mem_near.mp ht
  exact mem_near.mpr ⟨hf.ne ne,share_map _ _ hg h share⟩

theorem uniform (i j : Vertex x y) : (nearSet i).card = (nearSet j).card :=
  (G.near_le i j).antisymm (G.near_le j i)

theorem links_le (i j : Vertex x y) : (links (nb i)).card ≤ (links (nb j)).card := by
  obtain ⟨f,g,hf,hg,e,h⟩ := edge_transitive G.maj i j
  rw [← e]
  refine Finset.card_le_card_of_injOn (Prod.map g g) ?_ (Function.Injective.prodMap hg hg).injOn
  intro p hp
  obtain ⟨a,b,ne,share⟩ := mem_links.mp hp
  exact mem_links.mpr ⟨(mem_nb _ _).mpr (h _ _ ((mem_nb _ _).mp a)),
    (mem_nb _ _).mpr (h _ _ ((mem_nb _ _).mp b)),hg.ne ne,
    share_map g f hf (fun _ _ k => edge_rev (h _ _ (edge_rev k))) share⟩

theorem inside (i : Vertex x y) : (links (nb i)).card = 3 * (nearSet i).card := by
  let F := fun u z : Vertex x y => (nearSet u ∩ nb z).card
  have row (u : Vertex x y) :
      (∑ z, if Edge u z then F u z else 0) = 3 * (nearSet i).card := by
    rw [← Finset.sum_filter]
    change (∑ z ∈ nb u, (nearSet u ∩ nb z).card) = _
    rw [overlap_count,Finset.sum_congr rfl (fun v hv => G.close_size (mem_near.mp hv)),
        Finset.sum_const,smul_eq_mul,G.uniform u i,Nat.mul_comm]
  have col (z : Vertex x y) :
      (∑ u, if Edge u z then F u z else 0) = (links (nb i)).card := by
    have eq := (G.links_le z i).antisymm (G.links_le i z)
    rw [← eq,links_sum]
    simp_rw [edge_swap _ z]
    rw [← Finset.sum_filter]
    rfl
  have eq := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u z => if Edge u z then F u z else 0)
  simp_rw [row,col,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨i⟩) eq.symm

theorem capacity (u : Vertex x y) :
    3 * (nearSet u).card + 2 * (mates u).card ≤ 12 := by
  let D := nearSet u ∪ mates u
  have dis : Disjoint (nearSet u) (mates u) := by
    rw [Finset.disjoint_left]
    exact fun _ a b => G.separate (mem_near.mp a) (mem_mates.mp b)
  have each (z : Vertex x y) (h : z ∈ nb u) : (D ∩ nb z).card ≤ 3 := by
    have p : D ∩ nb z ⊆ (nb z).erase u := by
      intro v hv
      obtain ⟨hv,hz⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_erase.mpr ⟨?_,hz⟩
      rcases Finset.mem_union.mp hv with a|b
      · exact (mem_near.mp a).1.symm
      · exact (G.mate_ne (mem_mates.mp b)).symm
    apply (Finset.card_le_card p).trans
    rw [Finset.card_erase_of_mem ((mem_nb _ _).mpr (edge_rev ((mem_nb _ _).mp h))),G.deg]
  have tot := Finset.sum_le_sum (s := nb u) each
  rw [overlap_count,Finset.sum_const,smul_eq_mul,G.deg] at tot
  unfold D at tot
  rw [Finset.sum_union dis,Finset.sum_congr rfl (fun v hv => G.close_size (mem_near.mp hv)),
    Finset.sum_congr (s₁ := mates u) rfl (fun v hv => G.mate_size (mem_mates.mp hv)),
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at tot
  omega

end Quartic
end MoufangAssoc.Research
