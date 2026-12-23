import ExitCount

/-! # When two neighbourhoods exchange a single point -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {a b c d : Vertex x y} {H : Vertex x y → Vertex x y → Prop}

structure Trade (u v a b : Vertex x y) : Prop where
  left : a ∈ nb u
  right : b ∈ nb v
  miss : a ∉ nb v
  out : b ∉ nb u
  same : ∀ i, (i ∈ nb u ∧ i ≠ a) ↔ (i ∈ nb v ∧ i ≠ b)

theorem Trade.flip (h : Trade u v a b) : Trade v u b a :=
  ⟨h.right,h.left,h.out,h.miss,fun i => (h.same i).symm⟩

theorem Trade.core (h : Trade u v a b) (i : Vertex x y) :
    i ∈ nb u ∩ nb v ↔ i ∈ nb u ∧ i ≠ a := by
  rw [Finset.mem_inter]
  exact ⟨fun e => ⟨e.1,fun k => h.miss (k ▸ e.2)⟩,fun e => ⟨e.1,((h.same i).mp e).1⟩⟩

noncomputable def corner (H : Vertex x y → Vertex x y → Prop) (i a b : Vertex x y) :=
  (exits H i).filter fun p => p.1 = a ∨ p.2 = b

theorem Trade.lower (h : Trade u v a b) (sym : ∀ i j, H i j → H j i)
    (irr : ∀ i, ¬ H i i) :
    (rim H a).card + (rim H b ∩ (nb u ∩ nb v)).card ≤
      (corner H u a b).card + (rim H a ∩ (nb u ∩ nb v)).card := by
  let L := ({a} : Finset _) ×ˢ (rim H a \ (nb u ∩ nb v))
  let R := (rim H b ∩ (nb u ∩ nb v)) ×ˢ ({b} : Finset _)
  have sub : L ∪ R ⊆ corner H u a b := by
    rintro ⟨j,k⟩ hk
    rcases Finset.mem_union.mp hk with e|e
    · simp only [L,Finset.mem_product,Finset.mem_singleton,Finset.mem_sdiff,mem_rim,h.core] at e
      obtain ⟨rfl,hk,hk'⟩ := e
      exact Finset.mem_filter.mpr ⟨mem_exits.mpr ⟨h.left,
        fun z => hk' ⟨z,fun m => irr _ (m ▸ hk)⟩,hk⟩,Or.inl rfl⟩
    · simp only [R,Finset.mem_product,Finset.mem_singleton,Finset.mem_inter,mem_rim] at e
      obtain ⟨⟨hj,hj',_⟩,rfl⟩ := e
      exact Finset.mem_filter.mpr ⟨mem_exits.mpr ⟨hj',h.out,sym _ _ hj⟩,Or.inr rfl⟩
  have dis : Disjoint L R := by
    rw [Finset.disjoint_left]
    rintro ⟨j,k⟩ hl hr
    have e := Finset.mem_singleton.mp (Finset.mem_product.mp hl).1
    exact ((h.core j).mp (Finset.mem_inter.mp (Finset.mem_product.mp hr).1).2).2 e
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at le
  simp only [L,R,Finset.card_product,Finset.card_singleton,one_mul,mul_one] at le
  have := Finset.card_sdiff_add_card_inter (rim H a) (nb u ∩ nb v)
  omega

theorem Trade.cross (h : Trade u v a b) (sym : ∀ i j, H i j → H j i) (irr : ∀ i, ¬ H i i)
    (size : ∀ i j, (exits H i).card = (rim H j).card) (e : (c,d) ∈ exits H u) :
    c = a ∨ d = b := by
  have le := h.lower sym irr
  have ge := h.flip.lower sym irr
  rw [Finset.inter_comm (nb v) (nb u)] at ge
  have s := Finset.card_le_card (show corner H v b a ⊆ exits H v from Finset.filter_subset _ _)
  rw [size v b] at s
  have eq := Finset.eq_of_subset_of_card_le
    (show corner H u a b ⊆ exits H u from Finset.filter_subset _ _) (by rw [size u a]; omega)
  exact (Finset.mem_filter.mp (eq.symm ▸ e : (c,d) ∈ corner H u a b)).2

theorem tight_respected : Respected (Tight (x := x) (y := y)) := by
  intro p i j
  unfold Tight
  rw [p.score,p.f.injective.ne_iff]

namespace Pent
variable (G : Pent x y)
include G

theorem exit_size (i j : Vertex x y) : (exits Tight i).card = (rim Tight j).card := by
  have := exits_count G.maj tight_respected G.deg (l := 4) (fun _ _ h => h.2) i
  rw [← rim_uniform G.maj tight_respected i j]
  omega

theorem trade (h : Tight u v) : ∃ a b, Trade u v a b := by
  have diff {i j : Vertex x y} (e : Tight i j) : ∃ z, nb i \ nb j = {z} := by
    apply Finset.card_eq_one.mp
    have d := Finset.card_sdiff_add_card_inter (nb i) (nb j)
    rw [G.deg,e.2] at d
    omega
  obtain ⟨a,ha⟩ := diff h
  obtain ⟨b,hb⟩ := diff h.flip
  have x1 := Finset.mem_sdiff.mp (show a ∈ nb u \ nb v by simp [ha])
  have x2 := Finset.mem_sdiff.mp (show b ∈ nb v \ nb u by simp [hb])
  refine ⟨a,b,x1.1,x2.1,x1.2,x2.2,fun t => ?_⟩
  have l : (t ∈ nb u ∧ t ∉ nb v) ↔ t = a := by rw [← Finset.mem_sdiff,ha,Finset.mem_singleton]
  have r : (t ∈ nb v ∧ t ∉ nb u) ↔ t = b := by rw [← Finset.mem_sdiff,hb,Finset.mem_singleton]
  tauto

theorem cross (h : Trade u v a b) (e : (c,d) ∈ exits Tight u) : c = a ∨ d = b :=
  h.cross (fun _ _ k => k.flip) (fun _ k => k.1 rfl) G.exit_size e
end Pent
end MoufangAssoc.Research
