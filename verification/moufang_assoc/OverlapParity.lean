import FiveClasses

/-! # Odd intersections have even multiplicity at every degree

One may also restrict the count to a symmetric relation invariant
under every paired incidence permutation. In particular, this works
for the masked pairs alone, with no assumption of cyclic labels.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

/-- The relation need not be invariant under unrelated permutations
of the vertices. Its invariance under paired symmetries suffices. -/
theorem odd_layer (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (P : Vertex x y → Vertex x y → Prop) [DecidableRel P]
    (sym : ∀ i j, P i j → P j i) (free : ∀ i, ¬ P i i)
    (stable : ∀ f g : Equiv.Perm (Vertex x y),
      (∀ i j, Edge i j ↔ Edge (f i) (g j)) → ∀ i j, P i j → P (f i) (f j))
    (k : ℕ) (odd : Odd k) (weight : ∀ i j, P i j → (nb i ∩ nb j).card = k)
    (o : Vertex x y) : Even (Finset.univ.filter (P o)).card := by
  let D := fun i => Finset.univ.filter (P i)
  let A := fun z (p : Vertex x y × Vertex x y) => Edge p.1 z ∧ Edge p.2 z ∧ P p.1 p.2
  let S := fun z => Finset.univ.filter (A z)
  have le (i j : Vertex x y) : (D i).card ≤ (D j).card := by
    obtain ⟨p,hp⟩ := PrimeGraph.pair_move hm i j
    rw [← hp]
    refine Finset.card_le_card_of_injOn p.val.1 ?_ p.val.1.injective.injOn
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      stable _ _ p.property _ _ (Finset.mem_filter.mp ht).2⟩
  have le' (i j : Vertex x y) : (S i).card ≤ (S j).card := by
    obtain ⟨p,hp⟩ := PrimeGraph.pair_move hm i j
    let f := p.val.2
    have h (a b : Vertex x y) : Edge a b ↔ Edge (f a) (p.val.1 b) :=
      (edge_swap _ _).trans ((p.property b a).trans (edge_swap _ _))
    rw [← hp]
    refine Finset.card_le_card_of_injOn (Prod.map f f) ?_
      (Function.Injective.prodMap f.injective f.injective).injOn
    intro t ht
    obtain ⟨a,b,c⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h _ _).mp a,(h _ _).mp b,stable _ _ h _ _ c⟩
  have even : Even (S o).card := by
    let f : S o → S o := fun t => ⟨t.val.swap,by
      obtain ⟨a,b,c⟩ := (Finset.mem_filter.mp t.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,a,sym _ _ c⟩⟩
    have inv : Function.Involutive f := fun _ => rfl
    have hp : (inv.toPerm f) ^ 2 ^ 1 = 1 := by
      rw [pow_one,pow_two]; exact Equiv.ext inv
    rw [← Fintype.card_coe,even_iff_two_dvd]
    by_contra hn
    obtain ⟨t,ht⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hn hp
    have eq : t.val.1 = t.val.2 := congrArg (fun a : S o => a.val.2) ht
    have e : P t.val.1 t.val.2 := (Finset.mem_filter.mp t.property).2.2.2
    exact free _ (eq ▸ e)
  let F := fun u z : Vertex x y => (D u ∩ nb z).card
  have row (u : Vertex x y) :
      (∑ z, if Edge u z then F u z else 0) = k * (D o).card := by
    rw [← Finset.sum_filter]
    change (∑ z ∈ nb u, (D u ∩ nb z).card) = _
    rw [overlap_count,Finset.sum_congr rfl (fun v hv => weight _ _ (Finset.mem_filter.mp hv).2),
      Finset.sum_const,smul_eq_mul,(le u o).antisymm (le o u),Nat.mul_comm]
  have col (z : Vertex x y) :
      (∑ u, if Edge u z then F u z else 0) = (S o).card := by
    rw [← (le' z o).antisymm (le' o z)]
    unfold S
    rw [Finset.card_filter,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases e : Edge u z
    · rw [ite_eq_left e,← Finset.card_filter]
      unfold F D
      congr 1
      ext v
      simp [e,edge_swap z v,and_comm]
    · simp [e]
  have eq := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u z => if Edge u z then F u z else 0)
  simp_rw [row,col,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  rw [← Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨o⟩) eq] at even
  exact (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr odd)

theorem odd_overlap (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (R : Vertex x y → Vertex x y → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i)
    (stable : ∀ f g : Equiv.Perm (Vertex x y),
      (∀ i j, Edge i j ↔ Edge (f i) (g j)) → ∀ i j, R i j → R (f i) (f j))
    (k : ℕ) (odd : Odd k) (o : Vertex x y) :
    Even (Finset.univ.filter (fun j => o ≠ j ∧ R o j ∧ (nb o ∩ nb j).card = k)).card := by
  refine odd_layer hm (fun i j => i ≠ j ∧ R i j ∧ (nb i ∩ nb j).card = k) ?_ (fun _ h => h.1 rfl) ?_ k odd (fun _ _ h => h.2.2) o
  · rintro i j ⟨ne,r,e⟩
    exact ⟨ne.symm,sym _ _ r,by rw [Finset.inter_comm,e]⟩
  · rintro f g h i j ⟨ne,r,e⟩
    refine ⟨f.injective.ne ne,stable f g h i j r,?_⟩
    rw [← e]
    symm
    apply Finset.card_equiv g
    intro t
    simp only [Finset.mem_inter,mem_nb,← h]

theorem odd_masked (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (k : ℕ) (odd : Odd k) (o : Vertex x y) :
    Even (Finset.univ.filter (fun j => o ≠ j ∧ Masked o j ∧ (nb o ∩ nb j).card = k)).card := by
  refine odd_overlap hm Masked ?_ ?_ k odd o
  · rintro i j ⟨w,h⟩
    exact ⟨w,fun t ht => (h t ht).symm⟩
  · rintro f g h i j ⟨w,hw⟩
    refine ⟨f w,?_⟩
    intro z hz
    obtain ⟨t,rfl⟩ := g.surjective z
    rw [← h,← h]
    exact hw _ (mt (h _ _).mp hz)

theorem odd_multiplicity (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (k : ℕ) (odd : Odd k) (o : Vertex x y) :
    Even (Finset.univ.filter (fun j => o ≠ j ∧ (nb o ∩ nb j).card = k)).card := by
  simpa using odd_overlap hm (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) k odd o

end MoufangAssoc.Research
