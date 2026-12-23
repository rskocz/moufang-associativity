import PrimeAffine

/-! # A prime number of row classes gives a pair of full cycles -/
namespace MoufangAssoc.Research.PrimeGraph
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

def twins (x y : Q) : Subgroup (Perm (Vertex x y) × Perm (Vertex x y)) where
  carrier := {z | ∀ i j, Edge i j ↔ Edge (z.1 i) (z.2 j)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro f g hf hg i j
    exact (hg i j).trans (hf _ _)
  inv_mem' := by
    intro f h i j
    simpa using (h (f.1.symm i) (f.2.symm j)).symm

theorem pair_move (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (a b : Vertex x y) : ∃ h : twins x y, h.val.1 a = b := by
  obtain ⟨f,g,hf,hg,e,edge⟩ := edge_transitive hm a b
  let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let G := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  let W := {w : Vertex x y × Vertex x y | Edge w.1 w.2}
  let p : Perm (Vertex x y × Vertex x y) := Equiv.prodCongr F G
  let q : W → W := fun z => ⟨p z.val,edge _ _ z.property⟩
  have inj : Function.Injective q := fun _ _ h => Subtype.ext
    (p.injective (congrArg Subtype.val h))
  have sur := Finite.surjective_of_injective inj
  refine ⟨⟨(F,G),?_⟩,e⟩
  intro i j
  refine ⟨edge _ _,fun h => ?_⟩
  obtain ⟨t,ht⟩ := sur ⟨p (i,j),h⟩
  have eq : t.val = (i,j) := p.injective (congrArg Subtype.val ht)
  exact (show (i,j) ∈ W by rw [← eq]; exact t.property)

theorem pair_dvd (hm : Fintype.card Q < 2*cardSet (S_xy x y)) :
    Fintype.card (Vertex x y) ∣ Fintype.card (twins x y) := by
  let a := cls x y 1
  let φ (h : twins x y) := h.val.1 a
  have onto : Function.Surjective φ := pair_move hm a
  let D (u : Vertex x y) := Finset.univ.filter (fun h => φ h = u)
  have eq (u : Vertex x y) : (D u).card = (D a).card := by
    obtain ⟨t,ht⟩ := pair_move hm a u
    symm
    apply Finset.card_equiv (Equiv.mulLeft t)
    intro h
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and]
    change h.val.1 a = a ↔ t.val.1 (h.val.1 a) = u
    rw [← ht,t.val.1.injective.eq_iff]
  have full : Finset.univ.image φ = Finset.univ := by
    ext u
    simp [onto u]
  refine ⟨(D a).card,?_⟩
  rw [← Finset.card_univ,Finset.card_eq_sum_card_image φ,full]
  rw [Finset.sum_congr rfl (fun u _ => eq u),Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem separating {f g : Perm (Vertex x y)} (h : ∀ i j, Edge i j ↔ Edge (f i) (g j))
    (e : f = 1) : g = 1 := by
  subst f
  ext i
  apply nb_inj
  ext j
  rw [mem_nb,mem_nb,Perm.one_apply,edge_swap (g i),edge_swap i]
  exact (h j i).symm

variable {p : ℕ} [Fact p.Prime]

theorem paired_cycles (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (card : Fintype.card (Vertex x y) = p) :
    ∃ f g : Perm (Vertex x y), orderOf f = p ∧ orderOf g = p ∧
      ∀ i j, Edge i j ↔ Edge (f i) (g j) := by
  obtain ⟨h,hh⟩ := exists_prime_orderOf_dvd_card p (card ▸ pair_dvd hm :
    p ∣ Fintype.card (twins x y))
  have ne : h ≠ 1 := by
    intro he
    have := (Fact.out : Nat.Prime p).one_lt
    rw [he,orderOf_one] at hh
    omega
  have e : ∀ i j, Edge i j ↔ Edge (h.val.1 i) (h.val.2 j) := h.property
  have nf : h.val.1 ≠ 1 := fun he => ne (Subtype.ext (Prod.ext he (separating e he)))
  have ng : h.val.2 ≠ 1 := fun he => nf (separating
    (fun i j => (edge_swap _ _).trans ((e j i).trans (edge_swap _ _))) he)
  have pw : h.val ^ p = 1 := by
    rw [← Subgroup.coe_pow,← hh,pow_orderOf_eq_one,Subgroup.coe_one]
  exact ⟨_,_,orderOf_eq_prime (congrArg Prod.fst pw) nf,
    orderOf_eq_prime (congrArg Prod.snd pw) ng,e⟩

theorem cycle_free {V : Type*} [Fintype V] (card : Fintype.card V = p)
    (f : Perm V) (hf : orderOf f = p) (v : V) : f v ≠ v := by
  have cyc := Perm.isCycle_of_prime_order'' (σ := f) (card.symm ▸ (Fact.out : Nat.Prime p))
    (hf.trans card.symm)
  have eq := Finset.eq_univ_of_card f.support ((cyc.orderOf.symm.trans hf).trans card.symm)
  exact Perm.mem_support.mp (by rw [eq]; exact Finset.mem_univ _)

theorem cycle_label {V : Type*} [Fintype V] (card : Fintype.card V = p)
    (f : Perm V) (hf : orderOf f = p) (v : V) :
    ∃ l : ZMod p ≃ V, l 0 = v ∧ ∀ i, f (l i) = l (i+1) := by
  have cyc := Perm.isCycle_of_prime_order'' (σ := f) (card.symm ▸ (Fact.out : Nat.Prime p))
    (hf.trans card.symm)
  let L := fun i : ZMod p => (f^i.val) v
  have onto : Function.Surjective L := by
    intro w
    obtain ⟨i,hi,eq⟩ := (cyc.sameCycle (cycle_free card f hf v)
      (cycle_free card f hf w)).exists_pow_eq'
    rw [hf] at hi
    exact ⟨i,by unfold L; rwa [ZMod.val_natCast,Nat.mod_eq_of_lt hi]⟩
  refine ⟨Equiv.ofBijective L ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto,(ZMod.card _).trans card.symm⟩),?_,?_⟩
  · change L 0 = v
    simp [L]
  · intro i
    change f (L i) = L (i+1)
    have : Fact (1 < p) := ⟨(Fact.out : Nat.Prime p).one_lt⟩
    unfold L
    have modp := pow_mod_orderOf f (i.val + 1)
    rw [hf] at modp
    rw [ZMod.val_add,ZMod.val_one,modp,pow_succ']
    rfl

end MoufangAssoc.Research.PrimeGraph
