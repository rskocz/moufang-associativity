import Reflections

/-! # A reflection symmetry supported inside a single fibre

A nontrivial symmetry supported on one fibre of a proper quotient forces
a nontrivial associative normal subloop. No simplicity assumption is needed.
-/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q]

def InFibre (N : NormalSubloop Q) (u v : Q) : Prop :=
  ∃ g : Equiv.Perm Q, Symmetry g ∧ g u = v ∧
    ∀ t, LoopQuotient.mk N t ≠ LoopQuotient.mk N u → g t = t

theorem InFibre.eq {N : NormalSubloop Q} {u v : Q} (h : InFibre N u v) :
    LoopQuotient.mk N v = LoopQuotient.mk N u := by
  obtain ⟨g,_,he,hf⟩ := h
  by_contra hn
  exact hn (congrArg _ (g.injective ((hf v hn).trans he.symm)))

theorem InFibre.transport {N : NormalSubloop Q} {u v : Q} (h : InFibre N u v)
    (p : Equiv.Perm Q) (hp : Symmetry p)
    (hm : ∀ a b, LoopQuotient.mk N a = LoopQuotient.mk N b →
      LoopQuotient.mk N (p a) = LoopQuotient.mk N (p b)) : InFibre N (p u) (p v) := by
  obtain ⟨g,hg,he,hf⟩ := h
  refine ⟨p*g*p⁻¹,(hp.mul hg).mul hp.inv,by simp [he],?_⟩
  intro t ht
  obtain ⟨a,rfl⟩ := p.surjective t
  simp [hf a (mt (hm a u) ht)]

theorem fibre_normal (N : NormalSubloop Q) :
    ∃ U : NormalSubloop Q, ∀ t, t ∈ U ↔ InFibre N 1 t := by
  apply normal_of_relation
  · intro u
    exact ⟨1,fun _ _ => rfl,rfl,fun _ _ => rfl⟩
  · intro u v h
    have e := h.eq
    obtain ⟨g,hg,he,hf⟩ := h
    refine ⟨g⁻¹,hg.inv,by rw [← he]; simp,?_⟩
    intro t ht
    rw [e] at ht
    exact g.symm_apply_eq.mpr (hf t ht).symm
  · intro u v w h h'
    have e := h.eq
    obtain ⟨g,hg,he,hf⟩ := h
    obtain ⟨k,hk,he',hf'⟩ := h'
    refine ⟨k*g,hk.mul hg,by simp [he,he'],?_⟩
    intro t ht
    simp [hf t ht,hf' t (by rwa [e])]
  · intro a u v h
    exact h.transport (L a) (left_symmetry a) (by intro i j e; simp [e])
  · intro a u v h
    exact h.transport (R a) (right_symmetry a) (by intro i j e; simp [e])

theorem fibre_forces_group (N : NormalSubloop Q) (t : Q) (ht : t ∉ N)
    {a b : Q} (ha : InFibre N a b) (hne : a ≠ b) :
    ∃ U : NormalSubloop Q, U ≠ ⊥ ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Assoc x y z := by
  obtain ⟨U,hU⟩ := fibre_normal N
  let π := LoopQuotient.mk N
  have eq (u : Q) (hu : u ∈ U) : π u = 1 := ((hU u).mp hu).eq
  have nonzero : π t ≠ 1 := mt (LoopQuotient.mk_eq_one_iff N).mp ht
  have outside {u z : Q} (hu : u ∈ U) (hz : π z ≠ 1) : π (u*z) ≠ 1 := by
    change π u * π z ≠ 1
    simpa [eq u hu] using hz
  have sand {u z : Q} (hu : u ∈ U) (hz : π z ≠ 1) : u*z*u = z := by
    obtain ⟨g,hg,he,hf⟩ := (hU u).mp hu
    rw [← he]
    apply reflect_move hg (hf z hz)
    refine hf _ ?_
    change (π z)⁻¹ ≠ 1
    exact fun h => hz (by simpa using congrArg Inv.inv h)
  have rev {u v z : Q} (hu : u ∈ U) (hv : v ∈ U) (hz : π z ≠ 1) :
      (u*v)*z = v*(u*z) :=
    reverse_left (sand hu hz) (sand hu (outside hv (outside hu hz)))
  refine ⟨U,?_,?_⟩
  · have h := ha.transport (L a⁻¹) (left_symmetry _) (by intro i j e; simp [e])
    simp only [L_apply,inv_mul_self] at h
    have hmem := (hU _).mpr h
    intro e
    rw [e,NormalSubloop.mem_bot] at hmem
    exact hne (mul_left_cancel (x := a⁻¹) (by rw [inv_mul_self,hmem]))
  · intro x hx y hy z hz
    unfold Assoc
    apply mul_right_cancel (x := t)
    rw [rev (U.mul_mem hx hy) hz nonzero,rev hx hy nonzero,
      rev hx (U.mul_mem hy hz) nonzero,rev hy hz (outside hx nonzero)]

variable [Fintype Q]

theorem Obstruction.spread (obs : Obstruction Q) {x y : Q} (hp : S_xy x y ≠ Set.univ)
    (N : NormalSubloop Q) (t : Q) (ht : t ∉ N) (z : Q) :
    ∃ w, ¬ Assoc x y w ∧ LoopQuotient.mk N w ≠ LoopQuotient.mk N z := by
  by_contra! hall
  obtain ⟨a,ha⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  have bad := mt (assoc_iff_Fmap_fix x y a).mpr (show ¬ Assoc x y a from ha)
  have loc : InFibre N a (Fmap x y a) := by
    refine ⟨_,inner_symmetry _ _,rfl,fun u hu => (assoc_iff_Fmap_fix _ _ _).mp ?_⟩
    by_contra he
    exact hu ((hall u he).trans (hall a ha).symm)
  obtain ⟨U,hU,hg⟩ := fibre_forces_group N t ht loc (Ne.symm bad)
  exact hU (obs.no_group U hg)

end MoufangAssoc.Research
