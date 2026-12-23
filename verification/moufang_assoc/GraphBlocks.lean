import ClassGraph

/-! # Normal quotients from partitions of failure classes -/
namespace MoufangAssoc.Research
open scoped Classical

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

/-- It suffices to check the action of the fixed left translations and
to put each element in the same class as its inverse. -/
theorem graph_quotient (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (E : Vertex x y → Vertex x y → Prop) (he : Equivalence E)
    (inv : ∀ u, E (cls x y u) (cls x y u⁻¹))
    (st : ∀ s, Assoc x y s → ∀ U V, E U V → E (shift x y s U) (shift x y s V)) :
    ∃ N : NormalSubloop Q, ∀ a b, LoopQuotient.mk N a = LoopQuotient.mk N b ↔
      E (cls x y a) (cls x y b) := by
  let D := fun a b => E (cls x y a) (cls x y b)
  have rev {u v : Q} (h : D u v) : D u⁻¹ v⁻¹ :=
    he.trans (he.symm (inv u)) (he.trans h (inv v))
  have left {s : Q} (hs : Assoc x y s) {a b : Q} (h : D a b) : D (s*a) (s*b) := by
    simpa only [shift_cls hs] using st s hs _ _ h
  have right {s : Q} (hs : Assoc x y s) {a b : Q} (h : D a b) : D (a*s) (b*s) := by
    simpa only [mul_inv_rev,inv_inv] using rev (left (assoc_inv_right hs) (rev h))
  have ll (u : Q) {a b : Q} (h : D a b) : D (u*a) (u*b) := by
    obtain ⟨s,t,hs,ht,rfl⟩ := exists_mul_associating hm u
    change D (L (s*t) a) (L (s*t) b)
    rw [L_mul_eq_P_L_Rinv]
    exact left hs (right hs (left ht (right (assoc_inv_right hs) h)))
  have rr (u : Q) {a b : Q} (h : D a b) : D (a*u) (b*u) := by
    simpa only [mul_inv_rev,inv_inv] using rev (ll u⁻¹ (rev h))
  obtain ⟨N,hN⟩ := normal_of_relation D (fun _ => he.refl _)
    (fun h => he.symm h) (fun h k => he.trans h k) ll rr
  refine ⟨N,fun a b => ?_⟩
  rw [LoopQuotient.mk_eq_iff,hN]
  change D 1 (a*b⁻¹) ↔ D a b
  constructor
  · intro h
    have hh := rr b h
    rw [MoufangLoop.one_mul,inv_mul_cancel_right] at hh
    exact he.symm hh
  · intro h
    have hh := rr b⁻¹ h
    rw [mul_inv_self] at hh
    exact he.symm hh

/-- The union of all blocks touching the neighbours of the identity
must cover at least half of the vertices. -/
theorem Obstruction.graph_half (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (E : Vertex x y → Vertex x y → Prop) (he : Equivalence E)
    (inv : ∀ u, E (cls x y u) (cls x y u⁻¹))
    (st : ∀ s, Assoc x y s → ∀ U V, E U V → E (shift x y s U) (shift x y s V))
    (B : Finset (Vertex x y))
    (cover : ∀ u ∈ nb (cls x y 1), ∀ v, E u v → v ∈ B) :
    Fintype.card (Vertex x y) ≤ 2*B.card := by
  obtain ⟨N,hN⟩ := graph_quotient hm E he inv st
  let π := LoopQuotient.mk N
  have kills (k : Q) (hk : k ∈ fixedSetStabilizer x y) : π k = 1 :=
    (hN k 1).mpr (by rw [cls_eq.mpr ((row_unit _ _ _).mpr hk)]; exact he.refl _)
  have px := kills x (fun w => mem_S_xy_mul_H_x_iff y w (H_x_self_mem x))
  have py := kills y (fun w => assoc_mul_right_self_iff x y w)
  have pi (t : Q) : (π t)⁻¹ = π t := ((hN t t⁻¹).mpr (inv t)).symm
  have comm (u v : Q) : π u * π v = π v * π u := by
    have p := pi (u*v)
    change (π u * π v)⁻¹ = π u * π v at p
    rw [mul_inv_rev,pi,pi] at p
    exact p.symm
  have same (u t : Q) : π (reflAt u t) = π t := by
    change (π u * (π t)⁻¹) * π u = π t
    rw [pi,comm u t]
    simpa only [pi] using MoufangLoop.mul_inv_cancel_right (π t) (π u)
  let U := {t : Q | ∀ z, π z = π t → Assoc x y z}
  have sat : Saturated N U := fun _ h _ e z eq => h z (eq.trans e)
  have sub : {t : Q | cls x y t ∈ Bᶜ} ⊆ U := by
    intro t ht z hz
    by_contra bad
    have hh : cls x y z ∈ nb (cls x y 1) := by
      rw [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]
      exact bad
    exact (Finset.mem_compl.mp ht) (cover _ hh _ ((hN _ _).mp hz))
  by_contra! small
  have big : Fintype.card Q < 2*cardSet U := by
    have h : cardSet {t : Q | cls x y t ∈ Bᶜ} ≤ cardSet U := by
      rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
      exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => sub h))
    rw [pulled_card hm] at h
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 2 h)
    rw [vertices_card hm,Finset.card_compl,Nat.mul_left_comm 2]
    have hk := stabilizer_six hp hm
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro u
  apply (assoc_iff_Fmap_fix x y u).mpr
  symm
  refine obs.rigid (N := N) ⟨?_,U,sat,big,?_⟩
  · change π u = (π x * π y)⁻¹ * (π x * (π y * π u))
    rw [px,py]
    simp
  · intro t ht
    have h := inner_symmetry x y u t
    rw [(assoc_iff_Fmap_fix x y _).mp (ht _ (same u t)),
      (assoc_iff_Fmap_fix x y t).mp (ht _ rfl)] at h
    exact h

end MoufangAssoc.Research
