import OddWalk

/-! # One fibre already detects a reflection

For a binary quotient keep the offset of the test fibre fixed relative to
the two centres. Agreement on that entire fibre is transitive. The
identity class of this relation is an associative normal subloop.
-/
namespace MoufangAssoc.Research.BinaryBlocks
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] {x y : Q} (B : BinaryBlocks x y)

def AtOffset (d : LoopQuotient B.N) (u v : Q) : Prop :=
  LoopQuotient.mk B.N u = LoopQuotient.mk B.N v ∧
    ∀ t, LoopQuotient.mk B.N t = LoopQuotient.mk B.N u * d →
      reflAt u t = reflAt v t

theorem offset_left (d : LoopQuotient B.N) (a : Q) {u v : Q}
    (h : B.AtOffset d u v) : B.AtOffset d (a*u) (a*v) := by
  refine ⟨by rw [LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1],?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := (L a).surjective z
  rw [L_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,B.assoc] at hz
  change reflAt (L a u) (L a t) = reflAt (L a v) (L a t)
  rw [← left_symmetry a,← left_symmetry a,h.2 t (mul_left_cancel hz)]

theorem offset_right (d : LoopQuotient B.N) (a : Q) {u v : Q}
    (h : B.AtOffset d u v) : B.AtOffset d (u*a) (v*a) := by
  refine ⟨by rw [LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1],?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := (R a).surjective z
  rw [R_apply,LoopQuotient.mk_mul,LoopQuotient.mk_mul,B.assoc,
    B.comm (LoopQuotient.mk B.N a) d,← B.assoc] at hz
  change reflAt (R a u) (R a t) = reflAt (R a v) (R a t)
  rw [← right_symmetry a,← right_symmetry a,h.2 t (mul_right_cancel hz)]

theorem offset_group (d : LoopQuotient B.N) :
    ∃ U : NormalSubloop Q, (∀ u, u ∈ U ↔ B.AtOffset d 1 u) ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, Assoc a b c := by
  have sym {u v : Q} (h : B.AtOffset d u v) : B.AtOffset d v u :=
    ⟨h.1.symm,fun t ht => (h.2 t (by rwa [h.1])).symm⟩
  have tr {u v w : Q} (h : B.AtOffset d u v) (k : B.AtOffset d v w) :
      B.AtOffset d u w := ⟨h.1.trans k.1,fun t ht => (h.2 t ht).trans
        (k.2 t (by rwa [← h.1]))⟩
  obtain ⟨U,hU⟩ := normal_of_relation (B.AtOffset d) (fun _ => ⟨rfl,fun _ _ => rfl⟩)
    (fun h => sym h) (fun h k => tr h k) (B.offset_left d) (B.offset_right d)
  let π := LoopQuotient.mk B.N
  have eq {a : Q} (ha : a ∈ U) : π a = 1 := ((hU a).mp ha).1.symm
  have stay {a z : Q} (ha : a ∈ U) (hz : π z = d) : π (a*z) = d := by
    change π a * π z = d
    rw [eq ha,hz,MoufangLoop.one_mul]
  have sand {a z : Q} (ha : a ∈ U) (hz : π z = d) : a*z*a = z := by
    have e : LoopQuotient.mk B.N z⁻¹ = LoopQuotient.mk B.N 1 * d := by
      rw [LoopQuotient.mk_inv,B.self,LoopQuotient.mk_one,MoufangLoop.one_mul]
      exact hz
    simpa only [reflAt,inv_inv,MoufangLoop.one_mul,MoufangLoop.mul_one] using
      (((hU a).mp ha).2 z⁻¹ e).symm
  have rev {a b z : Q} (ha : a ∈ U) (hb : b ∈ U) (hz : π z = d) :
      (a*b)*z = b*(a*z) :=
    reverse_left (sand ha hz) (sand ha (stay hb (stay ha hz)))
  obtain ⟨t,ht⟩ := LoopQuotient.mk_surjective B.N d
  refine ⟨U,hU,?_⟩
  intro a ha b hb c hc
  unfold Assoc
  apply mul_right_cancel (x := t)
  rw [rev (U.mul_mem ha hb) hc ht,rev ha hb ht,
    rev ha (U.mul_mem hb hc) ht,rev hb hc (stay ha ht)]

variable [Fintype Q]

theorem offset_rigid (obs : Obstruction Q) {d : LoopQuotient B.N}
    {u v : Q} (h : B.AtOffset d u v) : u = v := by
  obtain ⟨U,hU,assocU⟩ := B.offset_group d
  have hm : u⁻¹*v ∈ U := (hU _).mpr (by simpa using B.offset_left d u⁻¹ h)
  rw [obs.no_group U assocU,NormalSubloop.mem_bot] at hm
  exact mul_left_cancel (x := u⁻¹) (by rw [inv_mul_self,hm])

omit [Fintype Q] in
theorem refl_same (u t : Q) :
    LoopQuotient.mk B.N (reflAt u t) = LoopQuotient.mk B.N t := by
  rw [reflAt,LoopQuotient.mk_mul,LoopQuotient.mk_mul,LoopQuotient.mk_inv,
      B.self,B.comm _ (LoopQuotient.mk B.N u),B.cancel]

theorem hits_all (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (c : LoopQuotient B.N) : ∃ w, LoopQuotient.mk B.N w = c ∧ ¬ Assoc x y w := by
  by_contra! all
  let π := LoopQuotient.mk B.N
  have kills (k : Q) (hk : k ∈ fixedSetStabilizer x y) : π k = 1 := by
    unfold π
    rw [← B.project,cls_eq.mpr ((row_unit _ _ _).mpr hk),B.project,LoopQuotient.mk_one]
  have px := kills x (fun w => mem_S_xy_mul_H_x_iff y w (H_x_self_mem x))
  have py := kills y (fun w => assoc_mul_right_self_iff x y w)
  apply hp
  apply Set.eq_univ_iff_forall.mpr
  intro u
  apply (assoc_iff_Fmap_fix x y u).mpr
  symm
  refine B.offset_rigid obs (d := π u * c) ⟨?_,?_⟩
  · change π u = (π x * π y)⁻¹ * (π x * (π y * π u))
    rw [px,py]
    simp
  · intro t ht
    change π t = π u * (π u * c) at ht
    rw [B.cancel] at ht
    have h := inner_symmetry x y u t
    rw [(assoc_iff_Fmap_fix x y _).mp (all _ ((B.refl_same u t).trans ht)),
      (assoc_iff_Fmap_fix x y t).mp (all _ ht)] at h
    exact h

theorem profile_pos (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (c : LoopQuotient B.N) : 0 < B.profile c := by
  obtain ⟨w,hw,h⟩ := B.hits_all obs hp c
  refine Finset.card_pos.mpr ⟨cls x y w,Finset.mem_filter.mpr ⟨?_,(B.project w).trans hw⟩⟩
  rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]

theorem order_le (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ) :
    Fintype.card (LoopQuotient B.N) ≤ (nb (cls x y 1)).card := by
  have full : (nb (cls x y 1)).image B.lab = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro c
    obtain ⟨w,hw,h⟩ := B.hits_all obs hp c
    refine Finset.mem_image.mpr ⟨cls x y w,?_,(B.project w).trans hw⟩
    rwa [mem_nb,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one]
  rw [← Finset.card_univ,← full]
  exact Finset.card_image_le

end MoufangAssoc.Research.BinaryBlocks
