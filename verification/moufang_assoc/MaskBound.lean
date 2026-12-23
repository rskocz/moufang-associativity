import MaskLines

/-! # Bounding the order of a hidden difference by the degree

At least two different cosets must meet the failure set. Every
such coset fits in a union of the same two neighbourhoods.
-/
namespace MoufangAssoc.Research.AdditiveGraph
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
    {A : Type*} [AddCommGroup A] (G : AdditiveGraph x y A)

theorem two_dirty (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {a b : A} (mask : Masked (G.l a) (G.l b)) :
    ∃ v w, ¬ G.clear v ∧ ¬ G.clear w ∧ v-w ∉ AddSubgroup.zmultiples (a-b) := by
  by_contra! same
  let H := AddSubgroup.zmultiples (a-b)
  have conn {i j : Vertex x y} (h : Relation.EqvGen (Share 1) i j) :
      G.l.symm i - G.l.symm j ∈ H := by
    induction h with
    | refl _ => rw [sub_self]; exact H.zero_mem
    | symm _ _ _ ih => simpa only [neg_sub] using H.neg_mem ih
    | trans i j k _ _ ih ik => simpa only [sub_add_sub_cancel] using H.add_mem ih ik
    | rel i j h =>
      obtain ⟨k,hk⟩ := Finset.card_pos.mp h
      rw [Finset.mem_inter,mem_nb,mem_nb,edge_swap i,edge_swap j] at hk
      obtain ⟨u,rfl⟩ := G.l.surjective i
      obtain ⟨v,rfl⟩ := G.l.surjective j
      obtain ⟨w,rfl⟩ := G.l.surjective k
      have e : u-w-(v-w) ∈ H := same _ _ (fun e => (G.diff w u).mpr e hk.1)
        (fun e => (G.diff w v).mpr e hk.2)
      rwa [G.l.symm_apply_apply,G.l.symm_apply_apply,← sub_sub_sub_cancel_right u v w]
  obtain ⟨c,d,_,hne⟩ := G.escape obs ep mask
  apply hne
  simpa using conn ((obs.graph_pair ep).connected (G.l c) (G.l d))

theorem order_bound (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {a b : A} (mask : Masked (G.l a) (G.l b)) :
    addOrderOf (a-b) ≤ (nb (G.l 0)).card := by
  let : Fintype A := Fintype.ofEquiv _ G.l.symm
  let H := AddSubgroup.zmultiples (a-b)
  let coset := fun v : A => Finset.univ.image (fun t : H => G.l (v+t.val))
  have size (v : A) : (coset v).card = addOrderOf (a-b) := by
    unfold coset
    rw [Finset.card_image_of_injective,Finset.card_univ]
    · exact Fintype.card_zmultiples
    · exact fun i j e => Subtype.ext (add_left_cancel (G.l.injective e))
  obtain ⟨u,rule⟩ := G.rule mask
  have cover (v : A) (h : ¬ G.clear v) : coset v ⊆ nb (G.l 0) ∪ nb (G.l (-u)) := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    by_contra no
    rw [Finset.mem_union,not_or,mem_nb,mem_nb,G.diff (-u),sub_neg_eq_add] at no
    apply h
    exact G.line rule no.1 no.2 (by rw [show v-(v+t.val) = -t.val by abel]; exact H.neg_mem t.property)
  obtain ⟨v,w,hv,hw,ne⟩ := G.two_dirty obs ep mask
  have dis : Disjoint (coset v) (coset w) := by
    rw [Finset.disjoint_left]
    intro z hv hw
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s,_,e⟩ := Finset.mem_image.mp hw
    have eq := G.l.injective e
    have aux : v-w = s.val-t.val := by
      rw [← sub_eq_iff_eq_add.mpr eq]
      abel
    exact ne (aux.symm ▸ H.sub_mem s.property t.property)
  have e := (Finset.card_le_card (Finset.union_subset (cover v hv) (cover w hw))).trans
    (Finset.card_union_le _ _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,deg⟩ := obs.four_classes ep
  rw [Finset.card_union_of_disjoint dis,size,size,deg,deg] at e
  rw [deg]
  omega

end MoufangAssoc.Research.AdditiveGraph
