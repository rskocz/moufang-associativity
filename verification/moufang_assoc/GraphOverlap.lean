import GraphBlocks

/-! # Neighbourhood overlap at arbitrary degree -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

/-- At least t common neighbours. -/
def Share (t : ℕ) (u v : Vertex x y) : Prop := t ≤ (nb u ∩ nb v).card

theorem share_sym {u v : Vertex x y} {t : ℕ} (h : Share t u v) : Share t v u := by
  unfold Share at *
  rwa [Finset.inter_comm]

theorem share_map (f g : Vertex x y → Vertex x y) (hg : Function.Injective g)
    (h : ∀ a b, Edge a b → Edge (f a) (g b)) {u v : Vertex x y} {t : ℕ}
    (hs : Share t u v) : Share t (f u) (f v) := by
  unfold Share at *
  apply le_trans hs
  apply Finset.card_le_card_of_injOn g
  · intro z hz
    simp only [Finset.mem_coe,Finset.mem_inter,mem_nb] at hz ⊢
    exact ⟨h _ _ hz.1,h _ _ hz.2⟩
  · exact hg.injOn

theorem inverse_diff (a : Q) :
    nb (cls x y a) \ nb (cls x y a⁻¹) ⊆ nb (cls x y 1) := by
  intro W hw
  obtain ⟨z,rfl⟩ := cls_onto _ _ W
  simp only [Finset.mem_sdiff,mem_nb,edge_cls,not_not,MoufangLoop.one_mul] at hw ⊢
  exact fun h => hw.1 (by simpa only [inv_inv] using inverse_rows h hw.2)

theorem inverse_overlap {r : ℕ} (deg : ∀ U : Vertex x y, (nb U).card = r) (a : Q) :
    Share ((r+1)/2) (cls x y a) (cls x y a⁻¹) := by
  let u := cls x y a
  let v := cls x y a⁻¹
  have h1 : nb u \ nb v ⊆ nb (cls x y 1) := inverse_diff a
  have h2 : nb v \ nb u ⊆ nb (cls x y 1) := by
    simpa only [inv_inv] using (inverse_diff (x := x) (y := y) a⁻¹)
  have h := Finset.card_le_card (Finset.union_subset h1 h2)
  have dis : Disjoint (nb u \ nb v) (nb v \ nb u) := by
    rw [Finset.disjoint_left]
    exact fun _ e f => (Finset.mem_sdiff.mp e).2 (Finset.mem_sdiff.mp f).1
  rw [Finset.card_union_of_disjoint dis,deg] at h
  have e := Finset.card_sdiff_add_card_inter (nb u) (nb v)
  have f := Finset.card_sdiff_add_card_inter (nb v) (nb u)
  rw [deg] at e
  rw [deg,Finset.inter_comm] at f
  change (r+1)/2 ≤ (nb u ∩ nb v).card
  omega

theorem share_quotient {r t : ℕ} (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (deg : ∀ U : Vertex x y, (nb U).card = r) (ht : t ≤ (r+1)/2) :
    ∃ N : NormalSubloop Q, ∀ a b, LoopQuotient.mk N a = LoopQuotient.mk N b ↔
      Relation.EqvGen (Share t) (cls x y a) (cls x y b) := by
  refine graph_quotient hm _ ⟨fun _ => .refl _,fun h => .symm _ _ h,
    fun h k => .trans _ _ _ h k⟩ (fun a => .rel _ _ (ht.trans (inverse_overlap deg a))) ?_
  intro s hs u v h
  induction h with
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel i j e => exact .rel _ _ (share_map _ _ (shift_inj (assoc_inv_right hs))
      (fun a b => (edge_shift hs a b).mpr) e)

theorem Obstruction.graph_connected (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) {r : ℕ}
    (deg : ∀ U : Vertex x y, (nb U).card = r) (hr : 1 ≤ r) (u v : Vertex x y) :
    Relation.EqvGen (Share 1) u v := by
  obtain ⟨N,hN⟩ := share_quotient (t := 1) hm deg (by omega)
  have all (a : Q) : a ∈ N := by
    by_contra hn
    obtain ⟨b,hb⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
    obtain ⟨z,hz,ne⟩ := obs.spread hp N a hn b
    apply ne
    apply (hN z b).mpr
    apply Relation.EqvGen.rel
    apply Finset.card_pos.mpr
    refine ⟨cls x y 1,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · rwa [mem_nb,edge_cls,inv_one,MoufangLoop.mul_one]
    · rw [mem_nb,edge_cls,inv_one,MoufangLoop.mul_one]; exact hb
  obtain ⟨a,rfl⟩ := cls_onto _ _ u
  obtain ⟨b,rfl⟩ := cls_onto _ _ v
  exact (hN _ _).mp ((LoopQuotient.mk_eq_one_iff N |>.mpr (all a)).trans
    ((LoopQuotient.mk_eq_one_iff N).mpr (all b)).symm)

theorem Obstruction.no_island (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) {r : ℕ}
    (deg : ∀ U : Vertex x y, (nb U).card = r) (hr : 1 ≤ r)
    (A B : Finset (Vertex x y)) (ha : A.Nonempty)
    (ab : ∀ u ∈ A, nb u ⊆ B) (ba : ∀ u ∈ B, nb u ⊆ A) :
    Fintype.card (Vertex x y) ≤ A.card := by
  obtain ⟨u,hu⟩ := ha
  have same {i j : Vertex x y} (h : Relation.EqvGen (Share 1) i j) :
      i ∈ A ↔ j ∈ A := by
    have step {a b : Vertex x y} (p : Share 1 a b) (ea : a ∈ A) : b ∈ A := by
      obtain ⟨v,hv⟩ := Finset.card_pos.mp p
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hv
      exact ba _ (ab _ ea hi) ((mem_nb _ _).mpr ((edge_swap _ _).mp ((mem_nb _ _).mp hj)))
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel i j e => exact ⟨step e,step (share_sym e)⟩
  rw [← Finset.card_univ]
  exact Finset.card_le_card (fun v _ => (same (obs.graph_connected hp hm deg hr u v)).mp hu)

end MoufangAssoc.Research
