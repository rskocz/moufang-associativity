import FibreRigidity

/-! # Propagating a hidden difference in an abelian graph

The two patterns need only agree outside some neighbourhood. Along
their difference a pair of successes propagates in both directions.
-/
namespace MoufangAssoc.Research.AdditiveGraph
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] {x y : Q}
    {A : Type*} [AddCommGroup A] (G : AdditiveGraph x y A)

def clear (u : A) : Prop := ¬ Edge (G.l 0) (G.l u)

theorem diff (u v : A) : ¬ Edge (G.l u) (G.l v) ↔ G.clear (v-u) := by
  simpa [clear,sub_eq_add_neg] using not_congr (G.act u v (-u))

theorem rev (u : A) : G.clear (-u) ↔ G.clear u := by
  simpa [clear,edge_swap (G.l u) (G.l 0)] using (G.diff u 0).symm

theorem rule {a b : A} (h : Masked (G.l a) (G.l b)) :
    ∃ u : A, ∀ t, G.clear t → (G.clear (t-u) ↔ G.clear (t-u+(a-b))) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨z,rfl⟩ := G.l.surjective w
  refine ⟨a-z,?_⟩
  intro t ht
  have e := not_congr (hw (G.l (t+z)) (by rw [G.diff,add_sub_cancel_right]; exact ht))
  rw [G.diff,G.diff] at e
  rwa [show t-(a-z) = t+z-a by abel,show t+z-a+(a-b) = t+z-b by abel]

theorem step {d u : A} (h : ∀ t, G.clear t →
    (G.clear (t-u) ↔ G.clear (t-u+d))) (v : A) :
    G.clear v ∧ G.clear (v+u) ↔ G.clear (v+d) ∧ G.clear (v+d+u) := by
  have plus (t : A) (ht : G.clear t) : G.clear (t+u) ↔ G.clear (t+u-d) := by
    have e := h (-t) ((G.rev t).mpr ht)
    rw [show -t-u = -(t+u) by abel,show -(t+u)+d = -(t+u-d) by abel,G.rev,G.rev] at e
    exact e
  constructor
  · rintro ⟨p,q⟩
    have e := h (v+u) q
    rw [add_sub_cancel_right] at e
    have r := e.mp p
    exact ⟨r,(plus _ r).mpr (by rw [show v+d+u-d = v+u by abel]; exact q)⟩
  · rintro ⟨p,q⟩
    have r := (plus _ p).mp q
    rw [show v+d+u-d = v+u by abel] at r
    have e := h (v+u) r
    rw [add_sub_cancel_right] at e
    exact ⟨e.mpr p,r⟩

theorem line {d u : A} (h : ∀ t, G.clear t →
    (G.clear (t-u) ↔ G.clear (t-u+d))) {v : A}
    (hv : G.clear v) (hs : G.clear (v+u)) {w : A}
    (hw : w-v ∈ AddSubgroup.zmultiples d) : G.clear w := by
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  have all (m : ℤ) : G.clear (v+m • d) ∧ G.clear (v+m • d+u) := by
    induction m using Int.induction_on with
    | zero => simpa using And.intro hv hs
    | succ i ih => rw [add_smul,one_smul,← add_assoc]; exact (G.step h _).mp ih
    | pred i ih =>
      apply (G.step h _).mpr
      rwa [sub_smul,one_smul,← add_sub_assoc,sub_add_cancel]
  simpa only [hn,add_sub_cancel] using (all n).1

variable [Fintype Q]

theorem clean_pair {r : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = r)
    (big : 2*r < Fintype.card (Vertex x y)) (u : A) :
    ∃ v, G.clear v ∧ G.clear (v+u) := by
  have some : ∃ i, i ∉ nb (G.l 0) ∪ nb (G.l (-u)) := by
    by_contra! all
    have lower : Finset.univ ⊆ nb (G.l 0) ∪ nb (G.l (-u)) := fun i _ => all i
    have bad := (Finset.card_le_card lower).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ,deg,deg] at bad
    omega
  obtain ⟨i,hi⟩ := some
  obtain ⟨v,rfl⟩ := G.l.surjective i
  rw [Finset.mem_union,not_or,mem_nb,mem_nb,G.diff (-u),sub_neg_eq_add] at hi
  exact ⟨v,hi⟩

/-- No single masked difference spans all the differences in its block. -/
theorem escape (obs : Obstruction Q) (ep : ExceptionalPair x y)
    {a b : A} (mask : Masked (G.l a) (G.l b)) :
    ∃ c d : A, Masked (G.l c) (G.l d) ∧ c-d ∉ AddSubgroup.zmultiples (a-b) := by
  by_contra! all
  have h := ep.large
  obtain ⟨_,_,_,_,_,_,_,_,_,_,vert,deg⟩ := obs.four_classes ep
  obtain ⟨u,rule⟩ := G.rule mask
  obtain ⟨v,hv,hs⟩ := G.clean_pair deg (by omega) u
  let H := AddSubgroup.zmultiples (a-b)
  have step' {i j : Vertex x y} (hij : Block i j) : G.l.symm i - G.l.symm j ∈ H := by
    unfold Block at hij
    induction hij with
    | refl _ => rw [sub_self]; exact H.zero_mem
    | rel i j m => exact all _ _ (by simpa using m)
    | symm _ _ _ ih => simpa only [neg_sub] using H.neg_mem ih
    | trans i j k _ _ ih ik => simpa only [sub_add_sub_cancel] using H.add_mem ih ik
  obtain ⟨B,hB⟩ := binary_quotient (x := x) (y := y) (by omega)
  obtain ⟨t,ht,fail⟩ := B.hits_all obs ep.proper (B.lab (G.l v))
  obtain ⟨w,hw⟩ := G.l.surjective (cls x y t)
  have hwv := step' ((hB (G.l w) (G.l v)).mp (by rw [hw,B.project,ht]))
  rw [G.l.symm_apply_apply,G.l.symm_apply_apply] at hwv
  have e : ¬ Edge (G.l 0) (G.l w) := G.line rule hv hs hwv
  rw [G.base,hw,edge_swap,edge_cls,inv_one,MoufangLoop.mul_one] at e
  exact e fail

end MoufangAssoc.Research.AdditiveGraph
