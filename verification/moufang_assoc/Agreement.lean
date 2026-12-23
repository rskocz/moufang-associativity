import RowClasses

/-! # Reflections agreeing on a majority of entire fibres -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] [Fintype Q]

def Saturated (N : NormalSubloop Q) (U : Set Q) : Prop :=
  ∀ u ∈ U, ∀ v, LoopQuotient.mk N v = LoopQuotient.mk N u → v ∈ U

def Agree (N : NormalSubloop Q) (a b : Q) : Prop :=
  LoopQuotient.mk N a = LoopQuotient.mk N b ∧
  ∃ U : Set Q, Saturated N U ∧ Fintype.card Q < 2 * cardSet U ∧
    ∀ t ∈ U, reflAt a t = reflAt b t

theorem Agree.transport {N : NormalSubloop Q} {a b : Q} (h : Agree N a b)
    (p : Equiv.Perm Q) (hp : Symmetry p)
    (he : ∀ u v, LoopQuotient.mk N (p u) = LoopQuotient.mk N (p v) ↔
      LoopQuotient.mk N u = LoopQuotient.mk N v) : Agree N (p a) (p b) := by
  classical
  obtain ⟨eq,U,hs,hm,hf⟩ := h
  refine ⟨(he _ _).mpr eq, p '' U, ?_, ?_, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩ v hv
    obtain ⟨w,rfl⟩ := p.surjective v
    exact ⟨w,hs _ hu _ ((he _ _).mp hv),rfl⟩
  · have sz : cardSet U = cardSet (p '' U) := by
      rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
      exact Finset.card_equiv p (by intro t; simp)
    rwa [← sz]
  · rintro _ ⟨u,hu,rfl⟩
    rw [← hp,← hp,hf _ hu]

theorem Agree.left {N : NormalSubloop Q} {a b : Q} (h : Agree N a b) (u : Q) :
    Agree N (u*a) (u*b) :=
  h.transport (L u) (left_symmetry _) (by
    intro i j
    simp only [L_apply,LoopQuotient.mk_mul]
    exact ⟨mul_left_cancel,congrArg _⟩)

theorem Agree.right {N : NormalSubloop Q} {a b : Q} (h : Agree N a b) (u : Q) :
    Agree N (a*u) (b*u) :=
  h.transport (R u) (right_symmetry _) (by
    intro i j
    simp only [R_apply,LoopQuotient.mk_mul]
    exact ⟨mul_right_cancel,congrArg (· * LoopQuotient.mk N u)⟩)

theorem Agree.quiet {N : NormalSubloop Q} {a : Q} (ha : Agree N 1 a) :
    a ∈ N ∧ ∃ U : Set Q, Saturated N U ∧ Fintype.card Q < 2 * cardSet U ∧
      ∀ t ∈ U, (L a * R a) t = t := by
  classical
  obtain ⟨e,U,hs,hm,h⟩ := ha
  let V := {t : Q | t⁻¹ ∈ U}
  refine ⟨(LoopQuotient.mk_eq_one_iff N).mp e.symm,V,?_,?_,?_⟩
  · intro t ht z he
    exact hs _ (show t⁻¹ ∈ U from ht) _ (by rw [LoopQuotient.mk_inv,LoopQuotient.mk_inv,he])
  · have hv : cardSet V = cardSet U := by
      rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
      exact Finset.card_equiv (inversionPerm Q) (by intro t; simp [inversionPerm,V])
    rwa [hv]
  · intro t ht
    simpa [reflAt,flexible] using (h t⁻¹ ht).symm

theorem Agree.adjoint {N : NormalSubloop Q} {a c : Q}
    (ha : Agree N 1 a) (hc : Agree N 1 c) : c ∈ H_x a := by
  classical
  obtain ⟨ha,A,hA,sA,fA⟩ := ha.quiet
  obtain ⟨hc,C,hC,sC,fC⟩ := hc.quiet
  intro b
  apply assoc_swap23
  let p := L b * (R a)⁻¹
  have common : ∃ t ∈ C, p t ∈ A := by
    let B := Finset.univ.filter (· ∈ C)
    let D := Finset.univ.filter (· ∈ A)
    have nd : ¬ Disjoint (B.image p) D := by
      intro h
      have hle := Finset.card_le_univ (B.image p ∪ D)
      rw [Finset.card_union_of_disjoint h, Finset.card_image_of_injective _ p.injective] at hle
      rw [cardSet_eq_card_filter] at sA sC
      unfold B D at hle
      omega
    obtain ⟨v,hv,ht⟩ := Finset.not_disjoint_iff.mp nd
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hv
    exact ⟨t,(Finset.mem_filter.mp ht').2,(Finset.mem_filter.mp ht).2⟩
  obtain ⟨t,ht,hu⟩ := common
  have right {V : Set Q} (hs : Saturated N V) {u z : Q} (hz : z ∈ V) (h : u ∈ N) :
      (R u)⁻¹ z ∈ V :=
    hs _ hz _ (by rw [R_symm_apply,LoopQuotient.mk_mul,LoopQuotient.mk_inv,
      (LoopQuotient.mk_eq_one_iff N).mpr h,inv_one,MoufangLoop.mul_one])
  have e1 := fC _ ht
  have e2 := fC _ (right hC ht ha)
  have e3 := fA _ hu
  have e4 := fA _ (right hA hu hc)
  have eq : L (a*b*c) t = L (a*(b*c)) t := by
    rw [L_mul_eq_Rinv_L_P (a*b) c,L_mul_eq_P_L_Rinv a b,
      L_mul_eq_P_L_Rinv a (b*c),L_mul_eq_Rinv_L_P b c,
      mul_assoc _ (L c) (R c),mul_assoc _ (L c) (R c)]
    simp only [p,Equiv.Perm.mul_apply] at e1 e2 e3 e4 ⊢
    rw [e1,e2,e3,e4]
  exact mul_right_cancel eq

end MoufangAssoc.Research
