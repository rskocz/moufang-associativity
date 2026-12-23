import ParityTable

/-! # Reflections agreeing on a fibre of an arbitrary normal subloop

The score counts points of the quotient on whose entire fibres two
reflections agree. Translating both centres preserves this score.
-/
namespace MoufangAssoc.Research.FibreMatch
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] (N : NormalSubloop Q)
variable {a b c t : Q} {d : LoopQuotient N}

def test (a b : Q) (d : LoopQuotient N) : Prop :=
  ∀ t, LoopQuotient.mk N t = d → reflAt a t = reflAt b t

theorem flip (h : test N a b d) : test N b a d := fun t ht => (h t ht).symm

theorem chain (h : test N a b d) (k : test N b c d) : test N a c d :=
  fun t ht => (h t ht).trans (k t ht)

theorem left (s : Q) (h : test N a b d) :
    test N (s*a) (s*b) (LoopQuotient.mk N s * d) := by
  intro t ht
  obtain ⟨u,rfl⟩ := (L s).surjective t
  rw [L_apply,LoopQuotient.mk_mul] at ht
  change reflAt (L s a) (L s u) = reflAt (L s b) (L s u)
  rw [← left_symmetry s,← left_symmetry s,h u (mul_left_cancel ht)]

theorem right (s : Q) (h : test N a b d) :
    test N (a*s) (b*s) (d * LoopQuotient.mk N s) := by
  intro t ht
  obtain ⟨u,rfl⟩ := (R s).surjective t
  rw [R_apply,LoopQuotient.mk_mul] at ht
  change reflAt (R s a) (R s u) = reflAt (R s b) (R s u)
  rw [← right_symmetry s,← right_symmetry s,h u (mul_right_cancel ht)]

theorem left_in (hs : t ∈ N) (h : test N a b d) : test N (t*a) (t*b) d := by
  simpa only [(LoopQuotient.mk_eq_one_iff N).mpr hs,MoufangLoop.one_mul] using left N t h

theorem right_in (hs : t ∈ N) (h : test N a b d) : test N (a*t) (b*t) d := by
  simpa only [(LoopQuotient.mk_eq_one_iff N).mpr hs,MoufangLoop.mul_one] using right N t h

theorem endpoints (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (h : test N 1 a d ∨ test N 1 c d) :
    test N ((a*b)*c) (a*(b*c)) d := by
  rcases h with h|h
  · have l := right_in N hc (right_in N hb h)
    have r := right_in N (N.mul_mem hb hc) h
    rw [MoufangLoop.one_mul] at l r
    exact chain N (flip N l) r
  · have l := left_in N (N.mul_mem ha hb) h
    have r := left_in N ha (left_in N hb h)
    rw [MoufangLoop.mul_one] at l r
    exact chain N (flip N l) r

/-- On a common test fibre we can cancel a single point. -/
theorem shared (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (p : test N 1 a d) (q : test N 1 c d) : Assoc a b c := by
  let π := LoopQuotient.mk N
  have quiet {v z : Q} (h : test N 1 v d) (hz : π z = d⁻¹) : (L v * R v) z = z := by
    have eq : π z⁻¹ = d := by unfold π at *; rw [LoopQuotient.mk_inv,hz,inv_inv]
    simpa only [Equiv.Perm.mul_apply,L_apply,R_apply,← flexible,reflAt,inv_inv,
      MoufangLoop.one_mul,MoufangLoop.mul_one] using (h z⁻¹ eq).symm
  have stay {v z : Q} (hv : v ∈ N) (hz : π z = d⁻¹) : π ((R v)⁻¹ z) = d⁻¹ := by
    unfold π at *
    rw [R_symm_apply,LoopQuotient.mk_mul,LoopQuotient.mk_inv,
      (LoopQuotient.mk_eq_one_iff N).mpr hv,hz,inv_one,MoufangLoop.mul_one]
  obtain ⟨u,hu⟩ := LoopQuotient.mk_surjective N d⁻¹
  have hz : π ((L b * (R a)⁻¹) u) = d⁻¹ := by
    change π b * π ((R a)⁻¹ u) = _
    rw [stay ha hu]
    unfold π
    rw [(LoopQuotient.mk_eq_one_iff N).mpr hb,MoufangLoop.one_mul]
  have e1 := quiet q hu
  have e2 := quiet q (stay ha hu)
  have e3 := quiet p hz
  have e4 := quiet p (stay hc hz)
  have eq : L (a*b*c) u = L (a*(b*c)) u := by
    rw [L_mul_eq_Rinv_L_P (a*b) c,L_mul_eq_P_L_Rinv a b,
      L_mul_eq_P_L_Rinv a (b*c),L_mul_eq_Rinv_L_P b c,
      mul_assoc _ (L c) (R c),mul_assoc _ (L c) (R c)]
    simp only [Equiv.Perm.mul_apply] at e1 e2 e3 e4 ⊢
    rw [e1,e2,e3,e4]
  exact mul_right_cancel eq

variable [Fintype Q]

noncomputable def good (a b : Q) : Finset (LoopQuotient N) := Finset.univ.filter (test N a b)

@[simp] theorem mem_good : d ∈ good N a b ↔ test N a b d := by simp [good]

def Step (m : ℕ) (a b : Q) : Prop :=
  LoopQuotient.mk N a = LoopQuotient.mk N b ∧ m ≤ (good N a b).card

variable {m : ℕ}

theorem step_left (s : Q) (h : Step N m a b) : Step N m (s*a) (s*b) := by
  refine ⟨by rw [LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1],h.2.trans ?_⟩
  refine Finset.card_le_card_of_injOn (L (LoopQuotient.mk N s)) ?_ (Equiv.injective _).injOn
  intro z hz
  exact (mem_good N).mpr (left N s ((mem_good N).mp hz))

theorem step_right (s : Q) (h : Step N m a b) : Step N m (a*s) (b*s) := by
  refine ⟨by rw [LoopQuotient.mk_mul,LoopQuotient.mk_mul,h.1],h.2.trans ?_⟩
  refine Finset.card_le_card_of_injOn (R (LoopQuotient.mk N s)) ?_ (Equiv.injective _).injOn
  intro z hz
  exact (mem_good N).mpr (right N s ((mem_good N).mp hz))

theorem origin (h : Step N m 1 a) : a ∈ N := (LoopQuotient.mk_eq_one_iff N).mp h.1.symm

theorem adjoint (hm : 0 < m)
    (maximal : ∀ u v : Q, LoopQuotient.mk N u = LoopQuotient.mk N v →
      u ≠ v → (good N u v).card ≤ m)
    (h : Step N m 1 a) (k : Step N m 1 c) (hb : b ∈ N) : Assoc a b c := by
  have ha := origin N h
  have hc := origin N k
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (hm.trans_le k.2)
  by_cases e : d ∈ good N 1 a
  · exact shared N ha hb hc ((mem_good N).mp e) ((mem_good N).mp hd)
  by_contra hn
  have eq : LoopQuotient.mk N (a*b*c) = LoopQuotient.mk N (a*(b*c)) :=
    ((LoopQuotient.mk_eq_one_iff N).mpr (N.mul_mem (N.mul_mem ha hb) hc)).trans
      ((LoopQuotient.mk_eq_one_iff N).mpr (N.mul_mem ha (N.mul_mem hb hc))).symm
  have sub : insert d (good N 1 a) ⊆ good N (a*b*c) (a*(b*c)) := by
    intro z hz
    apply (mem_good N).mpr
    apply endpoints N ha hb hc
    rcases Finset.mem_insert.mp hz with rfl|p
    · exact Or.inr ((mem_good N).mp hd)
    · exact Or.inl ((mem_good N).mp p)
  have le := (Finset.card_le_card sub).trans (maximal _ _ eq hn)
  rw [Finset.card_insert_of_notMem e] at le
  have := h.2
  omega

end MoufangAssoc.Research.FibreMatch
