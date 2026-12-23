import PrimeHarmonic

/-! # Affine permutations of a symmetric prime circulant graph -/
namespace MoufangAssoc.Research.PrimeGraph
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {D : Finset (ZMod p)}

theorem Harm.bound (ne : D.Nonempty) (zero : 0 ∉ D) (small : D.card < p)
    {P : (ZMod p)[X]} (h : Harm D P) (hp : P.natDegree < p) :
    P.natDegree < D.card := by
  by_contra! le
  let Q := ∏ i ∈ D, (X - C i)
  have hq : Q.natDegree ≤ D.card := by
    simp [Q]
  have bad := h.down hp (hq.trans le) 0
  have hh (t : ZMod p) (ht : t ∈ D) : Q.eval (0+t) = 0 := by
    rw [zero_add]
    unfold Q
    rw [eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  rw [Finset.sum_eq_zero hh] at bad
  apply (mul_ne_zero _ _ bad.symm)
  · exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr ne) small)
  · unfold Q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have : i ≠ 0 := fun e => zero (e ▸ hi)
    simp [this]

theorem Harm.move {Q F : (ZMod p)[X]} (h : Harm D Q)
    (f : Equiv.Perm (ZMod p)) (he : ∀ i, F.eval i = f i)
    (pres : ∀ i j, j-i ∈ D ↔ f j - f i ∈ D) : Harm D (Q.comp F) := by
  intro z
  simp only [eval_comp,he]
  rw [← h (f z)]
  apply Finset.sum_nbij' (fun t => f (z+t) - f z) (fun t => f.symm (f z+t) - z)
  · intro a ha
    rw [← pres,add_sub_cancel_left]
    exact ha
  · intro a ha
    rw [pres,f.apply_symm_apply,add_sub_cancel_left]
    exact ha
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    simp

theorem affine (ne : D.Nonempty) (zero : 0 ∉ D) (small : 2*D.card < p)
    (sym : ∀ t ∈ D, -t ∈ D)
    (f : Equiv.Perm (ZMod p)) (pres : ∀ i j, j-i ∈ D ↔ f j - f i ∈ D) :
    ∃ a b : ZMod p, ∀ i, f i = a*i+b := by
  have sum : (∑ t ∈ D, t) = 0 := by
    have eq : (∑ t ∈ D, t) = ∑ t ∈ D, -t :=
      Finset.sum_nbij' Neg.neg Neg.neg sym sym (fun i _ => neg_neg _)
        (fun i _ => neg_neg _) (fun i _ => (neg_neg _).symm)
    rw [Finset.sum_neg_distrib] at eq
    have pos := Finset.card_pos.mpr ne
    have two : (2 : ZMod p) ≠ 0 := by
      have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
      simpa using h
    exact (mul_eq_zero.mp (show (2 : ZMod p)*(∑ t ∈ D, t) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp eq)).resolve_left two
  have hX : Harm D X := by
    intro z
    simp only [eval_X]
    rw [Finset.sum_add_distrib,sum,add_zero,Finset.sum_const,nsmul_eq_mul]
  obtain ⟨F,hp,he⟩ := interpolate f
  have hf : Harm D F := by simpa using hX.move f he pres
  suffices lt : F.natDegree ≤ 1 by
    refine ⟨F.coeff 1,F.coeff 0,fun i => ?_⟩
    simpa only [eval_add,eval_C,eval_mul,eval_X,he] using
      congrArg (eval i) (eq_X_add_C_of_natDegree_le_one lt)
  by_contra! big
  let A := (Finset.range p).filter (fun n => ∃ P : (ZMod p)[X], Harm D P ∧ P.natDegree = n)
  have mem : F.natDegree ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp,F,hf,rfl⟩
  let k := A.max' ⟨_,mem⟩
  obtain ⟨hk,P,hP,ek⟩ := Finset.mem_filter.mp (show k ∈ A from A.max'_mem _)
  have pk : P.natDegree < p := ek.symm ▸ Finset.mem_range.mp hk
  have kd := hP.bound ne zero (by omega) pk
  have fk : F.natDegree ≤ k := Finset.le_max' A _ mem
  let j := k / F.natDegree + 1
  have pos : 0 < F.natDegree := by omega
  have le : j ≤ k := by
    have h := Nat.div_mul_le_self k F.natDegree
    have l := Nat.mul_le_mul_left (k / F.natDegree) (show 2 ≤ F.natDegree by omega)
    unfold j
    omega
  have jl : k < j * F.natDegree :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have ju : j * F.natDegree < p := by
    have h := Nat.div_mul_le_self k F.natDegree
    unfold j
    rw [Nat.add_mul,one_mul]
    omega
  have hj := hP.down (g := X^j) pk (by simpa [ek] using le)
  have step := hj.move f he pres
  have use : j * F.natDegree ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ju,_,step,?_⟩
    rw [natDegree_comp,natDegree_pow,natDegree_X,mul_one]
  exact jl.not_ge (Finset.le_max' A _ use)

end MoufangAssoc.Research.PrimeGraph
