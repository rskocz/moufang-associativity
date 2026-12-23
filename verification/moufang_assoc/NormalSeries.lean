import Reduction

/-!
# Normal series with associative factors

In a nontrivial quotient, the first term of the series with nontrivial image
has associative image. This rules out the nonassociative monolith in
`Research.counterexample` without any classification theorem.
-/

namespace MoufangAssoc.Research

/-- A finite ascending series of subloops normal in the whole loop.
Associativity in each factor is expressed by membership of the associator
in the preceding term. The factors need not be abelian. -/
def HasAssociativeNormalSeries (Q : Type*) [MoufangLoop Q] : Prop :=
  ∃ (n : ℕ) (K : ℕ → NormalSubloop Q), K 0 = ⊥ ∧ K n = ⊤ ∧
    ∀ i < n, (K i).carrier ⊆ (K (i + 1)).carrier ∧
      ∀ a ∈ K (i + 1), ∀ b ∈ K (i + 1), ∀ c ∈ K (i + 1),
        ((a * b) * c) * (a * (b * c))⁻¹ ∈ K i

variable {Q : Type*} [MoufangLoop Q]

/-- Every nontrivial homomorphic image has a nontrivial associative normal subloop. -/
theorem HasAssociativeNormalSeries.group_in_image (series : HasAssociativeNormalSeries Q)
    {R : Type*} [MoufangLoop R] (π : Q → R)
    (hm : ∀ x y, π (x * y) = π x * π y) (hs : Function.Surjective π)
    (hne : ∃ r : R, r ≠ 1) :
    ∃ B : NormalSubloop R, B ≠ ⊥ ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Assoc a b c := by
  classical
  obtain ⟨n, K, hbot, htop, steps⟩ := series
  let P (j : ℕ) := ∃ x ∈ K j, π x ≠ 1
  have htop' : P n := by
    obtain ⟨r, hr⟩ := hne
    obtain ⟨x, rfl⟩ := hs r
    exact ⟨x, by rw [htop]; exact NormalSubloop.mem_top, hr⟩
  have hbot' : ¬ P 0 := by
    rintro ⟨x, hx, hne⟩
    rw [hbot, NormalSubloop.mem_bot] at hx
    subst x
    exact hne (NormalSubloop.ker π hm).one_mem
  have hex : ∃ j, P j := ⟨n, htop'⟩
  have hfirst : P (Nat.find hex) := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := fun he => hbot' (he ▸ hfirst)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hil : i < n := by
    have hle := Nat.find_min' hex htop'
    rw [hi] at hle
    exact hle
  have hzero (x : Q) (hx : x ∈ K i) : π x = 1 := by
    by_contra h
    exact Nat.find_min hex (show i < Nat.find hex by rw [hi]; exact Nat.lt_succ_self i)
      ⟨x, hx, h⟩
  rw [hi] at hfirst
  obtain ⟨B, hB⟩ := normalSubloop_image_of_surj π hm hs (K (i + 1))
  refine ⟨B, ?_, ?_⟩
  · obtain ⟨x, hx, hne⟩ := hfirst
    have hmem : π x ∈ B.carrier := by
      rw [hB]
      exact ⟨x, hx, rfl⟩
    intro h
    rw [h] at hmem
    exact hne (NormalSubloop.mem_bot.mp hmem)
  · have lift (a : R) (ha : a ∈ B) : ∃ x ∈ K (i + 1), π x = a := by
      change a ∈ B.carrier at ha
      rw [hB] at ha
      exact ha
    intro a ha b hb c hc
    obtain ⟨x, hx, rfl⟩ := lift a ha
    obtain ⟨y, hy, rfl⟩ := lift b hb
    obtain ⟨z, hz, rfl⟩ := lift c hc
    have hd := hzero _ ((steps i hil).2 x hx y hy z hz)
    have eq := congrArg (· * π (x * (y * z))) hd
    rw [← hm, inv_mul_cancel_right, MoufangLoop.one_mul, hm, hm, hm, hm] at eq
    exact eq

/-- The sharp bound and the full equality criterion for finite nonassociative
Moufang loops admitting a normal series with associative factors. -/
theorem normal_series [Fintype Q] (hn : ¬ IsAssociative Q)
    (series : HasAssociativeNormalSeries Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R, l, f, π, hm, hs, obs⟩ := counterexample hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  obtain ⟨A, _, hmono, a, ha, b, hb, c, hc, bad⟩ := obs.monolith
  have hne : a ≠ 1 := by
    intro h
    apply bad
    simp [Assoc, h]
  obtain ⟨B, hB, hassoc⟩ := series.group_in_image π hm hs ⟨a, hne⟩
  exact bad (hassoc a (hmono B hB ha) b (hmono B hB hb) c (hmono B hB hc))

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.normal_series
