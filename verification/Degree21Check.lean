import TableCheck

/-! Regression checks for the former numerical boundary and reduction.
These checks import the final theorem. The proof in TableCheck does not import them. -/
namespace MoufangAssoc.Research
open scoped Classical
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y : Q}

/-- The old arithmetic conditions alone permit the boundary. -/
theorem old_boundary : FitsProfile 64 21 :=
  ⟨by decide, by decide, 2, 16, by decide, by decide, by decide, by decide⟩

/-- Convert the two new estimates into a bound on the graph degree.
Here k is the common class size and b counts elements in full failure blocks. -/
theorem graph_budget {k q r b : ℕ} (pos : 0 < k)
    (quarter : k*q ≤ 4*b) (budget : k*q + 7*b ≤ 8*(k*r)) :
    11*q ≤ 32*r := by
  have h : 11*(k*q) ≤ 32*(k*r) := by omega
  rw [Nat.mul_left_comm 11,Nat.mul_left_comm 32] at h
  exact Nat.le_of_mul_le_mul_left h pos

theorem at_sixty_four {r : ℕ} (bound : 11*64 ≤ 32*r) : 22 ≤ r := by omega

theorem incompatible {q r : ℕ} (sparse : 3*r < q) (bound : 11*q ≤ 32*r) :
    False := by omega

theorem Obstruction.no_twenty_one (obs : Obstruction Q) (ep : ExceptionalPair x y)
    (deg : ∀ i : Vertex x y, (nb i).card = 21)
    (size : 64 ≤ Fintype.card (Vertex x y)) : False :=
  obs.no_degree ep.proper ep.large deg (by omega)

/-- This is exactly the input that the previous snapshot had left open. -/
theorem profile_eliminated (obs : Obstruction Q) (x y : Q) : ¬ ProfilePair x y := by
  intro ep
  obtain ⟨_,deg,_,shape⟩ := ep.shape
  exact obs.no_degree ep.proper ep.large deg shape.1

theorem via_previous_profile (hn : ¬ IsAssociative Q) : Conclusion Q :=
  finish_profile (fun _ _ _ obs a b => profile_eliminated obs a b) hn

/-- The equality conclusion also gives the original pointwise determinant test.
No choice of isomorphism is required as an input. -/
theorem at_equality (hn : ¬ IsAssociative Q) (eq : assocProb Q = 43 / 64) :
    ∃ π : Q → (Fin 3 → ZMod 2), (∀ x y, π (x*y) = π x + π y) ∧
      Function.Surjective π ∧ (∀ n, π n = 0 ↔ n ∈ Nucleus Q) ∧
      (∀ a b c, Assoc a b c ↔ det3 (π a) (π b) (π c) = 0) := by
  obtain ⟨φ,hom⟩ := (ahmadidelir_unconditional hn).2.mp eq
  let N := nucleusNormalSubloop Q
  let π := φ ∘ LoopQuotient.mk N
  have mul : ∀ a b, π (a*b) = π a + π b := fun a b =>
    hom (LoopQuotient.mk N a) (LoopQuotient.mk N b)
  have surj := φ.surjective.comp (LoopQuotient.mk_surjective N)
  have zero : φ 1 = 0 := by
    have m := hom 1 1
    rw [MoufangLoop.one_mul] at m
    exact add_left_cancel (show φ 1 + φ 1 = φ 1 + 0 by rw [← m,add_zero])
  have ker : ∀ n, π n = 0 ↔ n ∈ Nucleus Q := by
    intro n
    change φ (LoopQuotient.mk N n) = 0 ↔ n ∈ Nucleus Q
    rw [← zero,φ.injective.eq_iff]
    exact LoopQuotient.mk_eq_one_iff N
  exact ⟨π,mul,surj,ker,(ahmadidelir_conjecture_converse π mul surj ker).2⟩

#check @Obstruction.no_twenty_one
#check @via_previous_profile
#print axioms old_boundary
#print axioms graph_budget
#print axioms at_sixty_four
#print axioms incompatible
#print axioms Obstruction.no_twenty_one
#print axioms profile_eliminated
#print axioms via_previous_profile

#check @at_equality
#print axioms at_equality
#check @MoufangAssoc.ahmadidelir_sharpness
#print axioms MoufangAssoc.ahmadidelir_sharpness

end MoufangAssoc.Research
