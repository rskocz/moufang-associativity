import ParityOrder

/-! # A direct statement for multiplication tables -/
namespace MoufangAssoc.Research

open MoufangAssoc.Audit
universe u

/-- The sharp bound and both implications of equality from a single Moufang law
in all orders below 96, all odd orders and all orders at most eleven times a
prime with an integral multiplier, and all orders with at most three
prime factors counted with multiplicity. -/
theorem table_parity {L : Type u} [Mul L] [One L] [Fintype L]
    (unitL : ∀ a : L, 1 * a = a) (unitR : ∀ a : L, a * 1 = a)
    (left : ∀ a : L, Function.Bijective (fun b : L => a * b))
    (right : ∀ b : L, Function.Bijective (fun a : L => a * b))
    (mid : ∀ x y z : L, (x * y) * (z * x) = (x * (y * z)) * x)
    (hn : ¬ ∀ x y z : L, (x * y) * z = x * (y * z))
    (hsize : Fintype.card L < 96 ∨ Odd (Fintype.card L) ∨
      (Fintype.card L).primeFactorsList.length ≤ 3 ∨
      ∃ p a : ℕ, Nat.Prime p ∧ a ≤ 11 ∧ Fintype.card L = a * p) :
    64 * count L ≤ 43 * Fintype.card L ^ 3 ∧
    (64 * count L = 43 * Fintype.card L ^ 3 ↔
      ∃ π : L → (Fin 3 → ZMod 2), (∀ x y, π (x * y) = π x + π y) ∧
        Function.Surjective π ∧ (∀ n, π n = 0 ↔ ∀ a b,
          (n * a) * b = n * (a * b) ∧ (a * n) * b = a * (n * b) ∧
          (a * b) * n = a * (b * n))) := by
  let instL : MoufangLoop L := fromSingleLaw unitL unitR left right mid
  have neL : Nonempty L := ⟨1⟩
  have hpos : (0 : ℚ) < (Fintype.card L : ℚ) ^ 3 := by positivity
  have probEq : assocProb L = 43 / 64 ↔ 64 * count L = 43 * Fintype.card L ^ 3 := by
    rw [count_agrees, div_eq_div_iff hpos.ne' (by norm_num), mul_comm _ (64 : ℚ)]
    norm_cast
  have excluded : ¬ ParityOrder (Fintype.card L) := by
    rcases hsize with h | h | h | h
    · exact fun e => h.not_ge e.ge
    · exact fun e => (Nat.not_even_iff_odd.mpr h) e.1
    · exact fun e => by have := e.four_factors; omega
    · obtain ⟨p,a,hp,ha,e⟩ := h
      exact fun g => (show a < 12 by omega).not_ge (g.graph.prime_multiple hp e)
  obtain ⟨bound,eqv⟩ := parity_order_test (Q := L) hn (Or.inr excluded)
  constructor
  · rw [count_agrees, div_le_div_iff₀ hpos (by norm_num), mul_comm _ (64 : ℚ)] at bound
    exact_mod_cast bound
  constructor
  · intro hc
    obtain ⟨φ, hm⟩ := eqv.mp (probEq.mpr hc)
    let N := nucleusNormalSubloop L
    have hz : φ 1 = 0 := by
      have h1 := hm 1 1
      rw [MoufangLoop.one_mul] at h1
      exact add_left_cancel (show φ 1 + φ 1 = φ 1 + 0 by rw [← h1, add_zero])
    refine ⟨φ ∘ LoopQuotient.mk N, (fun a b => hm (LoopQuotient.mk N a) (LoopQuotient.mk N b)),
      φ.surjective.comp (LoopQuotient.mk_surjective N), ?_⟩
    intro n
    have hk : φ (LoopQuotient.mk N n) = 0 ↔ n ∈ Nucleus L := by
      rw [← hz, φ.injective.eq_iff]
      exact LoopQuotient.mk_eq_one_iff N
    exact hk.trans mem_nucleus_iff
  · rintro ⟨π, hm, hs, hk⟩
    exact probEq.mp (ahmadidelir_conjecture_converse π hm hs
      (fun n => (hk n).trans mem_nucleus_iff.symm)).1

/-! ## A concrete obstruction to relying on block tests alone -/
namespace Example77

def adj (i j : Fin 77) : Bool :=
  let d := j.val + 77 - i.val
  (d % 7 == 1 || d % 7 == 3 || d % 7 == 4 || d % 7 == 6) &&
    (d % 11 == 1 || d % 11 == 3 || d % 11 == 5 ||
      d % 11 == 6 || d % 11 == 8 || d % 11 == 10)

def common (i j : Fin 77) :=
  (Finset.univ.filter (fun k => adj i k = true ∧ adj j k = true)).card

set_option maxHeartbeats 4000000 in
theorem alone : ∀ j : Fin 77,
    (∀ z, adj 0 z ≠ true → (adj 2 z = true ↔ adj j z = true)) → j = 2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem forces : ∀ j : Fin 77,
    common j 2 = common 4 0 → common j 0 = common 4 2 → adj 4 j = true := by
  decide +kernel

/-- Even without assuming an obstruction, no failure graph with this
specified base row can have this adjacency table. -/
theorem exclude {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
    (l : Fin 77 ≃ Vertex x y) (base : l 0 = cls x y 1)
    (table : ∀ i j, Edge (l i) (l j) ↔ adj i j = true) : False := by
  classical
  have clear : ¬ Edge (cls x y 1) (l 2) := by rw [← base,table]; decide
  have uniq (j : Vertex x y)
      (h : ∀ z, ¬ Edge (cls x y 1) z → (Edge (l 2) z ↔ Edge j z)) : j = l 2 := by
    obtain ⟨k,rfl⟩ := l.surjective j
    apply congrArg l
    apply alone k
    intro z hz
    rw [← table,← table]
    exact h _ (by rw [← base,table]; exact hz)
  have count (i j : Fin 77) : (nb (l i) ∩ nb (l j)).card = common i j := by
    symm
    apply Finset.card_equiv l
    intro z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,mem_nb,table]
  obtain ⟨w,ne,a,b⟩ := swap_test clear uniq (l 4)
  obtain ⟨k,rfl⟩ := l.surjective w
  rw [← base,count,count] at a b
  exact ne ((table _ _).mpr (forces k a b))

end Example77

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.Example77.exclude

#print axioms MoufangAssoc.Research.table_parity
#print axioms MoufangAssoc.Research.parity_reduction
#print axioms MoufangAssoc.Research.finish_parity
