import WalkParity

/-! # Odd multiples preserve every block weight

Any abelian translation labelling of the graph gives another way to
count walks on the binary quotient. Compare the two counts for each
odd prime, then use induction on products.
-/

namespace MoufangAssoc.Research
open scoped Classical

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

/-- An additive labelling of the blocks can have repeated labels. It
need only come from a translation invariant partition of the index group. -/
structure BlockChart (B : BinaryBlocks x y) (A : Type*) [AddCommGroup A] where
  π : A → LoopQuotient B.N
  onto : Function.Surjective π
  zero : π 0 = 1
  congr : ∀ {a b}, π a = π b → ∀ c, π (a+c) = π (b+c)
  weight : ∀ a b, B.profile (π a * π (a+b)) = B.profile (π b)

namespace BlockChart
variable {B : BinaryBlocks x y} {A : Type*} [AddCommGroup A] (C : BlockChart B A)

noncomputable def add (i j : LoopQuotient B.N) :=
  C.π (Function.surjInv C.onto i + Function.surjInv C.onto j)

theorem add_eq (a b : A) : C.add (C.π a) (C.π b) = C.π (a+b) := by
  unfold add
  rw [C.congr (Function.surjInv_eq C.onto (C.π a)),add_comm a,
    C.congr (Function.surjInv_eq C.onto (C.π b)),add_comm b]

theorem add_bij (i : LoopQuotient B.N) : Function.Bijective (fun j => C.add j i) := by
  obtain ⟨a,rfl⟩ := C.onto i
  apply Finite.surjective_iff_bijective.mp
  intro j
  obtain ⟨b,rfl⟩ := C.onto j
  exact ⟨C.π (b-a),by simp [C.add_eq]⟩

theorem add_commute (i j k : LoopQuotient B.N) :
    C.add i (C.add j k) = C.add j (C.add i k) := by
  obtain ⟨a,rfl⟩ := C.onto i
  obtain ⟨b,rfl⟩ := C.onto j
  obtain ⟨c,rfl⟩ := C.onto k
  rw [C.add_eq,C.add_eq,C.add_eq,C.add_eq,add_left_comm]

theorem add_color (i j : LoopQuotient B.N) :
    B.profile (i*C.add j i) = B.profile j := by
  obtain ⟨a,rfl⟩ := C.onto i
  obtain ⟨b,rfl⟩ := C.onto j
  rw [C.add_eq,add_comm b,C.weight]

theorem iter (a : A) (n : ℕ) : (C.add (C.π a))^[n] 1 = C.π (n • a) := by
  induction n with
  | zero => simp [C.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,C.add_eq,succ_nsmul,add_comm]

theorem prime_weight (a : A) (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) :
    B.profile (C.π (p • a)) = B.profile (C.π a) := by
  have : Fact p.Prime := ⟨hp⟩
  let k := B.profile (C.π a)
  have mat := B.layer_prime k p ho
  rw [B.layer_sum C.add C.add_bij C.add_color] at mat
  have base (i : LoopQuotient B.N) : C.add i 1 = i := by
    obtain ⟨b,rfl⟩ := C.onto i
    rw [← C.zero,C.add_eq,add_zero]
  have ha : C.π a ∈ B.level k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have h := Walk.closure _ _ C.add_commute 1 base mat _ ha
  rw [C.iter] at h
  exact (Finset.mem_filter.mp h).2

theorem odd_weight (a : A) (n : ℕ) (ho : Odd n) :
    B.profile (C.π (n • a)) = B.profile (C.π a) := by
  induction n using Nat.recOnMul generalizing a with
  | zero => exact False.elim (by simp at ho)
  | one => rw [one_smul]
  | prime p hp => exact C.prime_weight a p hp ho
  | mul m n ih ik =>
    obtain ⟨hm,hn⟩ := Nat.odd_mul.mp ho
    rw [mul_smul,ih _ hm,ik _ hn]

end BlockChart

/-- Simultaneous translation symmetry on row and column vertices. -/
structure AdditiveGraph (x y : Q) (A : Type*) [AddCommGroup A] where
  l : A ≃ Vertex x y
  base : l 0 = cls x y 1
  act : ∀ i j z, Edge (l i) (l j) ↔ Edge (l (i+z)) (l (j+z))

namespace AdditiveGraph
variable {A : Type*} [AddCommGroup A] (G : AdditiveGraph x y A)

noncomputable def move (z : A) : Equiv.Perm (Vertex x y) :=
  (G.l.symm.trans (Equiv.addRight z)).trans G.l

omit [Fintype Q] in
@[simp] theorem move_l (z a : A) : G.move z (G.l a) = G.l (a+z) := by simp [move]

omit [Fintype Q] in
theorem move_edge (i j : Vertex x y) (z : A) :
    Edge (G.move z i) (G.move z j) ↔ Edge i j := by
  obtain ⟨a,rfl⟩ := G.l.surjective i
  obtain ⟨b,rfl⟩ := G.l.surjective j
  rw [G.move_l,G.move_l,← G.act]

theorem chart (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (B : BinaryBlocks x y) (hb : ∀ i j, B.lab i = B.lab j ↔ Block i j) :
    ∃ C : BlockChart B A, ∀ a, C.π a = B.lab (G.l a) := by
  have stable {a b : A} (h : B.lab (G.l a) = B.lab (G.l b)) (c : A) :
      B.lab (G.l (a+c)) = B.lab (G.l (b+c)) := by
    rw [hb,← G.move_l,← G.move_l c b]
    exact block_move (G.move c).surjective (fun i j => G.move_edge i j c) ((hb _ _).mp h)
  refine ⟨⟨B.lab ∘ G.l,B.onto.comp G.l.surjective,?_,fun h c => stable h c,?_⟩,fun _ => rfl⟩
  · rw [Function.comp_apply,G.base,B.project]; rfl
  · intro a b
    simp only [Function.comp_apply]
    rw [← B.weight_eq hm]
    · unfold BinaryBlocks.profile BinaryBlocks.weight
      rw [← G.base]
      symm
      apply Finset.card_equiv (G.move a)
      intro i
      obtain ⟨u,rfl⟩ := G.l.surjective i
      have e : B.lab (G.l (u+a)) = B.lab (G.l (a+b)) ↔ B.lab (G.l u) = B.lab (G.l b) := by
        rw [add_comm a b]
        exact ⟨fun h => by simpa using stable h (-a),fun h => stable h a⟩
      have act := G.act 0 u a
      rw [zero_add] at act
      simp only [Finset.mem_filter,mem_nb,G.move_l,e,act]

end AdditiveGraph
end MoufangAssoc.Research
