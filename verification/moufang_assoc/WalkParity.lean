import BlockParity

/-! # Counting walks modulo a prime via commuting translations -/
namespace MoufangAssoc.Research.Walk
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}

/-- The matrix with one entry in each row, at the indicated column. -/
noncomputable def step (p : ℕ) (f : V → V) : Matrix V V (ZMod p) :=
  Matrix.of (fun i j => if f i = j then 1 else 0)

omit [Fintype V] in
theorem entry (f : V → V) (i j : V) :
    step p f i j = if f i = j then 1 else 0 := rfl

theorem step_mul (f g : V → V) : step p f * step p g = step p (g ∘ f) := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _) (by
    intro b _ hn
    rw [entry,ite_eq_right (Ne.symm hn),zero_mul])]
  simp [entry]

theorem step_pow (f : V → V) (n : ℕ) : step p f ^ n = step p (f^[n]) := by
  induction n with
  | zero =>
    ext i j
    rw [pow_zero,Matrix.one_apply,entry]
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ',ih,step_mul,Function.iterate_succ]

variable [Fact p.Prime]

theorem power_sum (D : Finset V) (f : V → V → V)
    (comm : ∀ a b c, f a (f b c) = f b (f a c)) :
    (∑ a ∈ D, step p (f a)) ^ p = ∑ a ∈ D, step p ((f a)^[p]) := by
  have vanish : (p : Matrix V V (ZMod p)) = 0 := by
    ext i j
    rw [Matrix.natCast_apply]
    split <;> simp
  induction D using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | @insert a D ha ih =>
    have hc : Commute (step p (f a)) (∑ b ∈ D, step p (f b)) := by
      apply Commute.sum_right
      intro b _
      rw [Commute,SemiconjBy,step_mul,step_mul]
      exact congrArg (step p) (funext (fun c => comm b a c))
    rw [Finset.sum_insert ha,Finset.sum_insert ha,hc.add_pow_prime_eq' (Fact.out : p.Prime),
      vanish,zero_mul,add_zero,ih,step_pow]

/-- A second presentation by commuting translations must preserve every
colour under p-fold repetition when the colour matrix satisfies M^p=M. -/
theorem closure (D : Finset V) (f : V → V → V)
    (comm : ∀ a b c, f a (f b c) = f b (f a c)) (o : V) (base : ∀ a, f a o = a)
    (fixed : (∑ a ∈ D, step p (f a)) ^ p = ∑ a ∈ D, step p (f a))
    (a : V) (ha : a ∈ D) : (f a)^[p] o ∈ D := by
  rw [power_sum D f comm] at fixed
  let phi (i : V) := (f i)^[p] o
  have sub : D ⊆ D.image phi := by
    intro b hb
    by_contra ne
    have avoid (i : V) (hi : i ∈ D) : (f i)^[p] o ≠ b :=
      fun h => ne (Finset.mem_image.mpr ⟨i,hi,h⟩)
    have h := congrArg (fun A : Matrix V V (ZMod p) => A o b) fixed
    simp only [Matrix.sum_apply,entry,base] at h
    rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (avoid i hi)),
        Finset.sum_eq_single_of_mem b hb (fun i _ ne => ite_eq_right ne),ite_eq_left rfl] at h
    exact zero_ne_one h
  have eq := Finset.eq_of_subset_of_card_le sub Finset.card_image_le
  exact eq.symm ▸ (Finset.mem_image_of_mem phi ha)

end MoufangAssoc.Research.Walk

namespace MoufangAssoc.Research.BinaryBlocks
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable (B : BinaryBlocks x y)

noncomputable def layer (k p : ℕ) : Matrix (LoopQuotient B.N) (LoopQuotient B.N) (ZMod p) :=
  Matrix.of fun i j => if B.profile (i*j) = k then 1 else 0

noncomputable def level (k : ℕ) : Finset (LoopQuotient B.N) :=
  Finset.univ.filter (fun a => B.profile a = k)

theorem layer_sum (f : LoopQuotient B.N → LoopQuotient B.N → LoopQuotient B.N)
    (bij : ∀ i, Function.Bijective (fun a => f a i))
    (col : ∀ i a, B.profile (i*f a i) = B.profile a) (k p : ℕ) :
    B.layer k p = ∑ a ∈ B.level k, Walk.step p (f a) := by
  ext i j
  rw [layer,Matrix.of_apply,Matrix.sum_apply,level,Finset.sum_filter]
  obtain ⟨a,rfl⟩ := (bij i).2 j
  rw [col,Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (by
    intro b _ ne
    have hn : f b i ≠ f a i := fun h => ne ((bij i).1 h)
    simp [Walk.entry,hn])]
  simp [Walk.entry]

theorem layer_prime (k p : ℕ) [Fact p.Prime] (odd : Odd p) :
    B.layer k p ^ p = B.layer k p := by
  let f (a i : LoopQuotient B.N) := a*i
  have comm (a b c : LoopQuotient B.N) : f a (f b c) = f b (f a c) := by
    unfold f
    rw [← B.assoc, B.comm a b,B.assoc]
  rw [B.layer_sum f (fun i => (R i).bijective)
    (fun i a => by unfold f; rw [B.comm a i,B.cancel]),Walk.power_sum _ _ comm]
  apply Finset.sum_congr rfl
  intro a _
  have e : (f a)^[p] = f a := by
    have sq : (f a)^[2] = id := funext (B.cancel a)
    obtain ⟨m,hm⟩ := odd
    rw [hm,Function.iterate_add,Function.iterate_mul,sq]
    simp
  rw [e]

end MoufangAssoc.Research.BinaryBlocks
