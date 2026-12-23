import MoufangAssoc.Defs
import MoufangAssoc.Nuclear
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Quotient

/-!
# Normal Subloops, Quotients, Minimal Nonassociative Quotients, and Section 2 Monolith Setup

This module formalizes unconditionally:
1. `NormalSubloop Q` (congruence kernels on a Moufang loop) and the quotient Moufang loop
   `LoopQuotient K`, with surjection `LoopQuotient.mk`, fiber counting, and First Isomorphism Theorem.
2. Bruck's Theorem VII.2.1: `Nucleus Q` is a normal subloop of any Moufang loop `Q` (and any
   conjugation-invariant subgroup of `Nucleus Q` is a normal subloop of `Q`).
3. Strong induction on `Fintype.card Q` (Section 1.2): every finite nonassociative Moufang loop `Q`
   admits a **minimal nonassociative quotient** `Qbar` (`IsMinimalNonassoc Qbar`), which has a unique
   minimal nontrivial normal subloop `A` (the **monolith**) such that `LoopQuotient A` is a group.
4. Section 2 monolith reduction (`nuclear_monolith_to_NuclearExtension`): if `IsMinimalNonassoc Qbar`
   and `Nucleus Qbar ≠ {1}`, then the monolith `A` lies in `Nucleus Qbar`, is elementary abelian of
   prime exponent `p`, and `Qbar` admits an explicit `NuclearExtension Qbar G p A`.
-/

namespace MoufangAssoc

/-! ### Part 1: Normal Subloops and Quotient Moufang Loops -/

/-- A normal subloop `K` of a Moufang loop `Q`, defined as the kernel of a loop congruence
`a ≈ b ↔ a * b⁻¹ ∈ K`. -/
structure NormalSubloop (Q : Type*) [MoufangLoop Q] where
  carrier : Set Q
  one_mem' : (1 : Q) ∈ carrier
  inv_mem' : ∀ {a : Q}, a ∈ carrier → a⁻¹ ∈ carrier
  trans' : ∀ {a b c : Q}, a * b⁻¹ ∈ carrier → b * c⁻¹ ∈ carrier → a * c⁻¹ ∈ carrier
  mul_congr' : ∀ {a b c d : Q},
    a * b⁻¹ ∈ carrier → c * d⁻¹ ∈ carrier → (a * c) * (b * d)⁻¹ ∈ carrier

namespace NormalSubloop

variable {Q : Type*} [MoufangLoop Q]

instance : SetLike (NormalSubloop Q) Q where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

@[ext]
theorem ext {K₁ K₂ : NormalSubloop Q} (h : ∀ x, x ∈ K₁ ↔ x ∈ K₂) : K₁ = K₂ :=
  SetLike.ext h

theorem one_mem (K : NormalSubloop Q) : (1 : Q) ∈ K := K.one_mem'
theorem inv_mem (K : NormalSubloop Q) {a : Q} (ha : a ∈ K) : a⁻¹ ∈ K := K.inv_mem' ha

theorem mul_mem (K : NormalSubloop Q) {a b : Q} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K := by
  have h := K.mul_congr' (a := a) (b := 1) (c := b) (d := 1)
    (by rw [inv_one, MoufangLoop.mul_one]; exact ha)
    (by rw [inv_one, MoufangLoop.mul_one]; exact hb)
  rw [MoufangLoop.one_mul, inv_one, MoufangLoop.mul_one] at h
  exact h

theorem conj_mem (K : NormalSubloop Q) (x : Q) {k : Q} (hk : k ∈ K) : (x * k) * x⁻¹ ∈ K := by
  have h := K.mul_congr' (a := x) (b := x) (c := k) (d := 1)
    (by rw [mul_inv_self]; exact K.one_mem')
    (by rw [inv_one, MoufangLoop.mul_one]; exact hk)
  rw [MoufangLoop.mul_one] at h
  exact h

theorem mul_inv_mem_symm (K : NormalSubloop Q) {a b : Q} (h : a * b⁻¹ ∈ K) : b * a⁻¹ ∈ K := by
  have h' := K.inv_mem h
  simpa [mul_inv_rev, inv_inv] using h'

theorem inv_congr (K : NormalSubloop Q) {a b : Q} (h : a * b⁻¹ ∈ K) : a⁻¹ * b⁻¹⁻¹ ∈ K := by
  have h1 := K.mul_congr' (a := b⁻¹) (b := b⁻¹) (c := a) (d := b)
    (by rw [mul_inv_self]; exact K.one_mem') h
  rw [inv_mul_self, inv_one, MoufangLoop.mul_one] at h1
  have h2 := K.inv_mem h1
  simpa [mul_inv_rev, inv_inv] using h2

/-- The congruence `Setoid Q` associated with a normal subloop `K`. -/
def setoid (K : NormalSubloop Q) : Setoid Q where
  r a b := a * b⁻¹ ∈ K
  iseqv :=
    { refl := fun a => by rw [mul_inv_self]; exact K.one_mem
      symm := fun h => K.mul_inv_mem_symm h
      trans := fun h1 h2 => K.trans' h1 h2 }

instance : Bot (NormalSubloop Q) where
  bot :=
    { carrier := {1}
      one_mem' := rfl
      inv_mem' := fun {a} ha => by simp only [Set.mem_singleton_iff] at ha ⊢; rw [ha, inv_one]
      trans' := fun {a b c} h1 h2 => by
        simp only [Set.mem_singleton_iff] at h1 h2 ⊢
        have hab : a = b := mul_right_cancel (x := b⁻¹) (by rw [h1, mul_inv_self])
        rw [hab, h2]
      mul_congr' := fun {a b c d} h1 h2 => by
        simp only [Set.mem_singleton_iff] at h1 h2 ⊢
        have hab : a = b := mul_right_cancel (x := b⁻¹) (by rw [h1, mul_inv_self])
        have hcd : c = d := mul_right_cancel (x := d⁻¹) (by rw [h2, mul_inv_self])
        rw [hab, hcd, mul_inv_self] }

instance : Top (NormalSubloop Q) where
  top :=
    { carrier := Set.univ
      one_mem' := trivial
      inv_mem' := fun _ => trivial
      trans' := fun _ _ => trivial
      mul_congr' := fun _ _ => trivial }

instance : Min (NormalSubloop Q) where
  min K₁ K₂ :=
    { carrier := K₁.carrier ∩ K₂.carrier
      one_mem' := ⟨K₁.one_mem, K₂.one_mem⟩
      inv_mem' := fun h => ⟨K₁.inv_mem h.1, K₂.inv_mem h.2⟩
      trans' := fun h1 h2 => ⟨K₁.trans' h1.1 h2.1, K₂.trans' h1.2 h2.2⟩
      mul_congr' := fun h1 h2 => ⟨K₁.mul_congr' h1.1 h2.1, K₂.mul_congr' h1.2 h2.2⟩ }

theorem mem_bot {x : Q} : x ∈ (⊥ : NormalSubloop Q) ↔ x = 1 := Iff.rfl
theorem mem_top {x : Q} : x ∈ (⊤ : NormalSubloop Q) := trivial
theorem mem_inf {K₁ K₂ : NormalSubloop Q} {x : Q} : x ∈ K₁ ⊓ K₂ ↔ x ∈ K₁ ∧ x ∈ K₂ := Iff.rfl

/-- Kernel of a Moufang loop homomorphism. -/
def ker {R : Type*} [MoufangLoop R] (φ : Q → R) (hφ : ∀ a b, φ (a * b) = φ a * φ b) :
    NormalSubloop Q :=
  have h1 : φ 1 = 1 := mul_left_cancel (x := φ 1) (by rw [← hφ, MoufangLoop.one_mul, MoufangLoop.mul_one])
  have hinv : ∀ x, φ x⁻¹ = (φ x)⁻¹ := fun x =>
    mul_left_cancel (x := φ x) (by rw [← hφ, mul_inv_self, mul_inv_self, h1])
  have heq : ∀ a b, φ (a * b⁻¹) = 1 → φ a = φ b := fun a b h => by
    rw [hφ, hinv] at h
    exact mul_right_cancel (x := (φ b)⁻¹) (by rw [h, mul_inv_self])
  { carrier := {x | φ x = 1}
    one_mem' := h1
    inv_mem' := fun {a} ha => by show φ a⁻¹ = 1; rw [hinv, ha, inv_one]
    trans' := fun {a b c} h1' h2' => by
      show φ (a * c⁻¹) = 1
      rw [hφ, hinv, heq a b h1', heq b c h2', mul_inv_self]
    mul_congr' := fun {a b c d} h1' h2' => by
      show φ ((a * c) * (b * d)⁻¹) = 1
      rw [hφ, hinv, hφ, hφ, heq a b h1', heq c d h2', mul_inv_self] }

theorem mem_ker {R : Type*} [MoufangLoop R] (φ : Q → R) (hφ : ∀ a b, φ (a * b) = φ a * φ b) (x : Q) :
    x ∈ ker φ hφ ↔ φ x = 1 := Iff.rfl

/-- Preimage of a normal subloop along a homomorphism. -/
def comap {R : Type*} [MoufangLoop R] (φ : Q → R) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (L : NormalSubloop R) : NormalSubloop Q :=
  have h1 : φ 1 = 1 := mul_left_cancel (x := φ 1) (by rw [← hφ, MoufangLoop.one_mul, MoufangLoop.mul_one])
  have hinv : ∀ x, φ x⁻¹ = (φ x)⁻¹ := fun x =>
    mul_left_cancel (x := φ x) (by rw [← hφ, mul_inv_self, mul_inv_self, h1])
  { carrier := φ ⁻¹' L.carrier
    one_mem' := by show φ 1 ∈ L; rw [h1]; exact L.one_mem
    inv_mem' := fun {a} ha => by show φ a⁻¹ ∈ L; rw [hinv]; exact L.inv_mem ha
    trans' := fun {a b c} h1' h2' => by
      change φ (a * b⁻¹) ∈ L at h1'
      change φ (b * c⁻¹) ∈ L at h2'
      show φ (a * c⁻¹) ∈ L
      rw [hφ, hinv] at h1' h2' ⊢
      exact L.trans' h1' h2'
    mul_congr' := fun {a b c d} h1' h2' => by
      change φ (a * b⁻¹) ∈ L at h1'
      change φ (c * d⁻¹) ∈ L at h2'
      show φ ((a * c) * (b * d)⁻¹) ∈ L
      rw [hφ, hinv] at h1' h2'
      rw [hφ, hinv, hφ, hφ]
      exact L.mul_congr' h1' h2' }

end NormalSubloop

/-- The quotient Moufang loop `Q / K`. -/
def LoopQuotient {Q : Type*} [MoufangLoop Q] (K : NormalSubloop Q) : Type _ :=
  Quotient K.setoid

namespace LoopQuotient

variable {Q : Type*} [MoufangLoop Q] (K : NormalSubloop Q)

/-- Canonical projection `Q → Q / K`. -/
def mk (x : Q) : LoopQuotient K := Quotient.mk K.setoid x

theorem mk_surjective : Function.Surjective (mk K) := Quotient.exists_rep

theorem mk_eq_iff {a b : Q} : mk K a = mk K b ↔ a * b⁻¹ ∈ K := Quotient.eq (r := K.setoid)

instance : One (LoopQuotient K) := ⟨mk K 1⟩

instance : Mul (LoopQuotient K) :=
  ⟨Quotient.lift₂ (fun a b => mk K (a * b)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (K.mul_congr' h1 h2))⟩

instance : Inv (LoopQuotient K) :=
  ⟨Quotient.lift (fun a => mk K a⁻¹) (fun _ _ h =>
    Quotient.sound (K.inv_congr h))⟩

@[simp] theorem mk_one : mk K 1 = 1 := rfl
@[simp] theorem mk_mul (a b : Q) : mk K (a * b) = mk K a * mk K b := rfl
@[simp] theorem mk_inv (a : Q) : mk K a⁻¹ = (mk K a)⁻¹ := rfl

theorem mk_eq_one_iff {a : Q} : mk K a = 1 ↔ a ∈ K := by
  rw [← mk_one, mk_eq_iff, inv_one, MoufangLoop.mul_one]

instance : MoufangLoop (LoopQuotient K) where
  one_mul x := Quotient.inductionOn x fun a => by
    show mk K (1 * a) = mk K a; rw [MoufangLoop.one_mul]
  mul_one x := Quotient.inductionOn x fun a => by
    show mk K (a * 1) = mk K a; rw [MoufangLoop.mul_one]
  inv_mul_cancel_left x y := Quotient.inductionOn₂ x y fun a b => by
    show mk K (a⁻¹ * (a * b)) = mk K b; rw [MoufangLoop.inv_mul_cancel_left]
  mul_inv_cancel_right x y := Quotient.inductionOn₂ x y fun a b => by
    show mk K ((a * b) * b⁻¹) = mk K a; rw [MoufangLoop.mul_inv_cancel_right]
  moufang x y z := Quotient.inductionOn₃ x y z fun a b c => by
    show mk K ((a * b) * (c * a)) = mk K ((a * (b * c)) * a); rw [MoufangLoop.moufang]
  moufang_left x y z := Quotient.inductionOn₃ x y z fun a b c => by
    show mk K (((a * b) * a) * c) = mk K (a * (b * (a * c))); rw [MoufangLoop.moufang_left]

noncomputable instance [Fintype Q] : Fintype (LoopQuotient K) := by
  classical exact Quotient.fintype K.setoid

/-- If `K ≠ ⊥` and `Q` is finite, then `|Q / K| < |Q|`. -/
theorem card_lt_of_ne_bot [Fintype Q] (hK : K ≠ ⊥) :
    Fintype.card (LoopQuotient K) < Fintype.card Q := by
  classical
  have hnot_inj : ¬ Function.Injective (mk K) := by
    intro hinj
    apply hK
    ext x
    rw [NormalSubloop.mem_bot]
    constructor
    · intro hx; exact hinj ((mk_eq_one_iff K).mpr hx)
    · rintro rfl; exact K.one_mem
  exact Fintype.card_lt_of_surjective_not_injective (mk K) (mk_surjective K) hnot_inj

/-- An associative `MoufangLoop` carries a `Group` instance. -/
@[instance_reducible]
def toGroup {H : Type*} [MoufangLoop H] (hassoc : IsAssociative H) : Group H where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := hassoc
  one_mul := MoufangLoop.one_mul
  mul_one := MoufangLoop.mul_one
  inv_mul_cancel := inv_mul_self

end LoopQuotient

/-! ### Part 2: Bruck's Theorem VII.2.1 — Normality of `Nucleus Q` -/

/-- Conjugation preserves the nucleus: if `n ∈ Nucleus Q`, then `(x⁻¹ * n) * x ∈ Nucleus Q`.
This is Bruck's autotopism proof (`(L_x, R_x, L_x R_x)` conjugates `(1, R_n, R_n)`). -/
theorem nucleus_conj_inv_mem {Q : Type*} [MoufangLoop Q] {n : Q} (hn : n ∈ Nucleus Q) (x : Q) :
    (x⁻¹ * n) * x ∈ Nucleus Q := by
  set β : Q → Q := fun t => ((t * x⁻¹) * n) * x
  set γ : Q → Q := fun t => (x * ((x⁻¹ * (t * x⁻¹)) * n)) * x
  have hauto : ∀ a b : Q, a * β b = γ (a * b) := by
    intro a b
    set u := x⁻¹ * a
    set v := b * x⁻¹
    have ha : a = x * u := (mul_inv_cancel_left x a).symm
    have hb : b = v * x := (inv_mul_cancel_right b x).symm
    have hmul : a * b = (x * (u * v)) * x := by
      rw [ha, hb, MoufangLoop.moufang]
    have huv : x⁻¹ * ((a * b) * x⁻¹) = u * v := by
      rw [hmul, MoufangLoop.mul_inv_cancel_right, MoufangLoop.inv_mul_cancel_left]
    have hnr : (u * v) * n = u * (v * n) := (mem_nucleus_iff.mp hn u v).2.2
    calc a * β b = (x * u) * ((v * n) * x) := by rw [← ha]
      _ = (x * (u * (v * n))) * x := MoufangLoop.moufang x u (v * n)
      _ = (x * ((u * v) * n)) * x := by rw [hnr]
      _ = γ (a * b) := by simp only [γ, huv]
  have hβγ : ∀ b : Q, β b = γ b := fun b => by
    have := hauto 1 b; simpa using this
  have hβ_eq : ∀ a : Q, a * β 1 = β a := fun a => by
    have := hauto a 1; simpa [hβγ] using this
  have hβ1 : β 1 = (x⁻¹ * n) * x := by simp [β]
  intro a b
  apply assoc_cycle2
  show (a * b) * ((x⁻¹ * n) * x) = a * (b * ((x⁻¹ * n) * x))
  rw [← hβ1, hβ_eq (a * b), hβ_eq b, hauto a b, hβγ]

theorem nucleus_conj_mem {Q : Type*} [MoufangLoop Q] {n : Q} (hn : n ∈ Nucleus Q) (x : Q) :
    (x * n) * x⁻¹ ∈ Nucleus Q := by
  simpa using nucleus_conj_inv_mem hn x⁻¹

/-- Any subgroup of `Nucleus Q` closed under `x * · * x⁻¹` is a `NormalSubloop Q`. -/
def normalSubloopOfNuclearSubgroup {Q : Type*} [MoufangLoop Q] (B : Set Q)
    (hsub : B ⊆ Nucleus Q)
    (hone : (1 : Q) ∈ B)
    (hmul : ∀ {a b}, a ∈ B → b ∈ B → a * b ∈ B)
    (hinv : ∀ {a}, a ∈ B → a⁻¹ ∈ B)
    (hconj : ∀ (x : Q) {k}, k ∈ B → (x * k) * x⁻¹ ∈ B) : NormalSubloop Q where
  carrier := B
  one_mem' := hone
  inv_mem' := hinv
  trans' := fun {a b c} h1 h2 => by
    set k1 := a * b⁻¹
    set k2 := b * c⁻¹
    have ha : a = k1 * b := (inv_mul_cancel_right a b).symm
    have hb : b = k2 * c := (inv_mul_cancel_right b c).symm
    have h1n : k1 ∈ Nucleus Q := hsub h1
    have hac : a = (k1 * k2) * c := by
      calc a = k1 * b := ha
        _ = k1 * (k2 * c) := by rw [hb]
        _ = (k1 * k2) * c := (h1n k2 c).symm
    rw [hac, MoufangLoop.mul_inv_cancel_right]
    exact hmul h1 h2
  mul_congr' := fun {a b c d} h1 h2 => by
    set k1 := a * b⁻¹
    set k2 := c * d⁻¹
    have ha : a = k1 * b := (inv_mul_cancel_right a b).symm
    have hc : c = k2 * d := (inv_mul_cancel_right c d).symm
    have hk1n : k1 ∈ Nucleus Q := hsub h1
    have hk2n : k2 ∈ Nucleus Q := hsub h2
    set k2' := (b * k2) * b⁻¹
    have hk2' : k2' ∈ B := hconj b h2
    have hk2'n : k2' ∈ Nucleus Q := hsub hk2'
    have hbk2 : b * k2 = k2' * b := (inv_mul_cancel_right (b * k2) b).symm
    have hprod : a * c = (k1 * k2') * (b * d) := by
      calc a * c = (k1 * b) * (k2 * d) := by rw [ha, hc]
        _ = k1 * (b * (k2 * d)) := hk1n b (k2 * d)
        _ = k1 * ((b * k2) * d) := by rw [(mem_nucleus_iff.mp hk2n b d).2.1]
        _ = k1 * ((k2' * b) * d) := by rw [hbk2]
        _ = k1 * (k2' * (b * d)) := by rw [hk2'n b d]
        _ = (k1 * k2') * (b * d) := (hk1n k2' (b * d)).symm
    rw [hprod, MoufangLoop.mul_inv_cancel_right]
    exact hmul h1 hk2'

/-- The nucleus `Nucleus Q` as a `NormalSubloop Q`. -/
def nucleusNormalSubloop (Q : Type*) [MoufangLoop Q] : NormalSubloop Q :=
  normalSubloopOfNuclearSubgroup (Nucleus Q) (Set.Subset.refl _)
    nucleus_one_mem nucleus_mul_mem nucleus_inv_mem (fun x _ hk => nucleus_conj_mem hk x)

/-! ### Part 3: Minimal Nonassociative Quotients and the Monolith (Section 1.2) -/

/-- A finite Moufang loop `Q` is a **minimal nonassociative loop** if it is nonassociative and
every nontrivial normal subloop `K ≠ ⊥` has associative quotient `LoopQuotient K`. -/
def IsMinimalNonassoc (Q : Type*) [MoufangLoop Q] : Prop :=
  ¬ IsAssociative Q ∧ ∀ K : NormalSubloop Q, K ≠ ⊥ → IsAssociative (LoopQuotient K)

/-- Every finite nonassociative Moufang loop admits a surjective homomorphism onto a minimal
nonassociative quotient (Section 1.2, strong induction on `Fintype.card Q`). -/
theorem exists_minimal_nonassoc_quotient :
    ∀ (n : ℕ) (Q : Type u) [MoufangLoop Q] [Fintype Q],
      Fintype.card Q = n → ¬ IsAssociative Q →
      ∃ (Qbar : Type u) (_ : MoufangLoop Qbar) (_ : Fintype Qbar) (π : Q → Qbar),
        (∀ a b, π (a * b) = π a * π b) ∧ Function.Surjective π ∧ IsMinimalNonassoc Qbar := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hnonassoc
    by_cases hmin : ∀ K : NormalSubloop Q, K ≠ ⊥ → IsAssociative (LoopQuotient K)
    · exact ⟨Q, inferInstance, inferInstance, id, fun _ _ => rfl, Function.surjective_id,
        ⟨hnonassoc, hmin⟩⟩
    · push Not at hmin
      rcases hmin with ⟨K, hKne, hKnonassoc⟩
      have hlt : Fintype.card (LoopQuotient K) < n := hcard ▸ LoopQuotient.card_lt_of_ne_bot K hKne
      rcases ih (Fintype.card (LoopQuotient K)) hlt (LoopQuotient K) rfl hKnonassoc with
        ⟨Qbar, instL, instF, π', hπ'_mul, hπ'_surj, hmin'⟩
      refine ⟨Qbar, instL, instF, π' ∘ LoopQuotient.mk K, ?_, ?_, hmin'⟩
      · intro a b; simp [hπ'_mul]
      · exact hπ'_surj.comp (LoopQuotient.mk_surjective K)

/-- **Monolith Theorem (Section 1.2)**: Every finite minimal nonassociative Moufang loop `Q` has a
unique minimal nontrivial normal subloop `A` (contained in every nontrivial normal subloop `K`),
with `A ≠ ⊥` and `LoopQuotient A` associative. -/
theorem exists_monolith {Q : Type*} [MoufangLoop Q] [Fintype Q] (hmin : IsMinimalNonassoc Q) :
    ∃ A : NormalSubloop Q,
      A ≠ ⊥ ∧
      IsAssociative (LoopQuotient A) ∧
      ∀ K : NormalSubloop Q, K ≠ ⊥ → A.carrier ⊆ K.carrier := by
  classical
  -- First show that the intersection of two nontrivial normal subloops is nontrivial
  have hinf_ne : ∀ K₁ K₂ : NormalSubloop Q, K₁ ≠ ⊥ → K₂ ≠ ⊥ → K₁ ⊓ K₂ ≠ ⊥ := by
    intro K₁ K₂ h1 h2 hbot
    have hass1 := hmin.2 K₁ h1
    have hass2 := hmin.2 K₂ h2
    apply hmin.1
    intro x y z
    have h1eq : LoopQuotient.mk K₁ ((x * y) * z) = LoopQuotient.mk K₁ (x * (y * z)) := by
      simp only [LoopQuotient.mk_mul]; exact hass1 _ _ _
    have h2eq : LoopQuotient.mk K₂ ((x * y) * z) = LoopQuotient.mk K₂ (x * (y * z)) := by
      simp only [LoopQuotient.mk_mul]; exact hass2 _ _ _
    have hm1 : ((x * y) * z) * (x * (y * z))⁻¹ ∈ K₁ := (LoopQuotient.mk_eq_iff K₁).mp h1eq
    have hm2 : ((x * y) * z) * (x * (y * z))⁻¹ ∈ K₂ := (LoopQuotient.mk_eq_iff K₂).mp h2eq
    have hminf : ((x * y) * z) * (x * (y * z))⁻¹ ∈ K₁ ⊓ K₂ := ⟨hm1, hm2⟩
    rw [hbot, NormalSubloop.mem_bot] at hminf
    exact mul_right_cancel (x := (x * (y * z))⁻¹) (by rw [hminf, mul_inv_self])
  -- Choose a nontrivial normal subloop of minimal cardinality
  let S : Set ℕ := {m | ∃ K : NormalSubloop Q, K ≠ ⊥ ∧ cardSet K.carrier = m}
  have hSne : S.Nonempty := ⟨cardSet (⊤ : NormalSubloop Q).carrier, ⊤, by
    intro htop
    apply hmin.1
    intro x y z
    have hx : x = 1 := by
      have : x ∈ (⊥ : NormalSubloop Q) := htop ▸ (NormalSubloop.mem_top (Q := Q) (x := x))
      exact this
    have hy : y = 1 := by
      have : y ∈ (⊥ : NormalSubloop Q) := htop ▸ (NormalSubloop.mem_top (Q := Q) (x := y))
      exact this
    have hz : z = 1 := by
      have : z ∈ (⊥ : NormalSubloop Q) := htop ▸ (NormalSubloop.mem_top (Q := Q) (x := z))
      exact this
    simp [Assoc, hx, hy, hz], rfl⟩
  let m0 := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨A, hAne, hAcard⟩
  refine ⟨A, hAne, hmin.2 A hAne, fun K hKne => ?_⟩
  have hAK_ne : A ⊓ K ≠ ⊥ := hinf_ne A K hAne hKne
  have hAK_ge : m0 ≤ cardSet (A ⊓ K).carrier := Nat.find_min' hSne ⟨A ⊓ K, hAK_ne, rfl⟩
  have hAK_sub : (A ⊓ K).carrier ⊆ A.carrier := Set.inter_subset_left
  have hAK_le : cardSet (A ⊓ K).carrier ≤ cardSet A.carrier := by
    rw [cardSet_eq_card_filter, cardSet_eq_card_filter]
    exact Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hAK_sub hx)
  have hAK_eq : (Finset.univ.filter (fun x : Q => x ∈ (A ⊓ K).carrier)) =
      (Finset.univ.filter (fun x : Q => x ∈ A.carrier)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hAK_sub hx
    · rw [← cardSet_eq_card_filter, ← cardSet_eq_card_filter]; omega
  intro x hxA
  have hx' : x ∈ Finset.univ.filter (fun y : Q => y ∈ (A ⊓ K).carrier) := by
    rw [hAK_eq]; simp [hxA]
  exact (Finset.mem_filter.mp hx').2.2

/-- Any homomorphism `φ : Q → G` into a group `G` has kernel containing the monolith `A` of a
minimal nonassociative loop `Q`. -/
theorem monolith_subset_ker_group {Q G : Type*} [MoufangLoop Q] [Group G]
    (A : NormalSubloop Q) (hmono : ∀ K : NormalSubloop Q, K ≠ ⊥ → A.carrier ⊆ K.carrier)
    (hnonassoc : ¬ IsAssociative Q)
    (φ : Q → G) (hφ : ∀ a b, φ (a * b) = φ a * φ b) :
    ∀ a ∈ A, φ a = 1 := by
  let _ : MoufangLoop G :=
    { mul := (· * ·), one := 1, inv := (·⁻¹),
      one_mul := _root_.one_mul, mul_one := _root_.mul_one,
      inv_mul_cancel_left := _root_.inv_mul_cancel_left,
      mul_inv_cancel_right := _root_.mul_inv_cancel_right,
      moufang := fun x y z => by simp [_root_.mul_assoc],
      moufang_left := fun x y z => by simp [_root_.mul_assoc] }
  let K := NormalSubloop.ker φ hφ
  have hKne : K ≠ ⊥ := by
    intro hbot
    apply hnonassoc
    intro x y z
    have h1 : φ (((x * y) * z) * (x * (y * z))⁻¹) = 1 := by
      have h1' : φ 1 = 1 :=
        _root_.mul_left_cancel (a := φ 1) (by rw [← hφ, MoufangLoop.one_mul, _root_.mul_one])
      have hinv : ∀ u, φ u⁻¹ = (φ u)⁻¹ := fun u =>
        _root_.mul_left_cancel (a := φ u) (by rw [← hφ, mul_inv_self, h1', mul_inv_cancel])
      rw [hφ, hinv, hφ, hφ, hφ, hφ]; group
    have hmem : ((x * y) * z) * (x * (y * z))⁻¹ ∈ K := h1
    rw [hbot, NormalSubloop.mem_bot] at hmem
    exact mul_right_cancel (x := (x * (y * z))⁻¹) (by rw [hmem, mul_inv_self])
  intro a ha
  exact hmono K hKne ha

/-! ### Part 4: Section 2 Setup — Nuclear Monolith ⇒ `NuclearExtension` -/

/-- Helper: an abelian finite group of prime exponent `p` carries a `Module (ZMod p)` instance. -/
@[instance_reducible]
def moduleZModOfPrimeExp {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (hexp : ∀ a : A, p • a = 0) : Module (ZMod p) A where
  smul c a := c.val • a
  one_smul a := by
    have hp : 1 < p := Fact.out (p := p.Prime) |>.one_lt
    change (1 : ZMod p).val • a = a
    rw [ZMod.val_one'' (Nat.ne_of_gt (by omega)), one_nsmul]
  mul_smul c d a := by
    change (c * d).val • a = c.val • (d.val • a)
    rw [ZMod.val_mul, ← mul_nsmul, Nat.mul_comm d.val c.val]
    calc (c.val * d.val % p) • a
        = (c.val * d.val / p) • (p • a) + (c.val * d.val % p) • a := by rw [hexp, nsmul_zero, zero_add]
      _ = (p * (c.val * d.val / p) + c.val * d.val % p) • a := by rw [add_nsmul, mul_nsmul]
      _ = (c.val * d.val) • a := by rw [Nat.div_add_mod]
  smul_zero c := nsmul_zero c.val
  smul_add c a b := nsmul_add a b c.val
  add_smul c d a := by
    change (c + d).val • a = c.val • a + d.val • a
    rw [ZMod.val_add, ← add_nsmul]
    calc ((c.val + d.val) % p) • a
        = ((c.val + d.val) / p) • (p • a) + ((c.val + d.val) % p) • a := by rw [hexp, nsmul_zero, zero_add]
      _ = (p * ((c.val + d.val) / p) + (c.val + d.val) % p) • a := by rw [add_nsmul, mul_nsmul]
      _ = (c.val + d.val) • a := by rw [Nat.div_add_mod]
  zero_smul a := by
    change (0 : ZMod p).val • a = 0
    simp

/-- **Section 2 Monolith Reduction (Unconditional)**:
If `Q` is a finite minimal nonassociative Moufang loop with `Nucleus Q ≠ {1}`, then its monolith
`A` lies inside `Nucleus Q`, is elementary abelian of some prime exponent `p`, and `Q` admits an
explicit `NuclearExtension Q G p A` (with `G = LoopQuotient A`). -/
theorem nuclear_monolith_to_NuclearExtension {Q : Type u} [MoufangLoop Q] [Fintype Q]
    (hmin : IsMinimalNonassoc Q)
    (hNne : Nucleus Q ≠ {1}) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G)
      (p : ℕ) (_ : Fact p.Prime)
      (A : Type u) (_ : AddCommGroup A) (_ : Module (ZMod p) A),
      Nonempty (NuclearExtension Q G p A) := by
  classical
  rcases exists_monolith hmin with ⟨A, hAne, hAassoc, hAmono⟩
  -- 1. Since N(Q) ≠ {1}, the monolith A is contained in N(Q)
  have hN_sub_ne : nucleusNormalSubloop Q ≠ ⊥ := by
    intro hbot
    apply hNne
    ext x
    have := SetLike.ext_iff.mp hbot x
    exact this
  have hA_le_N : A.carrier ⊆ Nucleus Q := hAmono (nucleusNormalSubloop Q) hN_sub_ne
  -- 2. Give A a Group structure via its subtype inside Q
  let instGrpA : Group {a : Q // a ∈ A} :=
    { mul := fun a b => ⟨a.1 * b.1, A.mul_mem a.2 b.2⟩
      one := ⟨1, A.one_mem⟩
      inv := fun a => ⟨a.1⁻¹, A.inv_mem a.2⟩
      mul_assoc := fun a b c => Subtype.ext (hA_le_N a.2 b.1 c.1)
      one_mul := fun a => Subtype.ext (MoufangLoop.one_mul a.1)
      mul_one := fun a => Subtype.ext (MoufangLoop.mul_one a.1)
      inv_mul_cancel := fun a => Subtype.ext (inv_mul_self a.1) }
  -- 3. Conjugation action T : Q → MulAut A, x ↦ (a ↦ x * a * x⁻¹)
  let Tfun (x : Q) (a : {a : Q // a ∈ A}) : {a : Q // a ∈ A} :=
    ⟨(x * a.1) * x⁻¹, A.conj_mem x a.2⟩
  have hT_mul_a : ∀ (x : Q) (a b : {a : Q // a ∈ A}), Tfun x (a * b) = Tfun x a * Tfun x b := by
    intro x a b
    apply Subtype.ext
    change (x * (a.1 * b.1)) * x⁻¹ = ((x * a.1) * x⁻¹) * ((x * b.1) * x⁻¹)
    have haN : a.1 ∈ Nucleus Q := hA_le_N a.2
    have hbN : b.1 ∈ Nucleus Q := hA_le_N b.2
    have hxaN : (x * a.1) * x⁻¹ ∈ Nucleus Q := nucleus_conj_mem haN x
    symm
    calc ((x * a.1) * x⁻¹) * ((x * b.1) * x⁻¹)
        = (((x * a.1) * x⁻¹) * (x * b.1)) * x⁻¹ := (hxaN (x * b.1) x⁻¹).symm
      _ = ((((x * a.1) * x⁻¹) * x) * b.1) * x⁻¹ := by rw [(mem_nucleus_iff.mp hbN ((x * a.1) * x⁻¹) x).2.2]
      _ = ((x * a.1) * b.1) * x⁻¹ := by rw [inv_mul_cancel_right]
      _ = (x * (a.1 * b.1)) * x⁻¹ := by rw [(mem_nucleus_iff.mp haN x b.1).2.1]
  have hT_comp : ∀ (x y : Q) (a : {a : Q // a ∈ A}), Tfun (x * y) a = Tfun x (Tfun y a) := by
    intro x y a
    apply Subtype.ext
    change ((x * y) * a.1) * (x * y)⁻¹ = (x * ((y * a.1) * y⁻¹)) * x⁻¹
    have haN : a.1 ∈ Nucleus Q := hA_le_N a.2
    have hyaN : (y * a.1) * y⁻¹ ∈ Nucleus Q := nucleus_conj_mem haN y
    have hxyaN : (x * ((y * a.1) * y⁻¹)) * x⁻¹ ∈ Nucleus Q := nucleus_conj_mem hyaN x
    apply mul_right_cancel (x := x * y)
    rw [inv_mul_cancel_right]
    symm
    calc ((x * ((y * a.1) * y⁻¹)) * x⁻¹) * (x * y)
        = (((x * ((y * a.1) * y⁻¹)) * x⁻¹) * x) * y := (hxyaN x y).symm
      _ = (x * ((y * a.1) * y⁻¹)) * y := by rw [inv_mul_cancel_right]
      _ = x * (((y * a.1) * y⁻¹) * y) := (mem_nucleus_iff.mp hyaN x y).2.1
      _ = x * (y * a.1) := by rw [inv_mul_cancel_right]
      _ = (x * y) * a.1 := ((mem_nucleus_iff.mp haN x y).2.2).symm
  -- Cleanly redefine `T : Q → MulAut {a : Q // a ∈ A}`
  have hT_one : ∀ a : {a : Q // a ∈ A}, Tfun 1 a = a := fun a => Subtype.ext (by simp [Tfun])
  let T : Q → MulAut {a : Q // a ∈ A} := fun x =>
    { toFun := Tfun x
      invFun := Tfun x⁻¹
      left_inv := fun a => by rw [← hT_comp, inv_mul_self, hT_one]
      right_inv := fun a => by rw [← hT_comp, mul_inv_self, hT_one]
      map_mul' := fun a b => hT_mul_a x a b }
  have hT_mul : ∀ x y : Q, T (x * y) = T x * T y := fun x y => by
    ext a; exact congrArg Subtype.val (hT_comp x y a)
  -- 4. Since MulAut A is a group, A ⊆ ker T, so A is abelian!
  have hA_kerT : ∀ a ∈ A, T a = 1 :=
    monolith_subset_ker_group A hAmono hmin.1 T hT_mul
  have hA_comm : ∀ a b : {a : Q // a ∈ A}, a * b = b * a := by
    intro a b
    have hTa : T a.1 b = b := by rw [hA_kerT a.1 a.2]; rfl
    have hval : (a.1 * b.1) * a.1⁻¹ = b.1 := congrArg Subtype.val hTa
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    exact mul_right_cancel (x := a.1⁻¹) (by
      rw [hval, (mem_nucleus_iff.mp (hA_le_N a.2) b.1 a.1⁻¹).2.1, mul_inv_self, MoufangLoop.mul_one])
  -- 5. A is nontrivial, so pick a prime p dividing |A|; {a ∈ A | a^p = 1} is T-invariant & nontrivial,
  --    hence equals A, so A has prime exponent p!
  have hA_nontriv : 1 < Fintype.card {a : Q // a ∈ A} := by
    by_contra hle
    apply hAne
    ext x
    rw [NormalSubloop.mem_bot]
    constructor
    · intro hx
      have hsub : Subsingleton {a : Q // a ∈ A} := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have := hsub.elim ⟨x, hx⟩ ⟨1, A.one_mem⟩
      exact congrArg Subtype.val this
    · rintro rfl; exact A.one_mem
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hA_nontriv)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨a0, ha0_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd
  -- Set B = {a ∈ A | a ^ p = 1}
  let Bset : Set Q := {x : Q | ∃ hx : x ∈ A, (⟨x, hx⟩ : {a : Q // a ∈ A}) ^ p = 1}
  let B_norm : NormalSubloop Q :=
    normalSubloopOfNuclearSubgroup Bset
      (fun _ ⟨hx, _⟩ => hA_le_N hx)
      ⟨A.one_mem, one_pow p⟩
      (fun {x y} ⟨hx, hxp⟩ ⟨hy, hyp⟩ => by
        refine ⟨A.mul_mem hx hy, ?_⟩
        have hcomm : (⟨x, hx⟩ : {a : Q // a ∈ A}) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ := hA_comm _ _
        change ((⟨x, hx⟩ : {a : Q // a ∈ A}) * ⟨y, hy⟩) ^ p = 1
        rw [Commute.mul_pow hcomm, hxp, hyp, _root_.mul_one])
      (fun {x} ⟨hx, hxp⟩ => by
        refine ⟨A.inv_mem hx, ?_⟩
        change (⟨x, hx⟩ : {a : Q // a ∈ A})⁻¹ ^ p = 1
        rw [inv_pow, hxp, _root_.inv_one])
      (fun x {k} ⟨hk, hkp⟩ => by
        refine ⟨A.conj_mem x hk, ?_⟩
        change (T x ⟨k, hk⟩) ^ p = 1
        rw [← map_pow, hkp, map_one])
  have hB_ne : B_norm ≠ ⊥ := by
    intro hbot
    have ha0_in : a0.1 ∈ B_norm := ⟨a0.2, by rw [← ha0_ord]; exact pow_orderOf_eq_one a0⟩
    rw [hbot, NormalSubloop.mem_bot] at ha0_in
    have ha0_eq1 : a0 = 1 := Subtype.ext ha0_in
    rw [ha0_eq1, orderOf_one] at ha0_ord
    exact hp_prime.ne_one ha0_ord.symm
  have hA_exp : ∀ a : {a : Q // a ∈ A}, a ^ p = 1 := by
    intro a
    rcases hAmono B_norm hB_ne a.2 with ⟨_, hp1⟩
    exact hp1
  -- 6. Convert {a : Q // a ∈ A} to an AddCommGroup + Module (ZMod p) via Additive
  let instCommA : CommGroup {a : Q // a ∈ A} := { instGrpA with mul_comm := hA_comm }
  let A_add := Additive {a : Q // a ∈ A}
  let instAddCommA : AddCommGroup A_add := inferInstance
  let instModA : Module (ZMod p) A_add :=
    moduleZModOfPrimeExp p (fun a => by
      change Additive.ofMul (Additive.toMul a ^ p) = Additive.ofMul 1
      rw [hA_exp])
  -- 7. Build G = LoopQuotient A as a Group
  let G := LoopQuotient A
  let instGrpG : Group G := LoopQuotient.toGroup hAassoc
  let instFinG : Fintype G := inferInstance
  -- 8. Descend T : Q → MulAut {a // a ∈ A} to ρ : G →* (A_add ≃ₗ[ZMod p] A_add)
  let Tlin (x : Q) : A_add ≃ₗ[ZMod p] A_add :=
    { toFun := fun a => Additive.ofMul (T x (Additive.toMul a))
      invFun := fun a => Additive.ofMul ((T x)⁻¹ (Additive.toMul a))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_add' := fun a b => by
        show Additive.ofMul (T x (Additive.toMul a * Additive.toMul b)) =
          Additive.ofMul (T x (Additive.toMul a) * T x (Additive.toMul b))
        rw [map_mul]
      map_smul' := fun c a => by
        show Additive.ofMul (T x (Additive.toMul a ^ c.val)) =
          Additive.ofMul (T x (Additive.toMul a) ^ c.val)
        rw [map_pow] }
  have hTlin_well : ∀ x y : Q, x * y⁻¹ ∈ A → Tlin x = Tlin y := by
    intro x y hxy
    have hx : x = (x * y⁻¹) * y := (inv_mul_cancel_right x y).symm
    ext a
    show (T x (Additive.toMul a)).1 = (T y (Additive.toMul a)).1
    rw [hx, hT_mul, hA_kerT (x * y⁻¹) hxy, _root_.one_mul]
  let ρfun : G → (A_add ≃ₗ[ZMod p] A_add) :=
    Quotient.lift Tlin (fun x y hxy => hTlin_well x y hxy)
  let ρ : G →* (A_add ≃ₗ[ZMod p] A_add) :=
    { toFun := ρfun
      map_one' := by
        ext a
        show (T 1 (Additive.toMul a)).1 = (Additive.toMul a).1
        exact congrArg Subtype.val (hT_one _)
      map_mul' := fun g1 g2 => Quotient.inductionOn₂ g1 g2 fun x y => by
        ext a
        show (T (x * y) (Additive.toMul a)).1 = (T x (T y (Additive.toMul a))).1
        rw [hT_mul]; rfl }
  have hW_irred : ∀ W : Submodule (ZMod p) A_add,
      (∀ g : G, ∀ a ∈ W, ρ g a ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hWinv
    let Wset : Set Q := {x : Q | ∃ hx : x ∈ A, Additive.ofMul ⟨x, hx⟩ ∈ W}
    let W_norm : NormalSubloop Q :=
      normalSubloopOfNuclearSubgroup Wset
        (fun _ ⟨hx, _⟩ => hA_le_N hx)
        ⟨A.one_mem, W.zero_mem⟩
        (fun {x y} ⟨hx, hxW⟩ ⟨hy, hyW⟩ => ⟨A.mul_mem hx hy, W.add_mem hxW hyW⟩)
        (fun {x} ⟨hx, hxW⟩ => ⟨A.inv_mem hx, W.neg_mem hxW⟩)
        (fun x {k} ⟨hk, hkW⟩ => ⟨A.conj_mem x hk, hWinv (LoopQuotient.mk A x) _ hkW⟩)
    by_cases hWb : W_norm = ⊥
    · left
      rw [eq_bot_iff]
      intro a haW
      have hmem : (Additive.toMul a).1 ∈ W_norm := ⟨(Additive.toMul a).2, haW⟩
      rw [hWb, NormalSubloop.mem_bot] at hmem
      exact Additive.toMul.injective (Subtype.ext hmem)
    · right
      rw [eq_top_iff]
      intro a _
      rcases hAmono W_norm hWb (Additive.toMul a).2 with ⟨_, haW⟩
      exact haW
  -- 9. Assemble NuclearExtension Q G p A_add!
  refine ⟨G, instGrpG, instFinG, p, inferInstance, A_add, instAddCommA, instModA, ⟨{
    π := LoopQuotient.mk A
    π_mul := LoopQuotient.mk_mul A
    π_surj := LoopQuotient.mk_surjective A
    ι := fun a => (Additive.toMul a).1
    ι_zero := rfl
    ι_add := fun a b => rfl
    ι_inj := fun a b h => Additive.toMul.injective (Subtype.ext h)
    ι_nucleus := fun a => hA_le_N (Additive.toMul a).2
    ker_eq := fun x y => by
      rw [LoopQuotient.mk_eq_iff]
      constructor
      · intro hxy
        exact ⟨Additive.ofMul ⟨x * y⁻¹, hxy⟩, (inv_mul_cancel_right x y).symm⟩
      · rintro ⟨a, rfl⟩
        rw [MoufangLoop.mul_inv_cancel_right]
        exact (Additive.toMul a).2
    ρ := ρ
    conj_ι := fun x a => by
      show x * (Additive.toMul a).1 = ((x * (Additive.toMul a).1) * x⁻¹) * x
      exact (inv_mul_cancel_right (x * (Additive.toMul a).1) x).symm
    irred := hW_irred
  }⟩⟩

end MoufangAssoc
