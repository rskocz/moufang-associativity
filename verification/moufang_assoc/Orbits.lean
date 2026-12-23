import MoufangAssoc.TrialityChein
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Orbits of nonabelian simple factors in a group with triality

The singleton conclusion in `GZLemma4Orbit` asks only for simplicity and
nonassociativity of the loop. Both follow from simplicity of the group
by studying its twisted conjugation action. No identification of the
simple group or the resulting loop is used.
-/

namespace MoufangAssoc
namespace FactorOrbits

universe u

section Simple

variable {F : Type u} [Group F] (s r : MulAut F)

def imageSet : Set F := {x | ∃ g : F, x = g⁻¹ * s g}

abbrev Points := {x // x ∈ imageSet s}

/-- The action on the image of the commutator map for s. -/
def action : F →* Equiv.Perm (Points s) where
  toFun g :=
    { toFun := fun x => ⟨g * x.1 * (s g)⁻¹, by
        rcases x.2 with ⟨a, ha⟩
        refine ⟨a * g⁻¹, ?_⟩
        rw [ha, _root_.mul_inv_rev, _root_.inv_inv, map_mul, map_inv]
        group⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * s g, by
        rcases x.2 with ⟨a, ha⟩
        refine ⟨a * g, ?_⟩
        rw [ha, _root_.mul_inv_rev, map_mul]
        group⟩
      left_inv := by intro x; apply Subtype.ext; group
      right_inv := by intro x; apply Subtype.ext; group }
  map_one' := by
    ext x
    change 1 * x.1 * (s 1)⁻¹ = x.1
    simp
  map_mul' := by
    intro g h
    ext x
    change g * h * x.1 * (s (g * h))⁻¹ =
      g * (h * x.1 * (s h)⁻¹) * (s g)⁻¹
    rw [map_mul, _root_.mul_inv_rev]
    group

def op (x y : Points s) : Points s := action s (r x.1)⁻¹ y

variable [IsSimpleGroup F]

/-- The commutators for any nonidentity automorphism generate a simple group. -/
theorem generate (hs : s ≠ 1) : Subgroup.closure (imageSet s) = ⊤ := by
  let H := Subgroup.closure (imageSet s)
  have hnorm : H.Normal := by
    constructor
    intro x hx g
    refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ H) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨d, rfl⟩
      have h : ∀ u : F, u⁻¹ * s u ∈ H := fun u => Subgroup.subset_closure ⟨u, rfl⟩
      have he : g * (d⁻¹ * s d) * g⁻¹ =
          ((d * g⁻¹)⁻¹ * s (d * g⁻¹)) * ((g⁻¹)⁻¹ * s g⁻¹)⁻¹ := by
        rw [map_mul, map_inv]
        group
      rw [he]
      exact H.mul_mem (h _) (H.inv_mem (h _))
    · simp
    · intro a b _ _ ha hb
      convert H.mul_mem ha hb using 1
      group
    · intro a _ ha
      convert H.inv_mem ha using 1
      group
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hb | ht
  · exfalso
    apply hs
    ext g
    have h : g⁻¹ * s g ∈ H := Subgroup.subset_closure ⟨g, rfl⟩
    rw [hb, Subgroup.mem_bot] at h
    exact (inv_mul_eq_one.mp h).symm
  · exact ht

theorem action_injective (hs : s ≠ 1) : Function.Injective (action s) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (action s).ker with h | h
  · exact h
  · exfalso
    apply hs
    ext g
    have hg : action s g = 1 := MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top g)
    let x : Points s := ⟨1, 1, by simp⟩
    have h1 : g * 1 * (s g)⁻¹ = 1 :=
      congrArg Subtype.val (show action s g x = x by rw [hg]; rfl)
    rw [_root_.mul_one] at h1
    exact (mul_inv_eq_one.mp h1).symm

/-- Associativity would identify the product with reversed group
multiplication. The elements acting by left translation would then be central. -/
theorem nonassociative (hs : s ≠ 1) (hF : ¬ ∀ a b : F, a * b = b * a) :
    ∃ x y z : Points s, op s r (op s r x y) z ≠ op s r x (op s r y z) := by
  by_contra h
  push Not at h
  have hop : ∀ x y : Points s, (op s r x y).1 = y.1 * x.1 := by
    intro x y
    have he : action s (r (op s r x y).1)⁻¹ = action s ((r x.1)⁻¹ * (r y.1)⁻¹) := by
      rw [map_mul]
      exact Equiv.ext (h x y)
    have ha := action_injective s hs he
    rw [← _root_.mul_inv_rev, ← map_mul] at ha
    exact r.injective (inv_injective ha)
  have hc := (center_and_commutator_of_nonabelian_simple (F := F) inferInstance hF).1
  apply hs
  ext g
  let x : Points s := ⟨g⁻¹ * s g, g, rfl⟩
  let a := (r x.1)⁻¹
  have ha : a ∈ Subgroup.centralizer (imageSet s) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    let y' : Points s := ⟨y, hy⟩
    let o : Points s := ⟨1, 1, by simp⟩
    have ho : a * 1 * (s a)⁻¹ = 1 * x.1 := hop x o
    rw [_root_.mul_one, _root_.one_mul] at ho
    have hy' : a * y * (s a)⁻¹ = y * x.1 := hop x y'
    rw [← ho, ← _root_.mul_assoc y] at hy'
    exact (_root_.mul_right_cancel hy').symm
  rw [← Subgroup.centralizer_closure, generate s hs, Subgroup.coe_top,
    Subgroup.centralizer_univ, hc, Subgroup.mem_bot] at ha
  have hx : x.1 = 1 := r.injective (by rw [map_one]; exact inv_eq_one.mp ha)
  exact (inv_mul_eq_one.mp (show g⁻¹ * s g = 1 from hx)).symm

/-- A congruence is invariant under each left translation, hence under
the entire simple group. Its action on the quotient is faithful or trivial. -/
theorem simple (hs : s ≠ 1) {Q : Type u} [MoufangLoop Q] (e : Q ≃ Points s)
    (hmul : ∀ a b : Q, e (a * b) = op s r (e a) (e b)) (K : NormalSubloop Q) :
    K = ⊥ ∨ K = ⊤ := by
  let f : Points s → LoopQuotient K := fun x => LoopQuotient.mk K (e.symm x)
  have hf : ∀ a : Q, f (e a) = LoopQuotient.mk K a := fun a => by simp [f]
  have hfop : ∀ x y, f (op s r x y) = f x * f y := by
    intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← hmul, hf, hf, hf]
    rfl
  let P := fun g : F => ∀ x y, f (action s g x) = f (action s g y) ↔ f x = f y
  have pinv : ∀ g, P g → P g⁻¹ := by
    intro g hg x y
    simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply] using (hg (action s g⁻¹ x) (action s g⁻¹ y)).symm
  have hP : ∀ g : F, P g := by
    intro g
    obtain ⟨b, rfl⟩ := r.surjective g
    have hb : b ∈ Subgroup.closure (imageSet s) := by rw [generate s hs]; trivial
    refine Subgroup.closure_induction (p := fun b _ => P (r b)) ?_ ?_ ?_ ?_ hb
    · intro b hb
      suffices P (r b)⁻¹ by simpa using pinv _ this
      intro x y
      change f (op s r ⟨b, hb⟩ x) = f (op s r ⟨b, hb⟩ y) ↔ f x = f y
      rw [hfop, hfop]
      exact ⟨fun h => mul_left_cancel h, fun h => by rw [h]⟩
    · intro x y
      simp
    · intro a b _ _ ha hb x y
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
    · intro a _ ha
      rw [map_inv]
      exact pinv _ ha
  let H : Subgroup F :=
    { carrier := {g | ∀ x, f (action s g x) = f x}
      one_mem' := by intro x; simp
      mul_mem' := by
        intro a b ha hb x
        rw [map_mul, Equiv.Perm.mul_apply, ha, hb]
      inv_mem' := by
        intro a ha x
        simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] using (ha (action s a⁻¹ x)).symm }
  have hnorm : H.Normal := by
    constructor
    intro a ha g x
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    refine ((hP g _ _).mpr (ha (action s g⁻¹ x))).trans ?_
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have hK : ∀ a : Q, a ∈ K ↔ (r (e a).1)⁻¹ ∈ H := by
    intro a
    rw [← LoopQuotient.mk_eq_one_iff, ← hf]
    change f (e a) = 1 ↔ ∀ x, f (op s r (e a) x) = f x
    constructor
    · intro h x
      rw [hfop, h, MoufangLoop.one_mul]
    · intro h
      have he := h (e 1)
      rwa [hfop, hf 1, LoopQuotient.mk_one, MoufangLoop.mul_one] at he
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hb | ht
  · left
    apply NormalSubloop.ext
    intro a
    rw [NormalSubloop.mem_bot]
    have he : ∀ b ∈ K, (e b).1 = 1 := by
      intro b h
      rw [hK, hb, Subgroup.mem_bot, inv_eq_one] at h
      exact r.injective (h.trans (map_one r).symm)
    exact ⟨fun h => e.injective (Subtype.ext ((he a h).trans (he 1 K.one_mem).symm)),
      fun h => h.symm ▸ K.one_mem⟩
  · right
    apply NormalSubloop.ext
    intro a
    rw [hK, ht]
    exact iff_of_true (Subgroup.mem_top _) NormalSubloop.mem_top

end Simple

section Coordinates

variable {D F G : Type u} [Group D] [Group F] [Group G] {n : ℕ}

def axis (e : G ≃* (Fin n → F)) (i : Fin n) : F →* G where
  toFun x := e.symm (fun j => if j = i then x else 1)
  map_one' := by apply e.injective; simp; rfl
  map_mul' x y := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    funext j
    by_cases hj : j = i <;> simp [hj]

@[simp] theorem axis_apply (e : G ≃* (Fin n → F)) (i j : Fin n) (x : F) :
    e (axis e i x) j = if j = i then x else 1 := by simp [axis]

/-- Pointwise automorphisms in the hypothesis preserve being 1. This forces
a single uniform coordinate homomorphism, injective and hence bijective. -/
theorem uniform [Fintype F] (e : G ≃* (Fin n → F))
    (w : G →* G) (p : Equiv.Perm (Fin n))
    (h : ∀ v i, ∃ a : MulAut F, e (w v) i = a (e v (p⁻¹ i))) :
    ∃ a : Fin n → MulAut F, ∀ v i, e (w v) (p i) = a i (e v i) := by
  have hu : ∀ i, ∃ a : MulAut F, ∀ v, e (w v) (p i) = a (e v i) := by
    intro i
    have hz : ∀ v, e (w v) (p i) = 1 ↔ e v i = 1 := by
      intro v
      obtain ⟨a, ha⟩ := h v (p i)
      rw [ha, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact ⟨fun hv => a.injective (hv.trans (map_one a).symm), fun hv => by rw [hv, map_one]⟩
    let f : F →* F :=
      { toFun := fun x => e (w (axis e i x)) (p i)
        map_one' := by simp
        map_mul' := by intro x y; simp }
    have hi : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro x hx
      simpa using (hz (axis e i x)).mp hx
    refine ⟨MulEquiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, fun v => ?_⟩
    have hk := (hz (v⁻¹ * axis e i (e v i))).mpr (by simp)
    rw [map_mul, map_inv, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at hk
    exact inv_mul_eq_one.mp hk
  choose a ha using hu
  exact ⟨a, fun v i => ha i v⟩

structure Config (D F : Type u) [Group D] [Group F] (n : ℕ) where
  T : TrialityData D
  V : Subgroup D
  hσ : ∀ v ∈ V, T.σ v ∈ V
  hρ : ∀ v ∈ V, T.ρ v ∈ V
  e : V ≃* (Fin n → F)
  p : Equiv.Perm (Fin n)
  q : Equiv.Perm (Fin n)
  a : Fin n → MulAut F
  b : Fin n → MulAut F
  hs : ∀ v : V, ∀ i, e ⟨T.σ v.1, hσ v.1 v.2⟩ (p i) = a i (e v i)
  hr : ∀ v : V, ∀ i, e ⟨T.ρ v.1, hρ v.1 v.2⟩ (q i) = b i (e v i)

namespace Config
variable (C : Config D F n)

def S : C.V →* C.V where
  toFun v := ⟨C.T.σ v.1, C.hσ v.1 v.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

def R : C.V →* C.V where
  toFun v := ⟨C.T.ρ v.1, C.hρ v.1 v.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

theorem es (v : C.V) (i : Fin n) : C.e (C.S v) (C.p i) = C.a i (C.e v i) := C.hs v i
theorem er (v : C.V) (i : Fin n) : C.e (C.R v) (C.q i) = C.b i (C.e v i) := C.hr v i

theorem ss (v : C.V) : C.S (C.S v) = v := Subtype.ext (C.T.σ_apply_σ v.1)
theorem rrr (v : C.V) : C.R (C.R (C.R v)) = v := Subtype.ext (C.T.ρ_apply_ρ_ρ v.1)
theorem sr (v : C.V) : C.S (C.R v) = C.R (C.R (C.S v)) := Subtype.ext (C.T.σ_ρ_eq v.1)

theorem tri (v : C.V) :
    let m := v⁻¹ * C.S v
    m * C.R m * C.R (C.R m) = 1 := Subtype.ext (C.T.triality v.1)

theorem sz (v : C.V) (i : Fin n) : C.e (C.S v) (C.p i) = 1 ↔ C.e v i = 1 := by
  rw [C.es]
  exact ⟨fun h => (C.a i).injective (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩

theorem rz (v : C.V) (i : Fin n) : C.e (C.R v) (C.q i) = 1 ↔ C.e v i = 1 := by
  rw [C.er]
  exact ⟨fun h => (C.b i).injective (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩

theorem S_axis (i : Fin n) (x : F) : C.S (axis C.e i x) = axis C.e (C.p i) (C.a i x) := by
  apply C.e.injective
  funext j
  obtain ⟨j, rfl⟩ := C.p.surjective j
  rw [C.es, axis_apply, axis_apply]
  by_cases h : j = i <;> simp [h]

theorem R_axis (i : Fin n) (x : F) : C.R (axis C.e i x) = axis C.e (C.q i) (C.b i x) := by
  apply C.e.injective
  funext j
  obtain ⟨j, rfl⟩ := C.q.surjective j
  rw [C.er, axis_apply, axis_apply]
  by_cases h : j = i <;> simp [h]

def orbit (i : Fin n) : Set (Fin n) :=
  {j | ∃ g ∈ Subgroup.closure ({C.p, C.q} : Set (Equiv.Perm (Fin n))), g i = j}

theorem sub_orbit (i : Fin n) (A : Set (Fin n)) (hi : i ∈ A)
    (hp : ∀ j ∈ A, C.p j ∈ A) (hq : ∀ j ∈ A, C.q j ∈ A)
    (hp' : ∀ j ∈ A, C.p⁻¹ j ∈ A) (hq' : ∀ j ∈ A, C.q⁻¹ j ∈ A) : C.orbit i ⊆ A := by
  rintro _ ⟨g, hg, rfl⟩
  let P := fun t : Equiv.Perm (Fin n) => ∀ j ∈ A, t j ∈ A
  suffices P g ∧ P g⁻¹ from this.1 i hi
  refine Subgroup.closure_induction (p := fun t _ => P t ∧ P t⁻¹) ?_ ?_ ?_ ?_ hg
  · intro t ht
    rcases (show t = C.p ∨ t = C.q from ht) with rfl | rfl
    · exact ⟨hp, hp'⟩
    · exact ⟨hq, hq'⟩
  · simp [P]
  · intro g h _ _ hg hh
    rw [_root_.mul_inv_rev]
    exact ⟨fun j hj => hg.1 _ (hh.1 j hj), fun j hj => hh.2 _ (hg.2 j hj)⟩
  · intro g _ hg
    rw [_root_.inv_inv]
    exact hg.symm

variable [IsSimpleGroup F]

theorem detect (i j : Fin n) (h : ∀ v : C.V, C.e v i = 1 ↔ C.e v j = 1) : i = j := by
  by_contra hij
  obtain ⟨x, hx⟩ := exists_ne (1 : F)
  apply hx
  simpa using (h (axis C.e i x)).mpr (by simp [Ne.symm hij])

theorem pp (i : Fin n) : C.p (C.p i) = i := by
  apply C.detect
  intro v
  simpa only [C.ss] using (C.sz (C.S v) (C.p i)).trans (C.sz v i)

theorem qqq (i : Fin n) : C.q (C.q (C.q i)) = i := by
  apply C.detect
  intro v
  simpa only [C.rrr] using
    (C.rz (C.R (C.R v)) (C.q (C.q i))).trans ((C.rz (C.R v) (C.q i)).trans (C.rz v i))

theorem pq (i : Fin n) : C.p (C.q i) = C.q (C.q (C.p i)) := by
  apply C.detect
  intro w
  let v := C.R (C.R (C.S w))
  have hv : C.S (C.R v) = w := by simp only [v, C.rrr, C.ss]
  have h := ((C.sz (C.R v) (C.q i)).trans (C.rz v i)).trans
    ((C.rz (C.R (C.S v)) (C.q (C.p i))).trans
      ((C.rz (C.S v) (C.p i)).trans (C.sz v i))).symm
  rwa [← C.sr, hv] at h

theorem orbit_subset (i : Fin n) (A : Set (Fin n)) (hi : i ∈ A)
    (hp : ∀ j ∈ A, C.p j ∈ A) (hq : ∀ j ∈ A, C.q j ∈ A) : C.orbit i ⊆ A := by
  apply C.sub_orbit i A hi hp hq
  · intro j hj
    have h : C.p⁻¹ j = C.p j := C.p.injective (by rw [C.pp]; simp)
    rw [h]
    exact hp j hj
  · intro j hj
    have h : C.q⁻¹ j = C.q (C.q j) := C.q.injective (by rw [C.qqq]; simp)
    rw [h]
    exact hq _ (hq j hj)

theorem no_pair (hF : ¬ ∀ a b : F, a * b = b * a)
    (i : Fin n) (hq : C.q i = i) : C.p i = i := by
  by_contra hp
  apply (not_prod_aut_eq_id_or_inv inferInstance hF (C.b i) (C.b i * C.b i)).2
  intro x
  let v := axis C.e i x⁻¹
  let m := v⁻¹ * C.S v
  have hm : C.e m i = x := by simp [m, v, C.S_axis, Ne.symm hp]
  have hr : ∀ u, C.e (C.R u) i = C.b i (C.e u i) := fun u => by
    simpa only [hq] using C.er u i
  have ht : m * C.R m * C.R (C.R m) = 1 := C.tri v
  have hh := congrFun (congrArg C.e ht) i
  simp only [map_mul, Pi.mul_apply, hr, hm, map_one, Pi.one_apply, _root_.mul_assoc] at hh
  exact eq_inv_of_mul_eq_one_right hh

theorem distinct (i : Fin n) (hq : C.q i ≠ i) :
    C.q (C.q i) ≠ C.q i ∧ C.q (C.q i) ≠ i := by
  refine ⟨fun h => hq (C.q.injective h), ?_⟩
  intro h
  have hh := C.qqq i
  rw [h] at hh
  exact hq hh

/-- The triality product on a single coordinate cannot have support on
two disjoint three-cycles. -/
theorem cycle (i : Fin n) (hq : C.q i ≠ i) :
    C.p i = i ∨ C.p i = C.q i ∨ C.p i = C.q (C.q i) := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  have h3 : C.q (C.p i) ≠ i := fun h => h2 (C.q.injective (h.trans (C.qqq i).symm))
  have h4 : C.q (C.q (C.p i)) ≠ i := by
    intro h
    apply h1
    simpa only [C.qqq] using congrArg C.q h
  obtain ⟨x, hx⟩ := exists_ne (1 : F)
  have hh := congrFun (congrArg C.e (C.tri (axis C.e i x))) i
  have hqi := (C.distinct i hq).2
  simp [C.S_axis, C.R_axis, Ne.symm h0, Ne.symm hq, Ne.symm hqi, Ne.symm h3, Ne.symm h4] at hh
  exact hx hh


theorem third_fixed (i : Fin n) (hp : C.p i = i) (hq : C.q i ≠ i) (v : C.V) :
    C.e (C.S v) i = C.e v i := by
  have hqi := (C.distinct i hq).2
  have h := congrFun (congrArg C.e (C.tri (axis C.e i (C.e v i)))) i
  simp [C.S_axis, C.R_axis, hp, Ne.symm hq, Ne.symm hqi] at h
  have h' := C.es v i
  rw [hp] at h'
  exact h'.trans (inv_mul_eq_one.mp h).symm

theorem orient (i : Fin n) (hq : C.q i ≠ i) :
    ∃ a, C.q a ≠ a ∧ C.p a = C.q a ∧ i ∈ ({a, C.q a, C.q (C.q a)} : Set (Fin n)) := by
  rcases C.cycle i hq with h | h | h
  · exact ⟨C.q i, (C.distinct i hq).1, by rw [C.pq, h], by simp [C.qqq]⟩
  · exact ⟨i, hq, h, by simp⟩
  · refine ⟨C.q (C.q i), ?_, ?_, by simp [C.qqq]⟩
    · rw [C.qqq]
      exact Ne.symm (C.distinct i hq).2
    · rw [C.qqq, ← h, C.pp]

theorem orbit_triple (i a b c : Fin n) (hi : i ∈ ({a, b, c} : Set (Fin n)))
    (pa : C.p a = b) (pb : C.p b = a) (pc : C.p c = c)
    (qa : C.q a = b) (qb : C.q b = c) (qc : C.q c = a) :
    C.orbit i = {a, b, c} := by
  apply Set.Subset.antisymm
  · apply C.orbit_subset i _ hi
    · intro j hj
      rcases (show j = a ∨ j = b ∨ j = c from hj) with rfl | rfl | rfl <;> simp [pa, pb, pc]
    · intro j hj
      rcases (show j = a ∨ j = b ∨ j = c from hj) with rfl | rfl | rfl <;> simp [qa, qb, qc]
  · have hi' : i ∈ C.orbit i := ⟨1, Subgroup.one_mem _, rfl⟩
    have step : ∀ j ∈ C.orbit i, C.q j ∈ C.orbit i := by
      rintro j ⟨g, hg, rfl⟩
      exact ⟨C.q * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, rfl⟩
    have hi'' := step _ hi'
    have hi''' := step _ hi''
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp only [qa, qb, qc] at hi'' hi''' <;>
      simp [Set.insert_subset_iff, Set.singleton_subset_iff, hi', hi'', hi''']

/-- Coordinates on a triple can be read by transporting all three factors
to the one fixed by the reflection. -/
theorem triple (i : Fin n) (hq : C.q i ≠ i) :
    GZLemma4Orbit C.T C.V C.hσ C.hρ C.e (C.orbit i) := by
  obtain ⟨a, ha, pa, hi⟩ := C.orient i hq
  let b := C.q a
  let c := C.q b
  have ab : a ≠ b := Ne.symm ha
  have bc : b ≠ c := Ne.symm (C.distinct a ha).1
  have ac : a ≠ c := Ne.symm (C.distinct a ha).2
  have pb : C.p b = a := by change C.p (C.q a) = a; rw [← pa, C.pp]
  have pc : C.p c = c := by change C.p (C.q b) = c; rw [C.pq, pb]
  have qc : C.q c = a := C.qqq a
  have hc := C.third_fixed c pc (by rw [qc]; exact ac)
  have hO := C.orbit_triple i a b c hi pa pb pc rfl rfl qc
  let x : MulAut F := (C.b c).symm
  let y : MulAut F := C.b b
  have rx : ∀ v, x (C.e (C.R v) a) = C.e v c := by
    intro v
    have e := C.er v c
    rw [qc] at e
    rw [e]
    exact (C.b c).symm_apply_apply _
  have ry : ∀ v, y (C.e v b) = C.e (C.R v) c := fun v => (C.er v b).symm
  have x' : ∀ v, x (C.e v a) = C.e (C.R (C.R v)) c := by
    intro v
    simpa only [C.rrr] using rx (C.R (C.R v))
  have sx : ∀ v, x (C.e (C.S v) a) = y (C.e v b) := by
    intro v
    rw [x', ← C.sr, hc, ry]
  refine .triple a b c ab bc ac hO x y 1 sx ?_ hc rx ?_ (fun v => (ry v).symm)
  · intro v
    change y (C.e (C.S v) b) = x (C.e v a)
    rw [← sx, C.ss]
  · intro v
    change y (C.e (C.R v) b) = x (C.e v a)
    rw [ry, x']


/-- A one-point orbit. On its corresponding simple group, the commutator
image is exactly the part of the ambient triality loop supported there. -/
theorem singleton (i : Fin n) (hp : C.p i = i) (hq : C.q i = i)
    (hF : ¬ ∀ a b : F, a * b = b * a) :
    GZLemma4Orbit C.T C.V C.hσ C.hρ C.e (C.orbit i) := by
  have hO : C.orbit i = {i} := by
    apply Set.Subset.antisymm
    · apply C.orbit_subset i _ (by simp) <;> simp [hp, hq]
    · exact Set.singleton_subset_iff.mpr ⟨1, Subgroup.one_mem _, rfl⟩
  rw [hO]
  let A := axis C.e i
  have hA : ∀ x, ∀ j ∉ ({i} : Set (Fin n)), C.e (A x) j = 1 := by
    intro x j hj
    simp [A, show j ≠ i from hj]
  have hA' : ∀ v : C.V, (∀ j ∉ ({i} : Set (Fin n)), C.e v j = 1) → A (C.e v i) = v := by
    intro v hv
    apply C.e.injective
    funext j
    by_cases h : j = i
    · simp [A, h]
    · simp [A, h, hv j h]
  have hS : ∀ x, C.S (A x) = A (C.a i x) := by
    intro x
    simp only [A, C.S_axis, hp]
  have hR : ∀ x, C.R (A x) = A (C.b i x) := by
    intro x
    simp only [A, C.R_axis, hq]
  by_cases h : C.a i = 1
  · have fixS : ∀ x, C.S (A x) = A x := by
      intro x
      rw [hS, h]
      rfl
    have fixR : ∀ x, C.R (A x) = A x := by
      intro x
      have h1 := C.sr (A x)
      rw [fixS, hR, fixS] at h1
      have h2 : C.R (A x) = C.R (C.R (A x)) := by rw [hR]; exact h1
      have h3 := congrArg C.R h2
      rw [C.rrr] at h3
      exact h2.trans h3
    refine .fixed i rfl ?_ ?_
    · intro v hv
      rw [← hA' v hv]
      exact congrArg Subtype.val (fixS _)
    · intro v hv
      rw [← hA' v hv]
      exact congrArg Subtype.val (fixR _)
  let f : F →* D := C.V.subtype.comp A
  have inj : Function.Injective f := by
    intro x y hxy
    have hAxy : A x = A y := Subtype.ext hxy
    simpa [A] using congrFun (congrArg C.e hAxy) i
  have fs : ∀ x, C.T.σ (f x) = f (C.a i x) := fun x => congrArg Subtype.val (hS x)
  have fr : ∀ x, C.T.ρ (f x) = f (C.b i x) := fun x => congrArg Subtype.val (hR x)
  have him : ∀ x, f x ∈ C.T.Mset ↔ x ∈ imageSet (C.a i) := by
    intro x
    constructor
    · intro hx
      refine ⟨C.b i x, inj ?_⟩
      rw [map_mul, map_inv, ← fs, ← fr, C.T.rho_inv_mul_σ_rho hx]
    · rintro ⟨g, rfl⟩
      exact ⟨f g, by rw [map_mul, map_inv, fs]⟩
  let X := Points (C.a i)
  let mul := op (C.a i) (C.b i)
  have fmul : ∀ x y : X, f (mul x y).1 =
      (C.T.ρ (f x.1))⁻¹ * f y.1 * (C.T.ρ (C.T.ρ (f x.1)))⁻¹ := by
    intro x y
    change f ((C.b i x.1)⁻¹ * y.1 * (C.a i (C.b i x.1)⁻¹)⁻¹) = _
    rw [map_mul, map_mul, map_inv, map_inv, ← fs, map_inv, ← fr, map_inv, _root_.inv_inv,
      C.T.σ_ρ_eq, C.T.σ_mem_M ((him x.1).mpr x.2), map_inv, map_inv]
  refine .paige i rfl ?_ ?_
  · obtain ⟨x, y, z, hxyz⟩ := nonassociative (C.a i) (C.b i) h hF
    refine ⟨A x.1, A y.1, A z.1, hA _, hA _, hA _, (him _).mpr x.2, (him _).mpr y.2,
      (him _).mpr z.2, ?_⟩
    intro he
    apply hxyz
    apply Subtype.ext
    apply inj
    rw [fmul, fmul, fmul, fmul]
    exact he
  · intro Q _ e hmul K
    let e' : Q ≃ X :=
      { toFun := fun x => ⟨C.e (e x).1 i, (him _).mp (by
          change (A (C.e (e x).1 i)).1 ∈ C.T.Mset
          rw [hA' _ (e x).2.2]
          exact (e x).2.1)⟩
        invFun := fun y => e.symm ⟨A y.1, (him _).mpr y.2, hA _⟩
        left_inv := by
          intro x
          apply e.injective
          rw [e.apply_symm_apply]
          exact Subtype.ext (hA' _ (e x).2.2)
        right_inv := by
          intro y
          apply Subtype.ext
          simp [A] }
    have hf : ∀ x, f (e' x).1 = (e x).1.1 := fun x => congrArg Subtype.val (hA' _ (e x).2.2)
    apply simple (C.a i) (C.b i) h e' _ K
    intro x y
    apply Subtype.ext
    apply inj
    rw [fmul, hf, hf, hf, hmul]

end Config
end Coordinates

end FactorOrbits

universe u

/-- The entire orbit hypothesis in `GZPublishedInputs` follows from the triality
axioms and elementary group theory. -/
theorem s_simple_orbit_classification
    (D : Type u) [Group D] (T : TrialityData D)
    (V : Subgroup D) (hVσ : ∀ v ∈ V, T.σ v ∈ V) (hVρ : ∀ v ∈ V, T.ρ v ∈ V)
    (F : Type u) [Group F] [Fintype F] [IsSimpleGroup F]
    (hF : ¬ ∀ a b : F, a * b = b * a)
    (n : ℕ) [NeZero n] (eV : V ≃* (Fin n → F))
    (π_σ π_ρ : Equiv.Perm (Fin n))
    (hσ : ∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.σ v.1, hVσ v.1 v.2⟩ i = φ (eV v (π_σ⁻¹ i)))
    (hρ : ∀ (v : V) (i : Fin n), ∃ φ : MulAut F, eV ⟨T.ρ v.1, hVρ v.1 v.2⟩ i = φ (eV v (π_ρ⁻¹ i))) :
    GZLemma4 T V hVσ hVρ eV π_σ π_ρ := by
  let S : V →* V :=
    { toFun := fun v => ⟨T.σ v.1, hVσ v.1 v.2⟩
      map_one' := Subtype.ext (map_one T.σ)
      map_mul' := fun x y => Subtype.ext (map_mul T.σ x.1 y.1) }
  let R : V →* V :=
    { toFun := fun v => ⟨T.ρ v.1, hVρ v.1 v.2⟩
      map_one' := Subtype.ext (map_one T.ρ)
      map_mul' := fun x y => Subtype.ext (map_mul T.ρ x.1 y.1) }
  obtain ⟨a, ha⟩ := FactorOrbits.uniform eV S π_σ hσ
  obtain ⟨b, hb⟩ := FactorOrbits.uniform eV R π_ρ hρ
  let C : FactorOrbits.Config D F n := ⟨T, V, hVσ, hVρ, eV, π_σ, π_ρ, a, b, ha, hb⟩
  intro i
  by_cases hq : C.q i = i
  · exact C.singleton i (C.no_pair hF i hq) hq hF
  · exact C.triple i hq

end MoufangAssoc

#print axioms MoufangAssoc.s_simple_orbit_classification

