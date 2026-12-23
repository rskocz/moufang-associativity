import RouteBComplete

/-!
# Independent statement of the target

This statement uses only the multiplication table, a unit, finiteness, and
standard Lean and Mathlib notions. In particular, the conclusion expands
both the count and the three associativity conditions defining the nucleus.
-/
open scoped Classical
universe u

theorem moufang_associativity {L : Type u} [Fintype L] (mul : L → L → L) (e : L)
    (unitL : ∀ a, mul e a = a) (unitR : ∀ a, mul a e = a)
    (left : ∀ a, Function.Bijective (mul a))
    (right : ∀ b, Function.Bijective (fun a => mul a b))
    (moufang : ∀ x y z, mul (mul x y) (mul z x) = mul (mul x (mul y z)) x)
    (witness : ∃ x y z, mul (mul x y) z ≠ mul x (mul y z)) :
    let T := (Finset.univ.filter (fun t : L × L × L =>
      mul (mul t.1 t.2.1) t.2.2 = mul t.1 (mul t.2.1 t.2.2))).card
    64 * T ≤ 43 * Fintype.card L ^ 3 ∧
      (64 * T = 43 * Fintype.card L ^ 3 ↔
        ∃ π : L → (Fin 3 → ZMod 2), (∀ x y, π (mul x y) = π x + π y) ∧
          Function.Surjective π ∧ (∀ n, π n = 0 ↔ ∀ a b,
            mul (mul n a) b = mul n (mul a b) ∧
            mul (mul a n) b = mul a (mul n b) ∧
            mul (mul a b) n = mul a (mul b n))) := by
  let : Mul L := ⟨mul⟩
  let : One L := ⟨e⟩
  obtain ⟨x,y,z,ne⟩ := witness
  exact MoufangAssoc.Research.table_unconditional (L := L)
    unitL unitR left right moufang (fun h => ne (h x y z))

#check @moufang_associativity
#print axioms moufang_associativity
#print axioms MoufangAssoc.Research.Obstruction.no_degree
#print axioms MoufangAssoc.Research.ahmadidelir_unconditional
#print axioms MoufangAssoc.Research.table_unconditional
