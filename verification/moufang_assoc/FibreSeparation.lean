import FibreQuarter

/-! # Distinct centres in the same class differ on a quarter of every fibre -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) {c d : LoopQuotient B.N}

open FibreMatch

theorem spread_near (seed : ∀ u, B.CloseOn d 1 u → central B.N a u)
    {u v : Q} (p : Relation.EqvGen (B.CloseOn d) u v) :
    central B.N a u ↔ central B.N a v := by
  have step {i j : Q} (h : B.CloseOn d i j) (hi : central B.N a i) : central B.N a j := by
    have e : B.CloseOn d 1 (i⁻¹*j) := by simpa using B.close_left i⁻¹ h
    simpa using central_mul B.N hi (seed _ e)
  induction p with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel i j h => exact ⟨step h,step (B.close_flip h)⟩

theorem move_near (f : Q → Q) (hf : ∀ i j, B.CloseOn d i j → B.CloseOn d (f i) (f j))
    {u v : Q} (p : Relation.EqvGen (B.CloseOn d) u v) : Relation.EqvGen (B.CloseOn d) (f u) (f v) := by
  induction p with
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel i j e => exact .rel _ _ (hf i j e)

theorem close_eq (obs : Obstruction Q) (step : B.CloseOn d a b) : a = b := by
  obtain ⟨U,hU⟩ := normal_of_relation (Relation.EqvGen (B.CloseOn d))
    (fun _ => .refl _) (fun h => .symm _ _ h) (fun h k => .trans _ _ _ h k)
    (fun s _ _ p => B.move_near (s * ·) (fun _ _ h => B.close_left s h) p)
    (fun s _ _ p => B.move_near (· * s) (fun _ _ h => B.close_right s h) p)
  have ext (x : Q) (seed : ∀ t, B.CloseOn d 1 t → central B.N x t) (u : Q) (hu : u ∈ U) :
      central B.N x u := (B.spread_near seed ((hU _).mp hu)).mp
        ⟨B.N.one_mem,fun t _ => assoc_one_mid x t⟩
  have each (x : Q) (hx : B.CloseOn d 1 x) (u : Q) (hu : u ∈ U) : central B.N x u :=
    ext x (fun t ht => ⟨(B.close_origin ht).1,fun _ hz => assoc_swap23 (B.close_adjoint hx ht hz)⟩) u hu
  have both (x : Q) (hx : x ∈ U) (u : Q) (hu : u ∈ U) : central B.N x u :=
    ext x (fun t ht => ⟨(B.close_origin ht).1,fun z hz => assoc_swap12 ((each t ht x hx).2 z hz)⟩) u hu
  have bot := obs.no_group U (fun i hi j hj k hk =>
    (both i hi j hj).2 k (both i hi k hk).1)
  have he : a⁻¹*b ∈ U := (hU _).mpr (.rel _ _ (by simpa using B.close_left a⁻¹ step))
  rw [bot,NormalSubloop.mem_bot] at he
  exact mul_left_cancel (x := a⁻¹) (by rw [inv_mul_self,he])


theorem quarter (obs : Obstruction Q)
    (same : LoopQuotient.mk B.N a = LoopQuotient.mk B.N b)
    (ne : a ≠ b) (c : LoopQuotient B.N) :
    (B.cell c).card ≤ 4*(B.discord c a b).card := by
  by_contra! small
  exact ne (B.close_eq obs (d := LoopQuotient.mk B.N a * c)
    ⟨same,by rw [B.cancel]; exact small⟩)
end BinaryBlocks
end MoufangAssoc.Research
