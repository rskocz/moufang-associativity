import FibreMatch

/-! # A single whole fibre separates reflections

A positive maximal score would generate a nontrivial associative
normal subloop. No condition on the group law of the quotient is needed.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q]
namespace FibreMatch
variable (N : NormalSubloop Q) {a b c : Q}

def central (a b : Q) : Prop := b ∈ N ∧ ∀ y ∈ N, Assoc a b y

theorem central_mul (hb : central N a b) (hc : central N a c) : central N a (b*c) := by
  refine ⟨N.mul_mem hb.1 hc.1,?_⟩
  intro y hy
  apply assoc_swap12
  let x := y*b⁻¹
  have hx := N.mul_mem hy (N.inv_mem hb.1)
  have hxb : x*b = y := inv_mul_cancel_right y b
  have h1 : b*c*a = b*(c*a) := assoc_cycle (hb.2 c hc.1)
  have h2 : c*a*x = c*(a*x) := assoc_swap12 (hc.2 x hx)
  have h3 : a*x*b = a*(x*b) := assoc_swap23 (hb.2 x hx)
  rw [← hxb]
  unfold Assoc
  rw [h1,MoufangLoop.moufang,h2,← MoufangLoop.moufang b c (a*x),h3]

variable [Fintype Q] {m : ℕ}

theorem spread_central (seed : ∀ u, Step N m 1 u → central N a u)
    {u v : Q} (p : Relation.EqvGen (Step N m) u v) :
    central N a u ↔ central N a v := by
  have step {i j : Q} (h : Step N m i j) (hi : central N a i) : central N a j := by
    have e : Step N m 1 (i⁻¹*j) := by simpa using step_left N i⁻¹ h
    simpa using central_mul N hi (seed _ e)
  induction p with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel i j h =>
    refine ⟨step h,step ⟨h.1.symm,h.2.trans ?_⟩⟩
    apply Finset.card_le_card
    intro d hd
    exact (mem_good N).mpr (flip N ((mem_good N).mp hd))

theorem path_move (f : Q → Q) (hf : ∀ i j, Step N m i j → Step N m (f i) (f j))
    {u v : Q} (p : Relation.EqvGen (Step N m) u v) : Relation.EqvGen (Step N m) (f u) (f v) := by
  induction p with
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel i j e => exact .rel _ _ (hf i j e)

theorem step_eq (obs : Obstruction Q) (hm : 0 < m)
    (maximal : ∀ u v : Q, LoopQuotient.mk N u = LoopQuotient.mk N v →
      u ≠ v → (good N u v).card ≤ m) (step : Step N m a b) : a = b := by
  obtain ⟨U,hU⟩ := normal_of_relation (Relation.EqvGen (Step N m))
    (fun _ => .refl _) (fun h => .symm _ _ h) (fun h k => .trans _ _ _ h k)
    (fun s _ _ p => path_move N (s * ·) (fun _ _ h => step_left N s h) p)
    (fun s _ _ p => path_move N (· * s) (fun _ _ h => step_right N s h) p)
  have ext (x : Q) (seed : ∀ t, Step N m 1 t → central N x t) (u : Q) (hu : u ∈ U) :
      central N x u := (spread_central N seed ((hU _).mp hu)).mp
        ⟨N.one_mem,fun t _ => assoc_one_mid x t⟩
  have each (x : Q) (hx : Step N m 1 x) (u : Q) (hu : u ∈ U) : central N x u :=
    ext x (fun t ht => ⟨origin N ht,fun _ hz => assoc_swap23 (adjoint N hm maximal hx ht hz)⟩) u hu
  have both (x : Q) (hx : x ∈ U) (u : Q) (hu : u ∈ U) : central N x u :=
    ext x (fun t ht => ⟨origin N ht,fun z hz => assoc_swap12 ((each t ht x hx).2 z hz)⟩) u hu
  have bot := obs.no_group U (fun i hi j hj k hk =>
    (both i hi j hj).2 k (both i hi k hk).1)
  have he : a⁻¹*b ∈ U := (hU _).mpr (.rel _ _ (by simpa using step_left N a⁻¹ step))
  rw [bot,NormalSubloop.mem_bot] at he
  exact mul_left_cancel (x := a⁻¹) (by rw [inv_mul_self,he])

end FibreMatch

open FibreMatch
variable [Fintype Q]

theorem Obstruction.one_fibre (obs : Obstruction Q) (N : NormalSubloop Q)
    {u v : Q} (same : LoopQuotient.mk N u = LoopQuotient.mk N v)
    {d : LoopQuotient N} (agree : test N u v d) : u = v := by
  by_contra ne
  let D := Finset.univ.filter (fun p : Q × Q =>
    LoopQuotient.mk N p.1 = LoopQuotient.mk N p.2 ∧ p.1 ≠ p.2)
  let score := fun p : Q × Q => (good N p.1 p.2).card
  have mem : (u,v) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,ne⟩
  obtain ⟨⟨a,b⟩,h,top⟩ := Finset.exists_max_image D score ⟨_,mem⟩
  obtain ⟨eq,neq⟩ := (Finset.mem_filter.mp h).2
  have pos : 0 < score (u,v) := Finset.card_pos.mpr ⟨d,(mem_good N).mpr agree⟩
  exact neq (step_eq N obs (pos.trans_le (top _ mem))
    (fun i j e n => top (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,n⟩)) ⟨eq,le_rfl⟩)

end MoufangAssoc.Research
