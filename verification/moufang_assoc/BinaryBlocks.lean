import GraphTable

/-! # The binary quotient of the failure graph

Two rows can be linked if all their differences are hidden by the
neighbourhood of a single row. Components give a normal quotient, with
no cyclic or other extra symmetry assumed.
-/
namespace MoufangAssoc.Research
open scoped Classical

variable {Q : Type*} [MoufangLoop Q] {x y : Q}

def Masked (i j : Vertex x y) : Prop :=
  ∃ w : Vertex x y, ∀ z, ¬ Edge w z → (Edge i z ↔ Edge j z)

def Block (i j : Vertex x y) : Prop := Relation.EqvGen Masked i j

theorem block_equiv (x y : Q) : Equivalence (Block (x := x) (y := y)) :=
  ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

theorem inverse_masked (x y a : Q) : Masked (cls x y a) (cls x y a⁻¹) := by
  refine ⟨cls x y 1,?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := cls_onto _ _ z
  rw [edge_cls,MoufangLoop.one_mul,not_not] at hz
  rw [edge_cls,edge_cls]
  exact not_congr ⟨inverse_rows hz,fun h => by simpa using inverse_rows hz h⟩

theorem block_move {f g : Vertex x y → Vertex x y} (hg : Function.Surjective g)
    (e : ∀ i j, Edge (f i) (g j) ↔ Edge i j) {i j} (h : Block i j) :
    Block (f i) (f j) := by
  unfold Block at *
  induction h with
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel a b h =>
    obtain ⟨w,hw⟩ := h
    refine .rel _ _ ⟨f w,?_⟩
    intro z hz
    obtain ⟨c,rfl⟩ := hg z
    rw [e,e]
    exact hw _ (mt (e _ _).mpr hz)

theorem block_shift (s : Q) (hs : Assoc x y s) (i j : Vertex x y) (h : Block i j) :
    Block (shift x y s i) (shift x y s j) := by
  refine block_move (g := shift x y s⁻¹) ?_ (edge_shift hs) h
  intro u
  obtain ⟨a,rfl⟩ := cls_onto _ _ u
  exact ⟨cls x y (s*a),by rw [shift_cls (assoc_inv_right hs),MoufangLoop.inv_mul_cancel_left]⟩

/-- An arbitrary partition of the vertices induced by a normal quotient
in which every element is its own inverse. -/
structure BinaryBlocks (x y : Q) where
  N : NormalSubloop Q
  lab : Vertex x y → LoopQuotient N
  project : ∀ u, lab (cls x y u) = LoopQuotient.mk N u
  self : ∀ a : LoopQuotient N, a⁻¹ = a

theorem binary_quotient [Fintype Q] (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    ∃ B : BinaryBlocks x y, ∀ i j, B.lab i = B.lab j ↔ Block i j := by
  obtain ⟨N,e⟩ := graph_quotient hm Block (block_equiv x y)
    (fun u => .rel _ _ (inverse_masked _ _ u)) block_shift
  have self (a : LoopQuotient N) : a⁻¹ = a := by
    obtain ⟨u,rfl⟩ := LoopQuotient.mk_surjective N a
    exact ((e u u⁻¹).mpr (.rel _ _ (inverse_masked _ _ u))).symm
  have proj (u : Q) : LoopQuotient.mk N (rep (cls x y u)) = LoopQuotient.mk N u :=
    (e _ _).mpr (by rw [cls_rep]; exact .refl _)
  refine ⟨⟨N,fun i => LoopQuotient.mk N (rep i),proj,self⟩,fun i j => ?_⟩
  simpa only [cls_rep] using e (rep i) (rep j)

namespace BinaryBlocks
variable (B : BinaryBlocks x y)

theorem onto : Function.Surjective B.lab := by
  intro i
  obtain ⟨u,rfl⟩ := LoopQuotient.mk_surjective B.N i
  exact ⟨cls x y u,B.project u⟩

theorem sq (i : LoopQuotient B.N) : i*i = 1 := by
  simpa only [B.self] using mul_inv_self i

theorem comm (i j : LoopQuotient B.N) : i*j = j*i := by
  have h := B.self (i*j)
  rw [mul_inv_rev,B.self,B.self] at h
  exact h.symm

theorem cancel (i j : LoopQuotient B.N) : i*(i*j) = j := by
  rw [← left_alt,B.sq,MoufangLoop.one_mul]

theorem assoc (i j z : LoopQuotient B.N) : (i*j)*z = i*(j*z) := by
  have h := MoufangLoop.moufang j i (j*z)
  rw [B.comm (j*z) j,B.cancel,B.comm j i,B.comm (j*(i*(j*z))) j,B.cancel] at h
  exact h

theorem pair (i j u : LoopQuotient B.N) : (i*u)*(j*u) = i*j := by
  rw [B.assoc i u,B.comm j u,B.cancel]

theorem order [Fintype Q] : ∃ k : ℕ, Fintype.card (LoopQuotient B.N) = 2 ^ k := by
  let : Group (LoopQuotient B.N) := LoopQuotient.toGroup B.assoc
  have prime (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ Fintype.card (LoopQuotient B.N)) :
      p = 2 := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card p hd
    have d := orderOf_dvd_of_pow_eq_one (show u ^ 2 = 1 by rw [pow_two]; exact B.sq u)
    rw [hu] at d
    exact (Nat.le_of_dvd (by decide) d).antisymm hp.two_le
  have pow2 (n : ℕ) (pos : 0 < n) (pr : ∀ p, Nat.Prime p → p ∣ n → p = 2) :
      ∃ k : ℕ, n = 2^k := by
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases one : m = 1
      · exact ⟨0,one⟩
      have d := Nat.minFac_dvd m
      rw [pr _ (Nat.minFac_prime one) d] at d
      obtain ⟨c,rfl⟩ := d
      obtain ⟨k,ek⟩ := ih c (by omega) (by omega)
        (fun p h e => pr p h (e.trans (dvd_mul_left _ _)))
      exact ⟨k+1,by rw [pow_succ',ek]⟩
  exact pow2 _ (Fintype.card_pos_iff.mpr ⟨1⟩) prime

end BinaryBlocks
end MoufangAssoc.Research
