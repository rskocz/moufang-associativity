import BinaryBlocks

/-! # Parity of common weighted neighbours

We count in the original graph. After passing to the quotient, a
translation interchanges any two distinct labels without fixed points.
-/
namespace MoufangAssoc.Research
open scoped Classical

theorem even_filter {X : Type*} [Fintype X] (p : X → X)
    (inv : ∀ a, p (p a) = a) (free : ∀ a, p a ≠ a)
    (P : X → Prop) [DecidablePred P] (keep : ∀ a, P a → P (p a)) :
    Even (Finset.univ.filter P).card := by
  let f : {a // P a} → {a // P a} := fun x => ⟨p x.val,keep _ x.property⟩
  have h : Function.Involutive f := fun a => Subtype.ext (inv a.val)
  let g := h.toPerm f
  have hg : g ^ 2 ^ 1 = 1 := by
    rw [pow_one,pow_two]
    exact Equiv.ext (fun a => h a)
  rw [← Fintype.card_subtype,even_iff_two_dvd]
  by_contra hn
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hn hg
  exact free a.val (congrArg Subtype.val ha)

namespace BinaryBlocks
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q} (B : BinaryBlocks x y)

/-- The number of neighbours of one vertex in a specified block. -/
noncomputable def weight (i : Vertex x y) (c : LoopQuotient B.N) : ℕ :=
  ((nb i).filter (fun j => B.lab j = c)).card

noncomputable def profile (c : LoopQuotient B.N) : ℕ := B.weight (cls x y 1) c

theorem lift_weight (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (u : Q) (c : LoopQuotient B.N) :
    cardSet (fixedSetStabilizer x y) * B.weight (cls x y u) c =
      cardSet {z | ¬ Assoc x y z ∧ LoopQuotient.mk B.N z = LoopQuotient.mk B.N u * c} := by
  unfold weight
  rw [← pulled_card hm,cardSet_eq_card_filter,cardSet_eq_card_filter]
  apply Finset.card_equiv (L u * inversionPerm Q)
  intro v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,
    mem_nb,edge_cls,B.project,Equiv.Perm.mul_apply,L_apply]
  change (¬ Assoc x y (u*v⁻¹) ∧ LoopQuotient.mk B.N v = c) ↔
    ¬ Assoc x y (u*v⁻¹) ∧ LoopQuotient.mk B.N (u*v⁻¹) = _
  rw [LoopQuotient.mk_mul,LoopQuotient.mk_inv,B.self]
  exact and_congr_right (fun _ => ⟨congrArg _,mul_left_cancel⟩)

theorem weight_eq (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (i : Vertex x y) (c : LoopQuotient B.N) :
    B.weight i c = B.profile (B.lab i * c) := by
  have hk : 0 < cardSet (fixedSetStabilizer x y) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  obtain ⟨u,rfl⟩ := cls_onto _ _ i
  apply Nat.eq_of_mul_eq_mul_left hk
  unfold profile
  rw [B.project,B.lift_weight hm,B.lift_weight hm]
  simp only [LoopQuotient.mk_one,MoufangLoop.one_mul]

theorem block_size (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (c : LoopQuotient B.N) :
    cardSet (fixedSetStabilizer x y) *
      (Finset.univ.filter (fun i => B.lab i = c)).card = cardSet B.N.carrier := by
  obtain ⟨a,rfl⟩ := LoopQuotient.mk_surjective B.N c
  rw [← pulled_card hm,cardSet_eq_card_filter,cardSet_eq_card_filter]
  apply Finset.card_equiv (R a⁻¹)
  intro v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,B.project,
    LoopQuotient.mk_eq_iff,R_apply]
  rfl

theorem size_dvd (hm : Fintype.card Q < 2*cardSet (S_xy x y)) :
    Fintype.card (LoopQuotient B.N) ∣ Fintype.card (Vertex x y) := by
  let m := (Finset.univ.filter (fun i => B.lab i = 1)).card
  have hk : 0 < cardSet (fixedSetStabilizer x y) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  have each (c : LoopQuotient B.N) :
      (Finset.univ.filter (fun i => B.lab i = c)).card = m :=
    Nat.eq_of_mul_eq_mul_left hk ((B.block_size hm c).trans (B.block_size hm 1).symm)
  have full : Finset.univ.image B.lab = Finset.univ := by
    ext c
    simp [B.onto c]
  refine ⟨m,?_⟩
  rw [← Finset.card_univ,Finset.card_eq_sum_card_image B.lab,full]
  rw [Finset.sum_congr rfl (fun u _ => each u),Finset.sum_const,Finset.card_univ,smul_eq_mul]

/-- Any symmetric test on the two counts has even cardinality. -/
theorem parity (hm : Fintype.card Q < 2*cardSet (S_xy x y)) (i j : Vertex x y)
    (ne : B.lab i ≠ B.lab j) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (sym : ∀ m n, P m n → P n m) :
    Even (Finset.univ.filter (fun c => P (B.weight i c) (B.weight j c))).card := by
  let a := B.lab i
  let b := B.lab j
  apply even_filter (fun c => (a*b)*c) (B.cancel _)
  · intro c e
    have h : a*b = 1 := mul_right_cancel (x := c) (e.trans (MoufangLoop.one_mul c).symm)
    exact ne (mul_right_cancel (x := b) (h.trans (B.sq b).symm))
  · intro c hc
    simp only [B.weight_eq hm] at hc ⊢
    change P (B.profile (a*((a*b)*c))) (B.profile (b*((a*b)*c)))
    rw [← B.assoc,B.cancel,← B.assoc b (a*b),B.comm a b,B.cancel]
    exact sym _ _ hc

theorem common_weight_even (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (i j : Vertex x y) (ne : B.lab i ≠ B.lab j) (k : ℕ) :
    Even (Finset.univ.filter (fun c => B.weight i c = k ∧ B.weight j c = k)).card :=
  B.parity hm i j ne (fun a b => a = k ∧ b = k) (fun _ _ h => h.symm)

end BinaryBlocks
end MoufangAssoc.Research
