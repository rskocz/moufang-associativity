import FullQuarter

/-! # The obstruction is impossible, independently of the graph degree -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
universe u
variable {Q : Type u} [MoufangLoop Q] [Fintype Q] {x y a b s t z w : Q}

namespace BinaryBlocks
variable (B : BinaryBlocks x y) {c d : LoopQuotient B.N}

theorem loss_budget (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ) :
    Fintype.card Q + 7*B.fullLoss.card ≤ 8*cardSet (S_xy x y)ᶜ := by
  let π := LoopQuotient.mk B.N
  let A := Finset.univ.filter (fun z => ¬ Assoc x y z)
  have split (S : Finset Q) :
      (∑ c : LoopQuotient B.N, (S.filter (fun t => π t = c)).card) = S.card := by
    simpa only [Finset.mem_univ,Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter S Finset.univ π
  have point (c : LoopQuotient B.N) :
      (Finset.univ.filter (fun t => π t = c)).card +
      7*(B.fullLoss.filter (fun t => π t = c)).card ≤
      8*(A.filter (fun t => π t = c)).card := by
    have loss : A.filter (fun t => π t = c) = B.losses c := by
      ext w
      simp [A,π,and_comm]
    rw [loss]
    let T := B.fullLoss.filter (fun t => π t = c)
    change (B.cell c).card + 7*T.card ≤ 8*(B.losses c).card
    rcases T.eq_empty_or_nonempty with e | ⟨t,ht⟩
    · simpa [e] using B.eighth obs hp c
    · obtain ⟨u,v⟩ := Finset.mem_filter.mp ht
      have only : B.losses c = B.cell c := by
        ext w
        rw [B.mem_losses,B.mem_cell]
        exact ⟨And.left,fun hw => ⟨hw,B.mem_fullLoss.mp u w (hw.trans v.symm)⟩⟩
      have sub : T ⊆ B.cell c := fun _ k => B.mem_cell.mpr (Finset.mem_filter.mp k).2
      have := Finset.card_le_card sub
      rw [only]
      omega
  have p := Finset.sum_le_sum (s := Finset.univ) (fun c _ => point c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    split,split,split,Finset.card_univ] at p
  rw [cardSet_eq_card_filter]
  exact p

end BinaryBlocks

theorem failure_count (x y : Q) :
    cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
  rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
  simpa only [Set.mem_compl_iff,Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ S_xy x y)

/-- Uniform in r. A single split pair forces at least 11/32 failures,
incompatible with a success rate strictly above 2/3. -/
theorem Obstruction.no_degree (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y))
    {r : ℕ} (deg : ∀ i : Vertex x y, (nb i).card = r)
    (big : 3*r < Fintype.card (Vertex x y)) : False := by
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  obtain ⟨B,path⟩ := binary_quotient hm
  obtain ⟨a,b,e,ne⟩ := obs.ambiguity hp hm
  let D : SplitRows x y a b := ⟨e,ne⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.two deg))
  obtain ⟨z,rfl⟩ := cls_onto _ _ i
  have det : Detect x y a b z := (delta_test _ _ _).mp hi
  obtain ⟨s,t,hs,ht,hst⟩ := exists_mul_associating hm z
  have h := detect_changed hs e det (by rw [← hst,MoufangLoop.inv_mul_cancel_left]; exact ht)
  have q := h.full_quarter B path large deg big hs
  have b := B.loss_budget obs hp
  have cost : 11*Fintype.card Q ≤ 32*cardSet (S_xy x y)ᶜ := by omega
  have := failure_count x y
  omega

theorem Obstruction.no_large (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (large : 2*Fintype.card Q < 3*cardSet (S_xy x y)) : False := by
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  have pos : 0 < cardSet (fixedSetStabilizer x y) := by
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  let r := (nb (cls x y 1)).card
  have deg : ∀ i : Vertex x y, (nb i).card = r := fun i =>
    Nat.eq_of_mul_eq_mul_left pos ((degree_card hm i).symm.trans (degree_card hm _))
  apply obs.no_degree hp large deg
  apply Nat.lt_of_mul_lt_mul_left (a := cardSet (fixedSetStabilizer x y))
  unfold r
  rw [← vertices_card hm,Nat.mul_left_comm,← degree_card hm]
  have := failure_count x y
  omega

theorem Obstruction.impossible (obs : Obstruction Q) : False := by
  obtain ⟨x,y,ep⟩ := obs.exceptional
  exact obs.no_large ep.proper ep.large

theorem all_orders (hn : ¬ IsAssociative Q) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,_,_,obs⟩ := counterexample hn fail
  exact obs.impossible

end MoufangAssoc.Research
