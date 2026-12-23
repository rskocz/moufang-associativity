import CommonFailure

/-! # Two failure classes would force a proper normal subloop -/
namespace MoufangAssoc.Research
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y a : Q}

theorem overlap_ge (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (ha : a ∈ Diff x y) :
    cardSet (fixedSetStabilizer x y) ≤ cardSet (overlap x y a) := by
  classical
  obtain ⟨t,h1,h2⟩ := mem_diff_iff.mp ha
  rw [← row_card hm t⁻¹,cardSet_eq_card_filter,cardSet_eq_card_filter]
  apply Finset.card_le_card_of_injOn (fun z => z⁻¹)
  · intro z hz
    have e : row x y z = row x y t⁻¹ := (Finset.mem_filter.mp hz).2
    have eq (u : Q) : Assoc x y (u*z⁻¹) ↔ Assoc x y (u*t) := by
      have h : Assoc x y (z*u⁻¹) ↔ Assoc x y (t⁻¹*u⁻¹) := Set.ext_iff.mp e _
      have inv (v : Q) : Assoc x y v ↔ Assoc x y v⁻¹ :=
        ⟨assoc_inv_right,fun he => by simpa using assoc_inv_right he⟩
      rw [inv (u*z⁻¹),inv (u*t),mul_inv_rev,mul_inv_rev,inv_inv]
      exact h
    have e1 := eq 1
    rw [MoufangLoop.one_mul,MoufangLoop.one_mul] at e1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt e1.mp h1,mt (eq a).mp h2⟩
  · exact fun _ _ _ _ h => by simpa using congrArg Inv.inv h

theorem diff_two (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (hp : S_xy x y ≠ Set.univ)
    (eq : cardSet (S_xy x y)ᶜ = 2*cardSet (fixedSetStabilizer x y)) :
    cardSet (Diff x y) ≤ 3 * cardSet (fixedSetStabilizer x y) := by
  classical
  let k := cardSet (fixedSetStabilizer x y)
  have pos : 0 < k := by
    unfold k
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  have each (a : Q) : (if a ∈ Diff x y then k else 0) +
      (if a ∈ fixedSetStabilizer x y then k else 0) ≤ cardSet (overlap x y a) := by
    by_cases st : a ∈ fixedSetStabilizer x y
    · rw [ite_eq_left st,ite_eq_left (stable_in_diff hp st),overlap_stable st,eq,two_mul]
    rw [ite_eq_right st,add_zero]
    split
    · exact overlap_ge hm (by assumption)
    · exact Nat.zero_le _
  have count (S : Set Q) : (∑ a : Q, if a ∈ S then k else 0) = cardSet S*k := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,cardSet_eq_card_filter]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => each a)
  rw [Finset.sum_add_distrib,count,count,overlap_sum,eq] at bound
  apply Nat.le_of_mul_le_mul_right _ pos
  unfold k at *
  nlinarith only [bound]

theorem diff_three_rows (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (hp : S_xy x y ≠ Set.univ)
    (size : cardSet (Diff x y) ≤ 3 * cardSet (fixedSetStabilizer x y))
    (hs : a*a ∉ fixedSetStabilizer x y) :
    ∀ u ∈ Diff x y, ∀ v ∈ Diff x y, Near x y u v := by
  classical
  let V := Finset.univ.filter (· ∈ Diff x y)
  let E := V.image (row x y)
  let k := cardSet (fixedSetStabilizer x y)
  have he : cardSet (Diff x y) = E.card * k := by
    rw [cardSet_eq_card_filter]
    rw [Finset.card_eq_sum_card_image (row x y) V]
    refine (Finset.sum_congr (s₂ := E) (g := fun _ => k) rfl ?_).trans ?_
    · intro r hr
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
      have e : V.filter (fun u => row x y u = row x y z) =
          Finset.univ.filter (· ∈ {u | row x y u = row x y z}) := by
        ext u
        simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq]
        exact ⟨And.right,fun e => ⟨near_row rfl e (Finset.mem_filter.mp hz).2,e⟩⟩
      rw [e,← cardSet_eq_card_filter]
      exact row_card hm z
    · rw [Finset.sum_const,smul_eq_mul]
  have pos : 0 < k := by
    unfold k
    rw [cardSet_eq_card_filter]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,stabilizer_one⟩⟩
  have e3 := Nat.le_of_mul_le_mul_right (he.ge.trans size) pos
  have ha : a ∈ Diff x y := mem_diff_iff.mpr (Set.ne_empty_iff_nonempty.mp
    (fun h => hs (empty_overlap_square h)))
  have ha' := diff_inv ha
  have h1 : row x y a ≠ row x y 1 :=
    fun h => hs (stabilizer_mul ((row_unit _ _ _).mp h) ((row_unit _ _ _).mp h))
  have h2 : row x y a⁻¹ ≠ row x y 1 := fun h =>
    h1 ((row_unit _ _ _).mpr (by simpa using stabilizer_inv ((row_unit _ _ _).mp h)))
  have h3 := distinct_inv hs
  have mem (z : Q) (hz : z ∈ Diff x y) : row x y z ∈ E :=
    Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩
  have eq : {row x y a,row x y a⁻¹,row x y 1} = E := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.insert_subset (mem _ ha) (Finset.insert_subset (mem _ ha') ?_)
      exact Finset.singleton_subset_iff.mpr (mem _ (near_self hp _))
    · simpa [h1,h2,h3] using e3
  have tr (z : Q) (hz : z ∈ Diff x y) :
      row x y z = row x y a ∨ row x y z = row x y a⁻¹ ∨ row x y z = row x y 1 := by
    simpa only [← eq,Finset.mem_insert,Finset.mem_singleton] using mem z hz
  intro u hu v hv
  rcases tr u hu with h|h|h <;> rcases tr v hv with g|g|g <;> apply near_row h g
  · exact near_self hp _
  · exact near_inv hs
  · exact near_symm ha
  · exact near_symm (near_inv hs)
  · exact near_self hp _
  · exact near_symm ha'
  · exact ha
  · exact ha'
  · exact near_self hp _

theorem Obstruction.three_stabilizers (obs : Obstruction Q) {x y : Q}
    (hp : S_xy x y ≠ Set.univ)
    (hl : 2 * Fintype.card Q < 3 * cardSet (S_xy x y)) :
    3*cardSet (fixedSetStabilizer x y) ≤ cardSet (S_xy x y)ᶜ := by
  classical
  have total : cardSet (S_xy x y) + cardSet (S_xy x y)ᶜ = Fintype.card Q := by
    rw [cardSet_eq_card_filter,cardSet_eq_card_filter]
    simpa only [Set.mem_compl_iff,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S_xy x y))
  have hm : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
  by_contra! small
  have lo := obs.two_stabilizers hp hm
  have eq : cardSet (S_xy x y)ᶜ = 2*cardSet (fixedSetStabilizer x y) := by
    obtain ⟨r,hr⟩ := stabilizer_dvd_fail hm
    by_cases h : 3 ≤ r
    · have e := Nat.mul_le_mul_left (cardSet (fixedSetStabilizer x y)) h
      rw [Nat.mul_comm _ 3,← hr] at e
      omega
    have e := Nat.mul_le_mul_left (cardSet (fixedSetStabilizer x y)) (show r ≤ 2 by omega)
    rw [Nat.mul_comm _ 2,← hr] at e
    omega
  obtain ⟨a,ha⟩ := obs.square_outside hp hm
  have bd := diff_two hm hp eq
  obtain ⟨N,hN⟩ := diff_closed hp (diff_three_rows hm hp bd ha)
  have ex : ∃ u, u ∉ N := by
    by_contra! all
    have e : Diff x y = Set.univ := by
      rw [← hN]; exact Set.eq_univ_iff_forall.mpr all
    rw [e,cardSet_eq_card_filter] at bd
    simp only [Set.mem_univ,Finset.filter_true,Finset.card_univ] at bd
    omega
  obtain ⟨u,hu⟩ := ex
  obtain ⟨t,ht⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  obtain ⟨z,hz,ne⟩ := obs.spread hp N u hu t
  apply ne
  rw [LoopQuotient.mk_eq_iff]
  change z*t⁻¹ ∈ N.carrier
  rw [hN,mem_diff_iff]
  exact ⟨t,ht,by rwa [inv_mul_cancel_right]⟩

end MoufangAssoc.Research
