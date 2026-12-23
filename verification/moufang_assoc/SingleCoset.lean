import SquareNormal

/-! # If the failures form a single translate of their stabilizer -/

namespace MoufangAssoc.Research

variable {Q : Type*} [MoufangLoop Q] {x y a : Q}

theorem empty_overlap_square (he : overlap x y a = ∅) :
    a*a ∈ fixedSetStabilizer x y := by
  have left (z : Q) : Assoc x y (a*(a*z)) ↔ Assoc x y z := by
    have step (t : Q) (ht : ¬ Assoc x y t) : Assoc x y (a*t) := by
      by_contra h
      have bad : t ∈ overlap x y a := ⟨ht,h⟩
      rw [he] at bad
      exact bad
    constructor
    · intro h
      by_contra hn
      exact hn (fixed_back (step z hn) h)
    · intro h
      by_cases h' : Assoc x y (a*z)
      · exact fixed_step h h'
      exact step _ h'
  have hi (t : Q) : Assoc x y t ↔ Assoc x y t⁻¹ :=
    ⟨assoc_inv_right, fun h => by simpa using assoc_inv_right h⟩
  have hs : (a*a)⁻¹ ∈ fixedSetStabilizer x y := by
    intro t
    rw [hi (t * (a*a)⁻¹),mul_inv_rev,inv_inv,left_alt,left,← hi]
  simpa only [inv_inv] using stabilizer_inv hs

variable [Fintype Q]

theorem single_coset_normal
    (he : cardSet (fixedSetStabilizer x y) = cardSet (S_xy x y)ᶜ) :
    ∃ N : NormalSubloop Q, N.carrier = fixedSetStabilizer x y := by
  classical
  let K := fixedSetStabilizer x y
  let T := (S_xy x y)ᶜ
  have hit {a z : Q} (hz : z ∈ T) (ha : a*z ∈ T) : a ∈ K := by
    let A := Finset.univ.filter (· ∈ K)
    let B := Finset.univ.filter (· ∈ T)
    have cov : A.image (· * z) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
        have h : k ∈ K := (Finset.mem_filter.mp hk).2
        have e : Assoc x y (k*z) ↔ Assoc x y z := by
          simpa using stabilizer_inv_mul_iff (stabilizer_inv h) z
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt e.mp hz⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]
        change cardSet K = cardSet T at he
        rw [cardSet_eq_card_filter,cardSet_eq_card_filter] at he
        exact he.ge
    have h : a*z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    rw [← cov] at h
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h
    exact (mul_right_cancel e : k = a) ▸ (Finset.mem_filter.mp hk).2
  refine normal_of_squares _ stabilizer_one (fun h => stabilizer_inv h)
    (fun h g => stabilizer_mul h g) (fun a => ?_)
  by_cases ha : a ∈ K
  · exact stabilizer_mul ha ha
  apply empty_overlap_square
  exact Set.eq_empty_of_forall_notMem (fun z hz => ha (hit hz.1 hz.2))

/-- The stabilizer contains the companion in its own nucleus. -/
theorem nonassoc_stabilizer_large (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (bad : ∃ a ∈ fixedSetStabilizer x y, ∃ b ∈ fixedSetStabilizer x y,
      ∃ c ∈ fixedSetStabilizer x y, ¬ Assoc a b c) :
    16 ≤ cardSet (fixedSetStabilizer x y) := by
  classical
  let K := fixedSetStabilizer x y
  let : MoufangLoop K := {
    one := ⟨1,stabilizer_one⟩
    mul := fun a b => ⟨a.val*b.val,stabilizer_mul a.property b.property⟩
    inv := fun a => ⟨a.val⁻¹,stabilizer_inv a.property⟩
    one_mul := fun a => Subtype.ext (MoufangLoop.one_mul a.val)
    mul_one := fun a => Subtype.ext (MoufangLoop.mul_one a.val)
    inv_mul_cancel_left := fun a b => Subtype.ext (MoufangLoop.inv_mul_cancel_left a.val b.val)
    mul_inv_cancel_right := fun a b => Subtype.ext (MoufangLoop.mul_inv_cancel_right a.val b.val)
    moufang := fun a b c => Subtype.ext (MoufangLoop.moufang a.val b.val c.val)
    moufang_left := fun a b c => Subtype.ext (MoufangLoop.moufang_left a.val b.val c.val) }
  let : Fintype K := Fintype.ofFinite _
  have hn : ¬ IsAssociative K := by
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := bad
    intro ass
    exact h (congrArg Subtype.val (ass ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩))
  let d : K := ⟨compC x y,stabilizer_contains_companion _ _⟩
  have hd : d ∈ Nucleus K := by
    intro a b
    apply Subtype.ext
    exact assoc_cycle2 (fixedPairAdjoint_contains_companion x y a.val b.val
      (stabilizer_subset_fixed a.property) (stabilizer_subset_fixed b.property)
      (stabilizer_subset_fixed (stabilizer_mul a.property b.property)))
  have hne : d ≠ 1 := fun e => proper_majority_companion_ne_one hm hp (congrArg Subtype.val e)
  have h2 : 2 ≤ cardSet (Nucleus K) := by
    rw [cardSet_eq_card_filter, ← show ({d,1} : Finset K).card = 2 by simp [hne]]
    apply Finset.card_le_card
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp at ha
    rcases ha with rfl | rfl
    · exact hd
    · exact nucleus_one_mem
  have h8 := cardSet_nucleus_le_eighth hn
  have eq : Fintype.card K = cardSet K := by
    rw [cardSet_eq_card_filter]
    exact Fintype.card_subtype (· ∈ K)
  change 16 ≤ cardSet K
  omega

end MoufangAssoc.Research
