import Rigid

/-! # When two rows fail in a common column -/
namespace MoufangAssoc.Research
variable {Q : Type*} [MoufangLoop Q] {x y a b : Q}

def Near (x y a b : Q) : Prop := ∃ z, ¬ Assoc x y (a*z) ∧ ¬ Assoc x y (b*z)
def Diff (x y : Q) : Set Q := {a | Near x y 1 a}

theorem near_symm (h : Near x y a b) : Near x y b a := by
  obtain ⟨t,p,q⟩ := h
  exact ⟨t,q,p⟩

theorem near_left {s : Q} (hs : Assoc x y s) (h : Near x y a b) :
    Near x y (s*a) (s*b) := by
  obtain ⟨z,hz,hz'⟩ := h
  refine ⟨z*s,?_,?_⟩
  · rwa [MoufangLoop.moufang,assoc_sandwich_iff hs]
  · rwa [MoufangLoop.moufang,assoc_sandwich_iff hs]

theorem near_row {a' b' : Q} (ha : row x y a = row x y a')
    (hb : row x y b = row x y b') (h : Near x y a' b') : Near x y a b := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨z,mt (Set.ext_iff.mp ha _).mp hz,mt (Set.ext_iff.mp hb _).mp hz'⟩

theorem near_self (hp : S_xy x y ≠ Set.univ) (a : Q) : Near x y a a := by
  obtain ⟨t,ht⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hp)
  exact ⟨a⁻¹*t,by rwa [mul_inv_cancel_left],by rwa [mul_inv_cancel_left]⟩

theorem mem_diff_iff : a ∈ Diff x y ↔ (overlap x y a).Nonempty := by
  simp only [Diff,Set.mem_ofPred_eq,Near,MoufangLoop.one_mul,Set.Nonempty,overlap]

theorem diff_inv (h : a ∈ Diff x y) : a⁻¹ ∈ Diff x y := by
  obtain ⟨z,hz,hz'⟩ := mem_diff_iff.mp h
  exact mem_diff_iff.mpr ⟨a*z,hz',by rwa [MoufangLoop.inv_mul_cancel_left]⟩

theorem stable_in_diff (hp : S_xy x y ≠ Set.univ) :
    fixedSetStabilizer x y ⊆ Diff x y :=
  fun _ h => near_row rfl ((row_unit _ _ _).mpr h) (near_self hp _)

theorem sq_in_diff (hp : S_xy x y ≠ Set.univ) (ha : a ∉ Diff x y) :
    a*a ∈ Diff x y :=
  stable_in_diff hp (empty_overlap_square (Set.not_nonempty_iff_eq_empty.mp (mt mem_diff_iff.mpr ha)))

theorem inverse_rows {s : Q} (hs : Assoc x y s)
    (h : Assoc x y (a*s)) : Assoc x y (a⁻¹*s) := by
  have he := (assoc_sandwich_iff hs _).mpr (assoc_inv_right h)
  rwa [mul_inv_rev,mul_inv_cancel_left] at he

theorem distinct_inv (hs : a*a ∉ fixedSetStabilizer x y) :
    row x y a ≠ row x y a⁻¹ := by
  intro e
  apply hs
  have st : (a*a)⁻¹ ∈ fixedSetStabilizer x y := by
    apply (row_unit _ _ _).mp
    ext w
    change Assoc x y ((a*a)⁻¹*w) ↔ Assoc x y (1*w)
    have he : Assoc x y (a*(a*w)) ↔ Assoc x y (a⁻¹*(a*w)) := Set.ext_iff.mp e _
    rw [MoufangLoop.inv_mul_cancel_left,← left_alt] at he
    have eq := (show ∀ t, Assoc x y (a*((a)*t)) ↔ Assoc x y (a⁻¹*(a*t)) from
      fun t => Set.ext_iff.mp e _) ((a*a)⁻¹*w)
    rw [MoufangLoop.inv_mul_cancel_left,← left_alt,mul_inv_cancel_left] at eq
    rw [MoufangLoop.one_mul]
    exact eq.symm
  simpa only [inv_inv] using stabilizer_inv st

theorem near_inv (hs : a*a ∉ fixedSetStabilizer x y) : Near x y a a⁻¹ := by
  by_contra h
  have keep (s : Q) (hs' : Assoc x y s) : Assoc x y (a*s) := by
    by_contra he
    exact h ⟨s,he,fun k => he (by simpa using inverse_rows hs' k)⟩
  have st : a ∈ fixedSetStabilizer x y := by
    apply (row_unit _ _ _).mp
    ext t
    change Assoc x y (a*t) ↔ Assoc x y (1*t)
    rw [MoufangLoop.one_mul]
    refine ⟨fun ht => ?_, keep t⟩
    simpa using inverse_rows ht (keep _ ht)
  exact hs (stabilizer_mul st st)

theorem diff_closed (hp : S_xy x y ≠ Set.univ)
    (cl : ∀ a ∈ Diff x y, ∀ b ∈ Diff x y, Near x y a b) :
    ∃ N : NormalSubloop Q, N.carrier = Diff x y := by
  have left {u v : Q} (hu : u ∈ Diff x y) (hv : v ∈ Diff x y) (h : Assoc x y u) :
      u*v ∈ Diff x y := by
    have he := near_left h (cl _ (diff_inv hu) _ hv)
    rw [mul_inv_self] at he
    exact he
  have mul {u v : Q} (hu : u ∈ Diff x y) (hv : v ∈ Diff x y) : u*v ∈ Diff x y := by
    by_cases h : Assoc x y u
    · exact left hu hv h
    by_cases k : Assoc x y v
    · simpa only [inv_inv] using diff_inv (show (u*v)⁻¹ ∈ Diff x y by
        rw [mul_inv_rev]; exact left (diff_inv hv) (diff_inv hu) (assoc_inv_right k))
    · exact mem_diff_iff.mpr ⟨v⁻¹,fun he => k (by simpa using assoc_inv_right he),
        by rwa [MoufangLoop.mul_inv_cancel_right]⟩
  exact normal_of_squares (Diff x y) (near_self hp 1) (fun h => diff_inv h) (fun h k => mul h k)
    (fun u => by by_cases h : u ∈ Diff x y; exact mul h h; exact sq_in_diff hp h)

end MoufangAssoc.Research
