import PrimeCycle

/-! # Two cycles must have the same orientation -/
namespace MoufangAssoc.Research.PrimeGraph
open scoped Classical
open Equiv
variable {p : ℕ} [Fact p.Prime]

theorem along (R : ZMod p → ZMod p → Prop) (b : ZMod p)
    (h : ∀ i j, R i j ↔ R (i+1) (j+b)) (i j z : ZMod p) :
    R i j ↔ R (i+z) (j+z*b) := by
  have step (n : ℕ) : R i j ↔ R (i+n) (j+(n : ZMod p)*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← add_assoc]
      exact ih.trans (h _ _)
  simpa using step z.val

theorem cycle_affine (R : ZMod p → ZMod p → Prop)
    (sym : ∀ i j, R i j ↔ R j i)
    (h : ∀ i j, R i j ↔ R (i+1) (j+1))
    (yes : ∃ i, i ≠ 0 ∧ R 0 i) (no : ∃ i, i ≠ 0 ∧ ¬ R 0 i)
    (f : Perm (ZMod p)) (pres : ∀ i j, R i j ↔ R (f i) (f j))
    (free : ∀ i, f i ≠ i) :
    ∃ b, ∀ i, f i = i+b := by
  have diff (i j : ZMod p) : R i j ↔ R 0 (j-i) := by
    simpa [sub_eq_add_neg] using along R 1 (by simpa using h) i j (-i)
  have flip (i : ZMod p) : R 0 i ↔ R 0 (-i) := by
    simpa using (sym 0 i).trans (diff i 0)
  let D := Finset.univ.filter (fun i => i ≠ 0 ∧ R 0 i)
  let E := Finset.univ.filter (fun i => i ≠ 0 ∧ ¬ R 0 i)
  have enough : D.card + E.card < p := by
    have dis : Disjoint D E := by
      rw [Finset.disjoint_left]
      exact fun _ a b => (Finset.mem_filter.mp b).2.2 (Finset.mem_filter.mp a).2.2
    rw [← Finset.card_union_of_disjoint dis]
    apply lt_of_lt_of_eq _ ((Finset.card_univ : (Finset.univ : Finset (ZMod p)).card = _).trans (ZMod.card p))
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun bad => ?_⟩
    have := bad (Finset.mem_univ 0)
    simp [D,E] at this
  have both (i j : ZMod p) : R 0 (j-i) ↔ R 0 (f j-f i) :=
    (diff i j).symm.trans ((pres i j).trans (diff _ _))
  have af : ∃ a b, ∀ i, f i = a*i+b := by
    by_cases small : 2*D.card < p
    · obtain ⟨t,ne,ht⟩ := yes
      apply affine (D := D) ⟨t,by simp [D,ne,ht]⟩ (by simp [D]) small
      · intro i hi
        simp only [D,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
        exact ⟨neg_ne_zero.mpr hi.1,(flip i).mp hi.2⟩
      · intro i j
        simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,sub_ne_zero,f.injective.ne_iff,
          both i j]
    · obtain ⟨t,ne,ht⟩ := no
      apply affine (D := E) ⟨t,by simp [E,ne,ht]⟩ (by simp [E]) (by omega)
      · intro i hi
        simp only [E,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
        exact ⟨neg_ne_zero.mpr hi.1,mt (flip i).mpr hi.2⟩
      · intro i j
        simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,sub_ne_zero,f.injective.ne_iff,
          both i j]
  obtain ⟨a,b,e⟩ := af
  have ae : a = 1 := by
    by_contra ne
    apply free (b/(1-a))
    rw [e]
    field_simp [sub_ne_zero.mpr (Ne.symm ne)]
    ring
  exact ⟨b,fun i => by rw [e,ae,one_mul]⟩

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem move_iff {f g : Perm (Vertex x y)}
    (edge : ∀ i j, Edge i j ↔ Edge (f i) (g j)) (t : ℕ) (i j : Vertex x y) :
    Share t i j ↔ Share t (f i) (f j) := by
  have e : (nb i ∩ nb j).card = (nb (f i) ∩ nb (f j)).card := by
    apply Finset.card_equiv g
    intro k
    simp only [Finset.mem_inter,mem_nb,← edge]
  unfold Share
  rw [e]

theorem simultaneous (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (card : Fintype.card (Vertex x y) = p)
    (v : Vertex x y) (t : ℕ)
    (yes : ∃ w, w ≠ v ∧ Share t v w)
    (no : ∃ w, w ≠ v ∧ ¬ Share t v w)
    (hit : ∃ w, Edge v w)
    (irr : ∀ w : Vertex x y, ¬ Edge w w) :
    ∃ l : ZMod p ≃ Vertex x y, l 0 = v ∧
      ∀ i j z, Edge (l i) (l j) ↔ Edge (l (i+z)) (l (j+z)) := by
  obtain ⟨f,g,hf,hg,e⟩ := paired_cycles hm card
  obtain ⟨l,base,step⟩ := cycle_label card f hf v
  let h := (l.trans g).trans l.symm
  have hs (i : ZMod p) : l (h i) = g (l i) := by simp [h]
  have rev (i j : Vertex x y) : Edge i j ↔ Edge (g i) (f j) :=
    (edge_swap i j).trans ((e j i).trans (edge_swap _ _))
  obtain ⟨i,ine,ia⟩ := yes
  obtain ⟨j,jne,ja⟩ := no
  obtain ⟨b,eb⟩ := cycle_affine (fun i j => Share t (l i) (l j))
    (fun _ _ => ⟨fun h => share_sym h,fun h => share_sym h⟩)
    (fun i j => by rw [← step,← step]; exact move_iff e _ _ _)
    ⟨l.symm i,fun e => ine (by simpa [base] using congrArg l e),by simpa [base] using ia⟩
    ⟨l.symm j,fun e => jne (by simpa [base] using congrArg l e),by simpa [base] using ja⟩
    h (fun i j => by rw [hs,hs]; exact move_iff rev _ _ _)
    (fun i he => cycle_free card g hg (l i) ((hs i).symm.trans (congrArg l he)))
  have act (i j z : ZMod p) : Edge (l i) (l j) ↔ Edge (l (i+z)) (l (j+z*b)) := by
    apply along (fun i j => Edge (l i) (l j)) b _ i j z
    intro i j
    rw [← step,← eb,hs]
    exact e _ _
  have be : b = 1 := by
    by_contra ne
    obtain ⟨u,hu⟩ := hit
    obtain ⟨m,rfl⟩ := l.surjective u
    let z := m/(1-b)
    have ez : 0+z = m+z*b := by
      unfold z
      field_simp [sub_ne_zero.mpr (Ne.symm ne)]
      ring
    have bad := (act 0 m z).mp (by rwa [base])
    rw [ez] at bad
    exact irr _ bad
  exact ⟨l,base,by simpa only [be,mul_one] using act⟩

end MoufangAssoc.Research.PrimeGraph
