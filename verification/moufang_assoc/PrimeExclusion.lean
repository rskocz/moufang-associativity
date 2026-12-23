import PrimeSymmetry

/-! # Excluding every prime number of row classes -/
namespace MoufangAssoc.Research
open scoped Classical

namespace PrimeGraph
variable {p : ℕ} [Fact p.Prime]

/-- A coincident pair of patterns outside the failures propagates along
their difference. In prime order that difference generates the cycle. -/
theorem propagation (S : ZMod p → Prop)
    (rev : ∀ i, S (-i) ↔ S i) (a b : ZMod p) (ne : a ≠ b)
    (rule : ∀ i, S i → (S (i-a) ↔ S (i-b)))
    (z : ZMod p) (s : S z) (sa : S (z+a)) : ∀ i, S i := by
  have plus (i : ZMod p) (hi : S i) : S (i+a) ↔ S (i+b) := by
    have e := rule (-i) ((rev i).mpr hi)
    rw [show -i-a = -(i+a) by ring,show -i-b = -(i+b) by ring,rev,rev] at e
    exact e
  let d := a-b
  have step (n : ℕ) : S (z+n*d) ∧ S (z+n*d+a) := by
    induction n with
    | zero => simpa using And.intro s sa
    | succ n ih =>
      let i := z+(n : ZMod p)*d
      have one : S (i+a-b) := (rule (i+a) ih.2).mp (by rw [add_sub_cancel_right]; exact ih.1)
      have two := (plus (i+a-b) one).mpr (by rw [sub_add_cancel]; exact ih.2)
      have e : z+((n+1 : ℕ) : ZMod p)*d = i+a-b := by
        unfold i d
        push_cast
        ring
      rw [e]
      exact ⟨one,two⟩
  intro i
  have e := (step ((i-z)/d).val).1
  rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ (sub_ne_zero.mpr ne),add_sub_cancel] at e

variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem low_pair {r : ℕ} (deg : ∀ U : Vertex x y, (nb U).card = r)
    (big : 3*r < Fintype.card (Vertex x y)) (pos : 0 < r) (u : Vertex x y) :
    ∃ v, v ≠ u ∧ ¬ Share ((r+1)/2) u v := by
  have sum : ∑ v, (nb u ∩ nb v).card = r*r := by
    have summand (v : Vertex x y) :
        (nb u ∩ nb v).card = ∑ t ∈ nb u, if Edge t v then 1 else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      congr 1
      ext i
      rw [Finset.mem_filter,Finset.mem_inter,mem_nb v,edge_swap v]
    simp_rw [summand]
    rw [Finset.sum_comm]
    have row (i : Vertex x y) : (∑ v, if Edge i v then 1 else 0) = r := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact deg i
    simp_rw [row,Finset.sum_const,smul_eq_mul,deg]
  by_contra h
  have each (v : Vertex x y) : (r+1)/2 ≤ (nb u ∩ nb v).card := by
    by_cases e : v = u
    · rw [e,Finset.inter_self,deg]; omega
    exact Classical.byContradiction fun k => h ⟨v,e,k⟩
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
  rw [sum,Finset.sum_const,smul_eq_mul,Finset.card_univ] at bound
  have one := Nat.mul_le_mul_left (Fintype.card (Vertex x y))
    (show r ≤ 2*((r+1)/2) by omega)
  rw [Nat.mul_left_comm] at one
  have two := Nat.mul_lt_mul_of_pos_right big pos
  rw [Nat.mul_assoc] at two
  omega

theorem exclude {r : ℕ} (obs : Obstruction Q) (hp : S_xy x y ≠ Set.univ)
    (hm : Fintype.card Q < 2*cardSet (S_xy x y)) (card : Fintype.card (Vertex x y) = p)
    (deg : ∀ U : Vertex x y, (nb U).card = r)
    (big : 3*r < Fintype.card (Vertex x y)) (pos : 0 < r) : False := by
  let o := cls x y 1
  obtain ⟨t,ht⟩ := obs.square_outside hp hm
  let u := cls x y t
  let v := cls x y t⁻¹
  have ne : u ≠ v := fun e => distinct_inv ht (cls_eq.mp e)
  obtain ⟨f,g,hf,hg,hfo,h⟩ := edge_transitive hm u o
  have yes : ∃ w, w ≠ o ∧ Share ((r+1)/2) o w := by
    rw [← hfo]
    exact ⟨f v,(hf.ne ne).symm,share_map _ _ hg h (inverse_overlap deg t)⟩
  have irr (w : Vertex x y) : ¬ Edge w w := by
    obtain ⟨a,rfl⟩ := cls_onto _ _ w
    rw [edge_cls,mul_inv_self,not_not]
    exact assoc_one_right _ _
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (pos.trans_eq (deg o).symm)
  obtain ⟨l,base,tr⟩ := simultaneous hm card o _ yes (low_pair deg big pos o)
    ⟨w,(mem_nb _ _).mp hw⟩ irr
  obtain ⟨a,ha⟩ := l.surjective u
  obtain ⟨b,hb⟩ := l.surjective v
  let S := fun i => ¬ Edge o (l i)
  have diff (i j : ZMod p) : ¬ Edge (l i) (l j) ↔ S (j-i) := by
    simpa [base,S,sub_eq_add_neg] using not_congr (tr i j (-i))
  have rev (i : ZMod p) : S (-i) ↔ S i := by
    simpa [S,base,edge_swap (l i) o] using (diff i 0).symm
  have rule (i : ZMod p) (hi : S i) : S (i-a) ↔ S (i-b) := by
    rw [← diff,← diff,ha,hb]
    obtain ⟨d,hd⟩ := cls_onto _ _ (l i)
    unfold S o at hi
    unfold u v
    rw [← hd,edge_cls,MoufangLoop.one_mul,not_not] at hi
    rw [← hd,edge_cls,edge_cls,not_not,not_not]
    exact ⟨inverse_rows hi,fun e => by simpa using inverse_rows hi e⟩
  have some : ∃ i, i ∉ nb o ∪ nb u := by
    by_contra! all
    have lower : Finset.univ ⊆ nb o ∪ nb u := fun i _ => all i
    have bad := (Finset.card_le_card lower).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ,deg,deg] at bad
    omega
  obtain ⟨i,hi⟩ := some
  obtain ⟨m,rfl⟩ := l.surjective i
  rw [Finset.mem_union,not_or,mem_nb,mem_nb] at hi
  have sm : S (m-a) := (diff a m).mp (by rw [ha]; exact hi.2)
  have sm' : S (m-a+a) := by rw [sub_add_cancel]; exact hi.1
  have all := propagation S rev a b (fun e => ne (ha.symm.trans ((congrArg l e).trans hb)))
    rule (m-a) sm sm'
  exact all (l.symm w) (by rw [l.apply_symm_apply]; exact (mem_nb _ _).mp hw)

end PrimeGraph

theorem Obstruction.not_prime_classes {Q : Type*} [MoufangLoop Q] [Fintype Q]
    (obs : Obstruction Q) {x y : Q} (ep : ExceptionalPair x y) :
    ¬ Nat.Prime (Fintype.card (Vertex x y)) := by
  intro prime
  have : Fact (Nat.Prime (Fintype.card (Vertex x y))) := ⟨prime⟩
  have h := ep.large
  obtain ⟨k,q,r,_,_,_,_,hr,lo,_,size,deg⟩ := obs.four_classes ep
  exact PrimeGraph.exclude obs ep.proper (by omega) rfl deg (by omega) (by omega)

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.Obstruction.not_prime_classes
