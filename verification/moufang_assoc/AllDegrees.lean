import ShortCycle

/-! # Restrictions that apply simultaneously at all degrees -/
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {a b : Q} {r : ℕ}

theorem SplitRows.short (D : SplitRows x y a b)
    (hm : Fintype.card Q < 2*cardSet (S_xy x y))
    (deg : ∀ i : Vertex x y, (nb i).card = r) (large : 5 ≤ r)
    (big : 3*r < Fintype.card (Vertex x y))
    (p : PairMove x y) (ne : p.f.support.Nonempty)
    (sub : p.f.support ⊆ nb (cls x y 1)) :
    ∃ i j : Vertex x y, i ≠ j ∧ (diffN i j).card + 2 ≤ r := by
  by_contra! n
  have gap (i j : Vertex x y) (e : i ≠ j) : r ≤ (diffN i j).card + 1 := by
    have := n i j e; omega
  have small := (Finset.card_le_card sub).trans (deg _).le
  have lo : r ≤ D.spots.card + 1 := gap _ _ D.apart
  have up := D.proper hm deg big
  let o := cls x y 1
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show (nb o \ D.spots).card = 1 by
    rw [Finset.card_sdiff_of_subset D.to_base,deg]; omega)
  obtain ⟨t,ht⟩ := p.other_moves ne
  have sz : 3 ≤ p.f.support.card := by
    rw [p.same_delta large gap small t ht]
    have := gap _ _ ht.symm
    omega
  obtain ⟨i,hi⟩ := ne
  obtain ⟨f,hf⟩ := PrimeGraph.pair_move hm w i
  let q : PairMove x y := f
  change q.f w = i at hf
  refine p.no_singleton (a := q.g o) (b := q.g (cls x y a)) (c := q.g (cls x y b))
    large gap small hi sz ?_
  intro j
  obtain ⟨k,rfl⟩ := q.f.surjective j
  rw [q.col,q.col,q.col,← hf,q.f.injective.eq_iff,← Finset.mem_singleton,← hw,
    Finset.mem_sdiff]
  have z : k ∈ D.spots ↔ ¬(k ∈ nb (cls x y a) ↔ k ∈ nb (cls x y b)) := mem_diffN _ _ _
  have l : k ∈ D.spots → k ∈ nb o := fun e => D.to_base e
  tauto

/-- Every possible obstruction at every higher degree has a pair of distinct
rows whose overlap is at least one more than half the degree, rounded up. -/
theorem SixPair.dense (P : SixPair x y) (obs : Obstruction Q)
    (deg : ∀ i : Vertex x y, (nb i).card = r) (large : 5 ≤ r)
    (big : 3*r < Fintype.card (Vertex x y)) :
    Fintype.card (Vertex x y) + 2 ≤ 4*r ∧
      ∀ i : Vertex x y, ∃ j, i ≠ j ∧ r+2 ≤ 2*(nb i ∩ nb j).card := by
  have h := P.large
  have hm : Fintype.card Q < 2*cardSet (S_xy x y) := by omega
  obtain ⟨a,b,same,ne⟩ := obs.ambiguity P.proper hm
  let D : SplitRows x y a b := ⟨same,ne⟩
  obtain ⟨p,m,sub⟩ := P.motion
  obtain ⟨u,v,uv,size⟩ := D.short hm deg large big p m sub
  have d := delta_card u v
  rw [deg,deg] at d
  unfold diffN at size
  refine ⟨D.strict_order hm deg,fun i => ?_⟩
  obtain ⟨q,hq⟩ := PrimeGraph.pair_move hm u i
  let f : PairMove x y := q
  change f.f u = i at hq
  rw [← hq]
  exact ⟨f.f v,f.f.injective.ne uv,by rw [f.score]; omega⟩

structure DensePair (x y : Q) : Prop extends SixPair x y where
  overlap : ∃ r : ℕ, (∀ i : Vertex x y, (nb i).card = r) ∧ 6 ≤ r ∧
    3*r < Fintype.card (Vertex x y) ∧ Fintype.card (Vertex x y) + 2 ≤ 4*r ∧
    ∀ i : Vertex x y, ∃ j, i ≠ j ∧ r+2 ≤ 2*(nb i ∩ nb j).card
  ambiguous : ∃ a b : Q, SplitRows x y a b

theorem Obstruction.dense_pair (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    DensePair x y := by
  have P := obs.six_pair ep
  obtain ⟨r,deg,lo,big,_⟩ := P.high
  obtain ⟨a,b,e,ne⟩ := obs.ambiguity ep.proper (by have := ep.large; omega)
  exact ⟨P,⟨r,deg,lo,big,P.dense obs deg (by omega) big⟩,a,b,e,ne⟩

end MoufangAssoc.Research
