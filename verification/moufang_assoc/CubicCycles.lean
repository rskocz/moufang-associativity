import Cubic

/-! # Counting four-cycles through a cubic vertex -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

structure CubicCase (x y : Q) : Prop where
  obs : Obstruction Q
  proper : S_xy x y ≠ Set.univ
  maj : Fintype.card Q < 2 * cardSet (S_xy x y)
  deg : ∀ U : Vertex x y, (nb U).card = 3
  big : 9 < Fintype.card (Vertex x y)

namespace CubicCase
variable (G : CubicCase x y)
variable {u v w a b c : Vertex x y}
include G

theorem two_partners (u : Vertex x y) :
    ∃ v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ Share 2 u v ∧ Share 2 u w := by
  obtain ⟨i,j,k,ij,ik,jk,p,q⟩ := no_matching G.obs G.proper G.maj G.deg G.big
  obtain ⟨f,g,hf,hg,ei,e⟩ := edge_transitive G.maj i u
  rw [← ei]
  exact ⟨f j,f k,hf.ne ij,hf.ne ik,hf.ne jk,share_map f g hg e p,share_map f g hg e q⟩

/-- Every incidence lies in some square. -/
theorem touch (hu : Triple u a b c) : Share 2 a b ∨ Share 2 a c := by
  by_contra miss
  have force {z : Vertex x y} (ne : u ≠ z) (p : Share 2 u z) :
      Edge z b ∧ Edge z c := by
    rcases hu.hit p with h | h | h
    · exact False.elim (miss (.inl (two_iff.mpr
        ⟨_,_,ne,edge_rev hu.first,edge_rev hu.second,edge_rev h.1,edge_rev h.2⟩)))
    · exact False.elim (miss (.inr (two_iff.mpr
        ⟨_,_,ne,edge_rev hu.first,edge_rev hu.third,edge_rev h.1,edge_rev h.2⟩)))
    · exact h
  obtain ⟨i,j,p,q,r,h,k⟩ := G.two_partners u
  obtain ⟨ib,ic⟩ := force p h
  obtain ⟨jb,jc⟩ := force q k
  exact hu.2.2.1 ((triple_of G.deg p q r (edge_rev hu.second) (edge_rev ib) (edge_rev jb)).unique
    (triple_of G.deg p q r (edge_rev hu.third) (edge_rev ic) (edge_rev jc)))

theorem sparse (hu : Triple u a b c) (ab : Share 2 a b) (ac : Share 2 a c)
    (bc : Share 2 b c) : False := by
  have refl (i : Vertex x y) : Share 2 i i := by simp [Share,G.deg]
  have promote {i j : Vertex x y} (p : Share 1 i j) : Share 2 i j := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp p
    simp only [Finset.mem_inter,mem_nb] at hz
    obtain ⟨f,g,hf,hg,eq,e⟩ := edge_transitive G.maj u z
    have et (d : Vertex x y) (hd : Edge u d) : Edge z (g d) := eq ▸ e _ _ hd
    have tri := triple_of G.deg (hg.ne hu.1) (hg.ne hu.2.1) (hg.ne hu.2.2.1)
      (et _ hu.first) (et _ hu.second) (et _ hu.third)
    have map {m n : Vertex x y} (p : Share 2 m n) : Share 2 (g m) (g n) :=
      share_map g f hf (fun _ _ h => edge_rev (e _ _ (edge_rev h))) p
    have hi := (tri.test _).mp (edge_rev hz.1)
    have hj := (tri.test _).mp (edge_rev hz.2)
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · exact refl _
    · exact map ab
    · exact map ac
    · exact share_sym (map ab)
    · exact refl _
    · exact map bc
    · exact share_sym (map ac)
    · exact share_sym (map bc)
    · exact refl _
  have trans {i j k : Vertex x y} (p : Share 2 i j) (q : Share 2 j k) : Share 2 i k := by
    apply promote
    have sub : ((nb i ∩ nb j) ∪ (nb j ∩ nb k)) ⊆ nb j :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
    have bound := (Finset.card_le_card sub).trans (G.deg _).le
    have sum := Finset.card_union_add_card_inter (nb i ∩ nb j) (nb j ∩ nb k)
    have sub' : ((nb i ∩ nb j) ∩ (nb j ∩ nb k)) ⊆ nb i ∩ nb k := by
      intro z hz
      simp only [Finset.mem_inter] at hz ⊢
      exact ⟨hz.1.1,hz.2.2⟩
    unfold Share at *
    exact le_trans (by omega) (Finset.card_le_card sub')
  have every (i j : Vertex x y) : Share 2 i j := by
    have p := G.obs.graph_connected G.proper G.maj G.deg (by decide) i j
    induction p with
    | rel _ _ h => exact promote h
    | refl _ => exact refl _
    | symm _ _ _ ih => exact share_sym ih
    | trans _ _ _ _ _ ih ik => exact trans ih ik
  have cov : Finset.univ ⊆ (nb u).biUnion nb := by
    intro v _
    obtain ⟨i,_,_,p,q,_⟩ := two_iff.mp (every u v)
    exact Finset.mem_biUnion.mpr ⟨i,(mem_nb _ _).mpr p,(mem_nb _ _).mpr (edge_rev q)⟩
  have bound := (Finset.card_le_card cov).trans
    (Finset.card_biUnion_le_card_mul (nb u) nb 3 (fun i _ => (G.deg i).le))
  rw [Finset.card_univ,G.deg] at bound
  exact G.big.not_ge bound

end CubicCase
end MoufangAssoc.Research
