import CubicIsland

/-! # Eliminating three failure classes -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}

theorem CubicCase.impossible (G : CubicCase x y) : False := by
  obtain ⟨t,ht⟩ := G.obs.square_outside G.proper G.maj
  let u := cls x y t
  let v := cls x y t⁻¹
  have ne : u ≠ v := fun h => distinct_inv ht (cls_eq.mp h)
  have share : Share 2 u v := inverse_overlap G.deg t
  obtain ⟨b,c,bc,ub,vb,uc,vc⟩ := two_iff.mp share
  obtain ⟨a,hu⟩ := complete_triple G.deg bc ub uc
  obtain ⟨d,hv⟩ := complete_triple G.deg bc vb vc
  have ad : a ≠ d := fun e => ne (hu.unique (e.symm ▸ hv))
  have av : ¬ Edge v a := by
    rw [hv.test]
    exact fun h => h.elim hu.2.1.symm (fun h => h.elim hu.2.2.1.symm ad)
  have du : ¬ Edge u d := by
    rw [hu.test]
    exact fun h => h.elim hv.2.1.symm (fun h => h.elim hv.2.2.1.symm ad.symm)
  have wa : Edge (cls x y 1) a := by
    apply (mem_nb _ _).mp
    apply inverse_diff t
    rw [Finset.mem_sdiff,mem_nb,mem_nb]
    exact ⟨hu.third,av⟩
  have wd : Edge (cls x y 1) d := by
    apply (mem_nb _ _).mp
    apply inverse_diff t⁻¹
    rw [inv_inv,Finset.mem_sdiff,mem_nb,mem_nb]
    exact ⟨hv.third,du⟩
  obtain ⟨z,hw⟩ := complete_triple G.deg ad wa wd
  exact G.cross hu hv hw ne

theorem Obstruction.four_classes (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    ∃ k q r : ℕ, k = cardSet (fixedSetStabilizer x y) ∧ 6 ≤ k ∧
    Fintype.card Q = k*q ∧ cardSet (S_xy x y)ᶜ = k*r ∧
    4 ≤ r ∧ 3*r < q ∧ q+4 ≤ 8*r ∧
    Fintype.card (Vertex x y) = q ∧ ∀ U : Vertex x y, (nb U).card = r := by
  obtain ⟨k,q,r,hk,h6,hq,hr,h3,lo,hi⟩ := (obs.remaining ep).sizes
  have large := ep.large
  have hm : Fintype.card Q < 2 * cardSet (S_xy x y) := by omega
  have vert := vertices_card hm
  rw [← hk,hq] at vert
  have size := (Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) vert).symm
  have deg (u : Vertex x y) : (nb u).card = r := by
    have h := degree_card hm u
    rw [← hk,hr] at h
    exact (Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) h).symm
  refine ⟨k,q,r,hk,h6,hq,hr,?_,lo,hi,size,deg⟩
  by_contra! small
  have eq : r = 3 := by omega
  exact CubicCase.impossible (x := x) (y := y)
    ⟨obs,ep.proper,hm,fun u => (deg u).trans eq,by omega⟩

theorem Obstruction.seventy_eight (obs : Obstruction Q) :
    78 ≤ Fintype.card Q := by
  obtain ⟨x,y,ep⟩ := obs.exceptional
  obtain ⟨k,q,r,_,hk,hq,_,hr,lo,_⟩ := obs.four_classes ep
  rw [hq]
  exact Nat.mul_le_mul hk (show 13 ≤ q by omega)

theorem below_seventy_eight (hn : ¬ IsAssociative Q)
    (size : Fintype.card Q < 78 ∨ nucleusIndex Q < 78) : Conclusion Q := by
  by_contra fail
  obtain ⟨R,l,f,π,hm,hs,obs,hd,_⟩ := routeB_reduced hn fail
  let : MoufangLoop R := l
  let : Fintype R := f
  rcases size with p | p
  · exact p.not_ge (obs.seventy_eight.trans (Fintype.card_le_of_surjective π hs))
  · exact p.not_ge (obs.seventy_eight.trans
      (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨1⟩) hd))

end MoufangAssoc.Research

#print axioms MoufangAssoc.Research.below_seventy_eight
#print axioms MoufangAssoc.Research.Obstruction.four_classes
