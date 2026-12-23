import CubicCycles

/-! # The five-row component forced by an inverse pair -/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w a b c d e f z : Vertex x y}

theorem Triple.second_hit (tr : Triple u a b c) (h : Share 2 u v) :
    Edge v b ∨ Edge v c := by
  rcases tr.hit h with p|p|p
  · exact .inl p.2
  · exact .inr p.2
  · exact .inl p.1

theorem rectangle (p : a ≠ b) (ua : Edge u a) (va : Edge v a) (ub : Edge u b)
    (vb : Edge v b) : Share 2 u v := two_iff.mpr ⟨a,b,p,ua,va,ub,vb⟩

namespace CubicCase
variable (G : CubicCase x y)
include G

theorem extra (hu : Triple u b c a) (hb : Triple b u v e) (hc : Triple c u v f)
    (nv : ¬ Edge v a) : Edge e a ∨ Edge f a := by
  have tr := triple_of G.deg hu.2.1.symm hu.2.2.1.symm hu.1 hu.third hu.first hu.second
  rcases G.touch tr with l | r
  · exact .inl (edge_rev ((hb.second_hit (share_sym l)).resolve_left (mt edge_rev nv)))
  · exact .inr (edge_rev ((hc.second_hit (share_sym r)).resolve_left (mt edge_rev nv)))

theorem exclusive (hu : Triple u b c a) (hv : Triple v b c d)
    (hb : Triple b u v e) (ea : Edge e a) (ed : Edge e d) : False :=
  G.sparse hb
    (rectangle hu.1 hu.first hv.first hu.second hv.second)
    (rectangle hu.2.1 hu.first (edge_rev hb.third) hu.third ea)
    (rectangle hv.2.1 hv.first (edge_rev hb.third) hv.third ed)

theorem end_row (hu : Triple u b c a) (hw : Triple w a d z) (ha : Triple a w u e)
    (wb : ¬ Edge w b) (wc : ¬ Edge w c) (ed : ¬ Edge e d) : Edge e z := by
  have step := (G.touch ha).resolve_left (fun h => by
    rcases hu.hit (share_sym h) with h|h|h
    · exact wb h.1
    · exact wb h.1
    · exact wc h.1)
  exact (hw.second_hit step).resolve_left ed

theorem island (hu : Triple u b c a) (hv : Triple v b c d)
    (hw : Triple w a d z) (hb : Triple b u v e) (hc : Triple c u v f)
    (wb : ¬ Edge w b) (wc : ¬ Edge w c) (ea : Edge e a) (fd : Edge f d) : False := by
  have ed := G.exclusive hu hv hb ea
  have fa : ¬ Edge f a := fun h => G.exclusive hu.swap hv.swap hc h fd
  have ua := hu.third
  have vd := hv.third
  have wu : w ≠ u := fun h => wb (h.symm ▸ hu.first)
  have wv : w ≠ v := fun h => wb (h.symm ▸ hv.first)
  have we : w ≠ e := fun h => wb (h.symm ▸ edge_rev hb.third)
  have wf : w ≠ f := fun h => wc (h.symm ▸ edge_rev hc.third)
  have ef : e ≠ f := fun h => ed (h.symm ▸ fd)
  have ha := triple_of G.deg wu we hb.2.1 (edge_rev hw.first) (edge_rev ua) (edge_rev ea)
  have hd := triple_of G.deg wv wf hc.2.2.1 (edge_rev hw.second) (edge_rev vd) (edge_rev fd)
  have ez := G.end_row hu hw ha wb wc ed
  have fz := G.end_row hv hw.swap hd wb wc fa
  have hz := triple_of G.deg we wf ef (edge_rev hw.third) (edge_rev ez) (edge_rev fz)
  have bz : b ≠ z := fun h => wb (h.symm ▸ hw.third)
  have cz : c ≠ z := fun h => wc (h.symm ▸ hw.third)
  have he := triple_of G.deg hu.2.1 bz hw.2.1 (edge_rev hb.third) ea ez
  have hf := triple_of G.deg hv.2.2.1 cz hw.2.2.1 (edge_rev hc.third) fd fz
  have bound := G.obs.no_island G.proper G.maj G.deg (by decide)
    {u,v,w,e,f} {a,b,c,d,z} (by simp) (by
      intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      rw [mem_nb] at hj
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · have := (hu.test _).mp hj; grind
      · have := (hv.test _).mp hj; grind
      · have := (hw.test _).mp hj; grind
      · have := (he.test _).mp hj; grind
      · have := (hf.test _).mp hj; grind) (by
      intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      rw [mem_nb] at hj
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · have := (ha.test _).mp hj; grind
      · have := (hb.test _).mp hj; grind
      · have := (hc.test _).mp hj; grind
      · have := (hd.test _).mp hj; grind
      · have := (hz.test _).mp hj; grind)
  exact G.big.not_ge (bound.trans (Finset.card_le_five.trans (by decide)))

theorem cross (hu : Triple u b c a) (hv : Triple v b c d)
    (hw : Triple w a d z) (ne : u ≠ v) : False := by
  obtain ⟨i,hi⟩ := complete_triple G.deg ne (edge_rev hu.first) (edge_rev hv.first)
  obtain ⟨j,hj⟩ := complete_triple G.deg ne (edge_rev hu.second) (edge_rev hv.second)
  have va : ¬ Edge v a := by
    rw [hv.test]
    exact fun h => h.elim hu.2.1.symm (fun h => h.elim hu.2.2.1.symm hw.1)
  have ud : ¬ Edge u d := by
    rw [hu.test]
    exact fun h => h.elim hv.2.1.symm (fun h => h.elim hv.2.2.1.symm hw.1.symm)
  have wu : w ≠ u := fun h => ud (h ▸ hw.second)
  have wv : w ≠ v := fun h => va (h ▸ hw.first)
  have wb : ¬ Edge w b := by
    intro h
    have eq := ((hi.test _).mp (edge_rev h)).resolve_left wu |>.resolve_left wv
    exact G.exclusive hu hv hi (eq ▸ hw.first) (eq ▸ hw.second)
  have wc : ¬ Edge w c := by
    intro h
    have eq := ((hj.test _).mp (edge_rev h)).resolve_left wu |>.resolve_left wv
    exact G.exclusive hu.swap hv.swap hj (eq ▸ hw.first) (eq ▸ hw.second)
  rcases G.extra hu hi hj va with ia | ja
  · have jd := (G.extra hv hi.swap hj.swap ud).resolve_left (G.exclusive hu hv hi ia)
    exact G.island hu hv hw hi hj wb wc ia jd
  · have id' := (G.extra hv hi.swap hj.swap ud).resolve_right
      (G.exclusive hu.swap hv.swap hj ja)
    exact G.island hu.swap hv.swap hw hj hi wc wb ja id'

end CubicCase
end MoufangAssoc.Research
