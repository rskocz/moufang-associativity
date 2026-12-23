import QuarticLines

/-! # Eliminating degree four

For every row the rows at overlap at least one with it are closed
under taking line partners. Each column is connected by line partners.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

namespace Quartic
variable (G : Quartic x y)
include G

theorem touch (m : Mate u v) : Share 1 u v := by
  unfold Share; rw [G.mate_size m]; decide

theorem two_steps (p : Mate u v) (q : Mate v w) : Share 1 u w := by
  by_contra dis
  obtain ⟨t,h⟩ := q
  have ne : u ≠ t := by
    intro e; subst t
    exact dis (G.touch h.turn.swap.turn.mate)
  have hit {a : Vertex x y} (ua : Edge u a) (va : Edge v a) : Edge t a :=
    (h a).mpr (fun e => dis (share_one ua (e.mp va)))
  obtain ⟨a,b,ab,ua,va,ub,vb⟩ := two_iff.mp
    (show Share 2 u v from (G.mate_size p).ge)
  exact G.no_triple ab (G.mate_ne p) ne (G.mate_ne h.turn.mate)
    ua ub va vb (hit ua va) (hit ub vb)

/-- The other two rows in a column are line partners of each endpoint
of a non-partner pair. -/
theorem across (a : Edge u z) (b : Edge v z) (ne : u ≠ v) (no : ¬ Mate u v)
    (c : Edge w z) (wu : w ≠ u) (wv : w ≠ v) : Mate u w := by
  obtain ⟨i,j,ij,ui,iz,uj,jz⟩ := G.touch_two a
  have iv : i ≠ v := fun e => no (e ▸ ui)
  have jv : j ≠ v := fun e => no (e ▸ uj)
  have eq : ({u,i,j,v} : Finset _) = nb z := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,edge_rev a,edge_rev iz,edge_rev jz,edge_rev b]
    · simp [G.deg,G.mate_ne ui,G.mate_ne uj,ne,ij,iv,jv]
  have e : w ∈ ({u,i,j,v} : Finset _) := eq.symm ▸ (mem_nb _ _).mpr (edge_rev c)
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  grind

theorem via_mate (s : Share 1 u v) (m : Mate v w) : Share 1 u w := by
  by_cases e : u = v
  · subst v; exact G.touch m
  by_cases p : Mate u v
  · exact G.two_steps p m
  obtain ⟨z,hz⟩ := Finset.card_pos.mp s
  simp only [Finset.mem_inter,mem_nb] at hz
  by_cases k : Edge w z
  · exact share_one hz.1 k
  obtain ⟨t,h⟩ := m
  have tz := (h z).mpr (fun r => k (r.mp hz.2))
  have tu : t ≠ u := by intro r; subst t; exact p h.turn.swap.mate
  have tv := (G.mate_ne h.turn.mate).symm
  exact G.two_steps (G.across hz.1 hz.2 e p tz tu tv) h.swap.turn.swap.mate

theorem join (s : Share 1 u v) (r : Share 1 v w) : Share 1 u w := by
  by_cases e : v = w
  · rwa [← e]
  by_cases p : Mate v w
  · exact G.via_mate s p
  obtain ⟨z,hz⟩ := Finset.card_pos.mp r
  simp only [Finset.mem_inter,mem_nb] at hz
  obtain ⟨i,_,_,vi,iz,_⟩ := G.touch_two hz.1
  have iw : i ≠ w := fun h => p (h ▸ vi)
  have wi := G.across hz.2 hz.1 (Ne.symm e) (fun k => p k.flip) iz iw (G.mate_ne vi).symm
  exact G.via_mate (G.via_mate s vi) wi.flip

theorem impossible : False := by
  have every (u v : Vertex x y) : Share 1 u v := by
    have p := G.connected u v
    induction p with
    | refl _ => simp [Share,G.deg]
    | rel _ _ e => exact e
    | symm _ _ _ ih => exact share_sym ih
    | trans _ _ _ _ _ ih ik => exact G.join ih ik
  let u := cls x y 1
  have strict : ∑ v : Vertex x y, (nb u ∩ nb v).card ≤ 4*4 := by
    rw [← overlap_count]
    simp [G.deg]
  let D := Finset.univ.erase u
  have sub : ∑ _v ∈ D, 1 ≤ ∑ v ∈ D, (nb u ∩ nb v).card :=
    Finset.sum_le_sum fun v _ => every u v
  unfold D at sub
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,smul_eq_mul,mul_one] at sub
  have tot := Finset.add_sum_erase Finset.univ (fun v => (nb u ∩ nb v).card)
    (Finset.mem_univ u)
  rw [Finset.inter_self,G.deg] at tot
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := (G.obs.graph_pair G.ep).graph_sizes
  omega

end Quartic

theorem Obstruction.five_classes (obs : Obstruction Q) (ep : ExceptionalPair x y) :
    ∃ k q r : ℕ, k = cardSet (fixedSetStabilizer x y) ∧ 6 ≤ k ∧
    Fintype.card Q = k*q ∧ cardSet (S_xy x y)ᶜ = k*r ∧
    5 ≤ r ∧ 3*r < q ∧ q+4 ≤ 8*r ∧ 16 ≤ q ∧ ¬ Nat.Prime q ∧
    Fintype.card (Vertex x y) = q ∧ ∀ U : Vertex x y, (nb U).card = r := by
  obtain ⟨k,q,r,hk,h6,hq,hr,r4,lo,hi,_,comp,vert,deg⟩ := (obs.graph_pair ep).graph_sizes
  have ne : r ≠ 4 := by
    intro eq
    exact Quartic.impossible (x := x) (y := y)
      ⟨obs,ep,fun u => (deg u).trans eq,by omega⟩
  exact ⟨k,q,r,hk,h6,hq,hr,by omega,lo,hi,by omega,comp,vert,deg⟩

end MoufangAssoc.Research
