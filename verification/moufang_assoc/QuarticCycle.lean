import QuarticLinks

/-! # When rows can share three neighbours

The close-row graph is two-regular. Triangles are impossible, and
each column connects its four rows in that graph.
-/
namespace MoufangAssoc.Research
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

structure TwoNear (x y : Q) : Prop extends Quartic x y where
  two : ∀ i : Vertex x y, (nearSet i).card = 2

namespace TwoNear
variable (G : TwoNear x y)
include G

theorem near_pair (a : Close u v) (b : Close u w) (ne : v ≠ w) :
    nearSet u = {v,w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,a,b]
  · simp [G.two,ne]

theorem triangle (a : Close u v) (b : Close u w) (c : Close v w) : False := by
  obtain ⟨z,uz,vz,wz⟩ := common3 a.2 b.2 (G.deg _)
  have no (i j : Vertex x y) (m : Mate i j) : False := by
    have touch (r : Vertex x y) (hr : Edge r z) : ∃ t, Mate r t ∧ Edge t z := by
      have pos : 0 < (mates i).card := Finset.card_pos.mpr ⟨j,mem_mates.mpr m⟩
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (pos.trans_le (G.mates_uniform i r))
      exact mate_on (mem_mates.mp ht) hr
    obtain ⟨t,ut,tz⟩ := touch u uz
    have tu := (G.mate_ne ut).symm
    have tv : t ≠ v := fun e => G.separate a (e ▸ ut)
    have tw : t ≠ w := fun e => G.separate b (e ▸ ut)
    have eq : ({u,v,w,t} : Finset _) = nb z := by
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,edge_rev uz,edge_rev vz,edge_rev wz,edge_rev tz]
      · simp [G.deg,a.1,b.1,c.1,tu.symm,tv.symm,tw.symm]
    have one {r : Vertex x y} (hr : Edge r z) :
        r = u ∨ r = v ∨ r = w ∨ r = t := by
      simpa only [← eq,Finset.mem_insert,Finset.mem_singleton] using
        (mem_nb _ _).mpr (edge_rev hr)
    obtain ⟨s,vs,sz⟩ := touch v vz
    obtain ⟨p,wp,pz⟩ := touch w wz
    have st : s = t := (one sz).resolve_left (fun e => G.separate a.flip (e ▸ vs))
      |>.resolve_left (G.mate_ne vs).symm |>.resolve_left (fun e => G.separate c (e ▸ vs))
    have pt : p = t := (one pz).resolve_left (fun e => G.separate b.flip (e ▸ wp))
      |>.resolve_left (fun e => G.separate c.flip (e ▸ wp)) |>.resolve_left (G.mate_ne wp).symm
    subst s p
    obtain ⟨r,tr,rz⟩ := opposite_on ut.flip tz uz
    have ru : r ≠ u := fun h => rz (h ▸ uz)
    have rv : r ≠ v := fun h => rz (h ▸ vz)
    have rw' : r ≠ w := fun h => rz (h ▸ wz)
    have sub : ({r,u,v,w} : Finset _) ⊆ mates t := by simp [Finset.insert_subset_iff,tr,ut.flip,vs.flip,wp.flip]
    have cnt := Finset.card_le_card sub
    simp only [Finset.card_insert_of_notMem,Finset.mem_insert,Finset.mem_singleton,
      ru,rv,rw',a.1,b.1,c.1,or_self,not_false_eq_true,Finset.card_singleton] at cnt
    have e := G.capacity t
    rw [G.two] at e
    omega
  have conn {i j : Vertex x y} (m : Masked i j) (ne : i ≠ j) : Close i j :=
    (G.split ne m).resolve_right (no i j)
  apply G.no_tiny
  intro i
  obtain ⟨f,g,hf,hg,e,h⟩ := edge_transitive G.maj u i
  have mv {r t : Vertex x y} (k : Close r t) : Close (f r) (f t) :=
    ⟨hf.ne k.1,share_map _ _ hg h k.2⟩
  rw [← e]
  refine ⟨{f u,f v,f w},Finset.card_le_three,by simp,?_⟩
  intro j hj k hk
  by_cases ne : j = k
  · rwa [← ne]
  have edge := mem_near.mpr (conn hk ne)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · rw [G.near_pair (mv a) (mv b) (mv c).1] at edge
    exact Finset.mem_insert_of_mem edge
  · rw [G.near_pair (mv a.flip) (mv c) (mv b).1] at edge
    simp only [Finset.mem_insert,Finset.mem_singleton] at edge ⊢
    tauto
  · rw [G.near_pair (mv b.flip) (mv c.flip) (mv a).1] at edge
    simp only [Finset.mem_insert,Finset.mem_singleton] at edge ⊢
    tauto

theorem six (i : Vertex x y) : (links (nb i)).card = 6 := by rw [G.inside,G.two]

end TwoNear
end MoufangAssoc.Research
