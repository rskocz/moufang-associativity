import TwoExits
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y}

noncomputable def star5 (i : Vertex x y) := insert i (rim Tight i)
@[simp] theorem mem_star5 : j ∈ star5 i ↔ j = i ∨ Tight i j := by simp [star5]
theorem star5_size (i : Vertex x y) : (star5 i).card = (rim Tight i).card + 1 := by
  apply Finset.card_insert_of_notMem
  exact fun h => (mem_rim.mp h).1 rfl

namespace Pent
variable (G : Pent x y)
include G

theorem inside_three (r : PairMove x y) (sub : r.f.support ⊆ nb i)
    (ac : a ≠ c) (bd : b ≠ d) (ee : exits Tight i = {(a,d),(c,b)})
    (two : (rim Tight i).card = 2) (m : u ∈ r.f.support) :
    star5 u = ((nb i).erase a).erase c := by
  have ad : (a,d) ∈ exits Tight i := by simp [ee]
  have cb : (c,b) ∈ exits Tight i := by simp [ee]
  obtain ⟨ha,hd,had⟩ := mem_exits.mp ad
  obtain ⟨hc,hb,hcb⟩ := mem_exits.mp cb
  have moved (t : Vertex x y) (e : t ∈ r.f.support) :
      ∀ z, Tight t z → z ∈ nb i := by
    intro z ht
    by_contra hz
    have h : Tight (r.f t) z := by
      have k := (tight_respected r t z).mpr ht
      rwa [Perm.notMem_support.mp (mt (@sub z) hz)] at k
    have k := sub (Perm.apply_mem_support.mpr e)
    have l : (t,z) ∈ exits Tight i := mem_exits.mpr ⟨sub e,hz,ht⟩
    have q : (r.f t,z) ∈ exits Tight i := mem_exits.mpr ⟨k,hz,h⟩
    simp only [ee,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at l q
    have := Perm.mem_support.mp e
    grind
  have avoid {v z : Vertex x y} (e : Tight v z) (hz : z ∉ nb i) : v ∉ star5 u := by
    have fixed : r.f v = v := Perm.notMem_support.mp fun l => hz (moved v l z e)
    intro l
    rcases mem_star5.mp l with eq|l
    · exact hz (moved u m z (eq ▸ e))
    have more : Tight (r.f u) v := by
      have e' := (tight_respected r _ _).mpr l; rwa [fixed] at e'
    have triple : ({u,r.f u,z} : Finset _) ⊆ rim Tight v := by
      intro t ht; rw [mem_rim]; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      have := l.flip; have := more.flip
      grind
    have ue := Perm.mem_support.mp m
    have ze : u ≠ z := fun h => hz (h ▸ sub m)
    have we : r.f u ≠ z := fun h => hz (h ▸ sub (Perm.apply_mem_support.mpr m))
    have le := Finset.card_le_card triple
    rw [rim_uniform G.maj tight_respected v i,two] at le
    simp [ze,we,Ne.symm ue] at le
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    refine Finset.mem_erase.mpr ⟨fun e => avoid hcb hb (e ▸ ht),Finset.mem_erase.mpr
      ⟨fun e => avoid had hd (e ▸ ht),?_⟩⟩
    rcases mem_star5.mp ht with rfl|h
    · exact sub m
    · exact moved u m _ h
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ac.symm,hc⟩),
      Finset.card_erase_of_mem ha,G.deg,star5_size,rim_uniform G.maj tight_respected u i,two]

theorem clique (p : Tight i j) (q : Tight i k) (ne : j ≠ k) : Tight j k := by
  by_contra far
  obtain ⟨a,b,l⟩ := G.trade p
  obtain ⟨c,d,t⟩ := G.trade q
  obtain ⟨ac,bd,ee,two⟩ := G.two_exits p q ne far l t
  obtain ⟨s,hs,ss⟩ := G.local_move
  obtain ⟨r,sub,_,u,m⟩ := G.at_row i s ss hs
  have eq := (G.inside_three r sub ac bd ee two m).trans
    (G.inside_three r sub ac bd ee two (Perm.apply_mem_support.mpr m)).symm
  have v : r.f u ∈ star5 u := by rw [eq]; simp
  have e := (mem_star5.mp v).resolve_left (Perm.mem_support.mp m)
  have size : (rim Tight u).card = 2 := (rim_uniform G.maj tight_respected u i).trans two
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < ((rim Tight u).erase (r.f u)).card by
    rw [Finset.card_erase_of_mem (mem_rim.mpr e),size]; decide)
  obtain ⟨ne',hw⟩ := Finset.mem_erase.mp hw
  have ew := mem_rim.mp hw
  have h : w ∈ star5 (r.f u) := by rw [← eq]; exact mem_star5.mpr (Or.inr ew)
  exact G.triangle_free p q ne far two e ew ((mem_star5.mp h).resolve_left ne')
end Pent
end MoufangAssoc.Research
