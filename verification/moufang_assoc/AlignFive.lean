import MarkFive
namespace MoufangAssoc.Research
open scoped Classical
open Equiv
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q}
variable {u v w z : Vertex x y}

variable {i j k a b c d : Vertex x y} {s : Bool}

theorem PairMove.closed_two (p : PairMove x y) (two : ∀ z : Vertex x y, (star5 z).card = 2)
    (m : i ∈ p.f.support) (e : Tight i j) : j ∈ p.f.support := by
  by_contra h
  have k := Perm.notMem_support.mp h
  have t := (tight_respected p i j).mpr e
  rw [k] at t
  have eq : star5 j = {j,i} := by
    have sz := two j
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rw [mem_star5]; have := e.flip; grind
    · simp [sz,e.1.symm]
  have u : p.f i ∈ star5 j := mem_star5.mpr (Or.inr t.flip)
  rw [eq,Finset.mem_insert,Finset.mem_singleton] at u
  exact Perm.mem_support.mp m (u.resolve_left t.1)

namespace Mark
variable (M : Mark x y s)

theorem closed_mark (two : ∀ z : Vertex x y, (star5 z).card = 2) (p : PairMove x y)
    (m : i ∈ p.f.support) (e : Tight (M.pt i) (M.pt j)) : j ∈ p.f.support := by
  have mapped (z) : z ∈ p.f.support ↔ M.pt z ∈ p.g.support := by
    rw [Perm.mem_support,Perm.mem_support,← M.act,M.pt.injective.ne_iff]
  exact (mapped j).mpr (p.dual.closed_two two ((mapped i).mp m) e)

theorem support_core (t : s = true) (two : ∀ z : Vertex x y, (star5 z).card = 2)
    (e : Tight (M.pt i) (M.pt j)) (far : ¬Tight i j) (k : Vertex x y) :
    ∃ p : PairMove x y, p.f.support = M.core k := by
  obtain ⟨r,hr,sr⟩ := M.local_move
  obtain ⟨p,sub,_,a,ma⟩ := M.at_row k r sr hr
  have inside (z : Vertex x y) (mz : z ∈ p.f.support) : star5 z ⊆ p.f.support := by
    intro u hu
    rcases mem_star5.mp hu with rfl|h
    · exact mz
    · exact p.closed_two two mz h
  have sc : p.f.support ⊆ M.core k := by
    intro z mz
    rw [core,ite_eq_left t,Finset.mem_erase]
    refine ⟨?_,sub mz⟩
    obtain ⟨u,v,h⟩ := M.boundary k
    have eq := M.pin _ _ _ h
    rw [ite_eq_left t] at eq
    intro q
    have hv : v ∈ star5 z := by
      rw [q,← eq]; exact mem_star5.mpr (Or.inr (mem_exits.mp h).2.2)
    exact (mem_exits.mp h).2.1 (sub (inside z mz hv))
  obtain ⟨f,hf⟩ := PrimeGraph.pair_move M.maj i a
  let q : PairMove x y := f
  change q.f i = a at hf
  have mapped : Tight (M.pt a) (M.pt (q.f j)) := by
    rw [← hf,M.act,M.act]; exact (tight_respected q.dual _ _).mpr e
  have other := M.closed_mark two p ma mapped
  have dis : Disjoint (star5 a) (star5 (q.f j)) := by
    rw [Finset.disjoint_left]
    intro z hz h'
    have h := M.star_step hz (star_symm h')
    rw [← hf,mem_star5] at h
    rcases h with h|h
    · exact e.1 (congrArg M.pt (q.f.injective h.symm))
    exact far ((tight_respected q _ _).mp h)
  have le := Finset.card_le_card (Finset.union_subset (inside a ma) (inside _ other))
  rw [Finset.card_union_of_disjoint dis,two,two] at le
  exact ⟨p,Finset.eq_of_subset_of_card_le sc (by rw [M.core_size,ite_eq_left t]; exact le)⟩

theorem alignment (two : (star5 i).card = 2) (e : Tight (M.pt i) (M.pt j)) : Tight i j := by
  have sz (z : Vertex x y) := (M.size_eq z i).trans two
  have t : s = true := by
    by_contra h
    have := M.many (by simpa using h) i
    omega
  by_contra far
  have sub : nb i \ nb j ⊆ {M.pt.symm i} := by
    intro z hz
    obtain ⟨l,r⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨p,hp⟩ := M.support_core t sz e far z
    rw [Finset.mem_singleton,M.pt.eq_symm_apply]
    by_contra n
    have m : i ∈ p.f.support := by rw [hp,M.ordinary (Ne.symm n)]; exact nb_swap.mp l
    have m' := M.closed_mark sz p m e
    rw [hp,core,ite_eq_left t] at m'
    exact r (nb_swap.mp (Finset.mem_erase.mp m').2)
  have le := Finset.card_le_card sub
  rw [Finset.card_singleton] at le
  have ne : i ≠ j := fun h => e.1 (congrArg M.pt h)
  have b := M.common_le ne
  have a := Finset.card_sdiff_add_card_inter (nb i) (nb j)
  rw [M.deg] at a
  exact far ⟨ne,by omega⟩
end Mark
end MoufangAssoc.Research
