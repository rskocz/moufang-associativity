import QuarticCut

/-! # Every remaining mask is a sum of two rows over the binary field -/
namespace MoufangAssoc.Research.Quartic
open scoped Classical
variable {Q : Type*} [MoufangLoop Q] [Fintype Q] {x y : Q} (G : Quartic x y)
variable {u v w z : Vertex x y}
include G

theorem mask_line (ne : u ≠ v) (h : Masked u v) : Mate u v := by
  rcases G.split ne h with c|m
  · have pos : 0 < (nearSet u).card := Finset.card_pos.mpr ⟨v,mem_near.mpr c⟩
    have two := (G.alternatives u).resolve_left pos.ne'
    have T : TwoNear x y := ⟨G,fun i => (G.uniform i u).trans two⟩
    exact False.elim (T.no_thin c h)
  · exact m

theorem many (i : Vertex x y) : 2 < (mates i).card := by
  by_contra! small
  have only {a b c d : Vertex x y} (p : Line a b c) (k : Mate a d) : d = b ∨ d = c := by
    have bc := G.mate_ne p.swap.turn.mate
    have sub : ({b,c} : Finset _) ⊆ mates a := by
      simp [Finset.insert_subset_iff,p.mate,p.turn.mate]
    have eq := Finset.eq_of_subset_of_card_le sub (by
      simpa [bc] using (G.mates_uniform a i).trans small)
    have h := mem_mates.mpr k
    rwa [← eq,Finset.mem_insert,Finset.mem_singleton] at h
  apply G.no_tiny
  intro a
  refine ⟨insert a (mates a),Finset.card_insert_le _ _ |>.trans
    (Nat.add_le_add_right ((G.mates_uniform a i).trans small) 1),by simp,?_⟩
  intro j hj k hk
  by_cases e : j = k
  · rwa [← e]
  have m := G.mask_line e hk
  rw [Finset.mem_insert,mem_mates] at hj ⊢
  rcases hj with rfl|⟨w,h⟩
  · exact Or.inr m
  rcases only h.swap m with ka|kw
  · exact .inl ka
  · rw [kw]; exact .inr h.turn.mate

theorem second_line (p : Line u v w) :
    ∃ a b, Line u a b ∧ a ≠ v ∧ a ≠ w ∧ b ≠ v ∧ b ≠ w := by
  obtain ⟨a,ha,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v,w} : Finset _).card < (mates u).card from Finset.card_le_two.trans_lt (G.many u))
  obtain ⟨b,h⟩ := mem_mates.mp ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
  refine ⟨a,b,h,ne.1,ne.2,?_,?_⟩
  · intro e; subst b; exact ne.2 (h.turn.unique p)
  · intro e; subst b; exact ne.1 (h.turn.unique p.turn)

theorem line_through (i : Vertex x y) : ∃ a b, Line i a b := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 2) (G.many i))
  exact ⟨a,mem_mates.mp ha⟩

theorem no_close (i : Vertex x y) : (nearSet i).card = 0 := by
  obtain ⟨a,b,h⟩ := G.line_through i
  obtain ⟨c,d,k,ca,cb,da,db⟩ := G.second_line h
  have ab := G.mate_ne h.swap.turn.mate
  have cd := G.mate_ne k.swap.turn.mate
  have sub : ({c,d,a,b} : Finset _) ⊆ mates i := by
    simp [Finset.insert_subset_iff,h.mate,h.turn.mate,k.mate,k.turn.mate]
  have e := Finset.card_le_card sub
  simp [ca,cb,da,db,ab,cd] at e
  have := G.capacity i
  have := G.alternatives i
  omega

theorem touch_two (h : Edge u z) :
    ∃ a b, a ≠ b ∧ Mate u a ∧ Edge a z ∧ Mate u b ∧ Edge b z := by
  obtain ⟨a,b,p⟩ := G.line_through u
  obtain ⟨c,d,q,ca,cb,da,db⟩ := G.second_line p
  have pick {i j : Vertex x y} (s : Line u i j) :
      ∃ t, (t = i ∨ t = j) ∧ Mate u t ∧ Edge t z := by
    by_cases e : Edge i z
    · exact ⟨i,Or.inl rfl,s.mate,e⟩
    · exact ⟨j,Or.inr rfl,s.turn.mate,(s z).mpr (fun k => e (k.mp h))⟩
  obtain ⟨v,hv,mv,ev⟩ := pick p
  obtain ⟨w,hw,mw,ew⟩ := pick q
  exact ⟨v,w,by grind,mv,ev,mw,ew⟩

theorem no_triple {a b : Vertex x y} (ab : a ≠ b) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ua : Edge u a) (ub : Edge u b) (va : Edge v a) (vb : Edge v b)
    (wa : Edge w a) (wb : Edge w b) : False := by
  have sub : ({u,v,w} : Finset _) ⊆ nb a ∩ nb b := by
    simp [Finset.insert_subset_iff,edge_rev ua,edge_rev ub,edge_rev va,edge_rev vb,
      edge_rev wa,edge_rev wb]
  have cnt := Finset.card_le_card sub
  simp [uv,uw,vw] at cnt
  have pos := Finset.card_pos.mpr (show (nearSet a).Nonempty from
    ⟨b,mem_near.mpr ⟨ab,cnt⟩⟩)
  rw [G.no_close] at pos
  omega

end MoufangAssoc.Research.Quartic
