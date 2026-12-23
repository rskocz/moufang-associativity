import RouteBTable

/-! # The symmetric graph of failure classes

The two coordinates transform by different permutations. All counts below
work for arbitrary degree, under just a strict majority of successes.
-/
namespace MoufangAssoc.Research
open scoped Classical

variable {Q : Type*} [MoufangLoop Q] {x y : Q}

def Vertex (x y : Q) := ↥(Set.range (row x y))

def cls (x y a : Q) : Vertex x y := ⟨row x y a,a,rfl⟩

theorem cls_eq {a b : Q} : cls x y a = cls x y b ↔ row x y a = row x y b :=
  Subtype.ext_iff

noncomputable def rep (U : Vertex x y) : Q := Classical.choose U.property

@[simp] theorem cls_rep (U : Vertex x y) : cls x y (rep U) = U :=
  Subtype.ext (Classical.choose_spec U.property)

theorem cls_onto (x y : Q) : Function.Surjective (cls x y) :=
  fun U => ⟨rep U,cls_rep _⟩

def Edge (U V : Vertex x y) : Prop := ¬ Assoc x y (rep U * (rep V)⁻¹)

theorem edge_swap (U V : Vertex x y) : Edge U V ↔ Edge V U := by
  have flip (a b : Q) (h : Assoc x y (a*b⁻¹)) : Assoc x y (b*a⁻¹) := by
    simpa only [mul_inv_rev,inv_inv] using assoc_inv_right h
  exact ⟨fun h g => h (flip _ _ g),fun h g => h (flip _ _ g)⟩

@[simp] theorem edge_cls (a b : Q) : Edge (cls x y a) (cls x y b) ↔ ¬ Assoc x y (a*b⁻¹) := by
  have first (u v : Q) : Assoc x y (rep (cls x y u) * v⁻¹) ↔ Assoc x y (u*v⁻¹) :=
    Set.ext_iff.mp (cls_eq.mp (cls_rep (cls x y u))) _
  have flip (u v : Q) : Assoc x y (u*v⁻¹) ↔ Assoc x y (v*u⁻¹) := by
    constructor <;> intro h <;> simpa only [mul_inv_rev,inv_inv] using assoc_inv_right h
  unfold Edge
  rw [first,flip a,first,flip b]

noncomputable def shift (x y s : Q) (U : Vertex x y) := cls x y (s*rep U)

theorem shift_cls {s : Q} (hs : Assoc x y s) (u : Q) :
    shift x y s (cls x y u) = cls x y (s*u) :=
  cls_eq.mpr ((row_left hs _ _).mpr (cls_eq.mp (cls_rep _)))

theorem shift_inj {s : Q} (hs : Assoc x y s) : Function.Injective (shift x y s) := by
  intro U V he
  rw [← cls_rep U,← cls_rep V]
  exact cls_eq.mpr ((row_left hs _ _).mp (cls_eq.mp he))

theorem edge_shift {s : Q} (hs : Assoc x y s) (U V : Vertex x y) :
    Edge (shift x y s U) (shift x y s⁻¹ V) ↔ Edge U V := by
  unfold shift
  rw [edge_cls,mul_inv_rev,inv_inv,MoufangLoop.moufang,assoc_sandwich_iff hs]
  rfl

variable [Fintype Q]

noncomputable instance vertexFinite (x y : Q) : Fintype (Vertex x y) :=
  Fintype.ofSurjective _ (cls_onto x y)

noncomputable def nb (U : Vertex x y) : Finset (Vertex x y) := Finset.univ.filter (Edge U)

@[simp] theorem mem_nb (U V : Vertex x y) : V ∈ nb U ↔ Edge U V := by simp [nb]

theorem nb_inj : Function.Injective (nb (x := x) (y := y)) := by
  intro U V he
  obtain ⟨a,rfl⟩ := cls_onto _ _ U
  obtain ⟨b,rfl⟩ := cls_onto _ _ V
  apply cls_eq.mpr
  ext z
  have h : cls x y z⁻¹ ∈ nb (cls x y a) ↔ cls x y z⁻¹ ∈ nb (cls x y b) := by rw [he]
  change Assoc x y (a*z) ↔ Assoc x y (b*z)
  simpa only [mem_nb,edge_cls,inv_inv,not_iff_not] using h

theorem pulled_card (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (D : Finset (Vertex x y)) :
    cardSet {u : Q | cls x y u ∈ D} = cardSet (fixedSetStabilizer x y) * D.card := by
  let V := Finset.univ.filter (fun u => cls x y u ∈ D)
  have he : V.image (cls x y) = D := by
    ext U
    exact ⟨fun h => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2,
      fun h => Finset.mem_image.mpr ⟨rep U,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rwa [cls_rep]⟩,cls_rep _⟩⟩
  rw [cardSet_eq_card_filter]
  change V.card = _
  rw [Finset.card_eq_sum_card_image (cls x y) V,he]
  have each (U : Vertex x y) (h : U ∈ D) :
      (V.filter (fun t => cls x y t = U)).card = cardSet (fixedSetStabilizer x y) := by
    obtain ⟨a,rfl⟩ := cls_onto _ _ U
    rw [← row_card hm a,cardSet_eq_card_filter]
    congr 1
    ext t
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,← cls_eq]
    exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  rw [Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem vertices_card (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) :
    Fintype.card Q = cardSet (fixedSetStabilizer x y) * Fintype.card (Vertex x y) := by
  simpa [cardSet_eq_card_filter] using pulled_card hm Finset.univ

theorem degree_card (hm : Fintype.card Q < 2 * cardSet (S_xy x y)) (U : Vertex x y) :
    cardSet (S_xy x y)ᶜ = cardSet (fixedSetStabilizer x y) * (nb U).card := by
  obtain ⟨a,rfl⟩ := cls_onto _ _ U
  rw [← pulled_card hm,cardSet_eq_card_filter,cardSet_eq_card_filter]
  symm
  exact Finset.card_equiv (L a * inversionPerm Q) (by intro t; simp [S_xy,inversionPerm])

theorem edge_transitive (hm : Fintype.card Q < 2 * cardSet (S_xy x y))
    (U V : Vertex x y) :
    ∃ f g : Vertex x y → Vertex x y, Function.Injective f ∧ Function.Injective g ∧
      f U = V ∧ ∀ a b, Edge a b → Edge (f a) (g b) := by
  obtain ⟨a,rfl⟩ := cls_onto _ _ U
  obtain ⟨b,rfl⟩ := cls_onto _ _ V
  obtain ⟨s,t,hs,ht,rfl⟩ := exists_mul_associating hm a
  obtain ⟨p,q,hp,hq,rfl⟩ := exists_mul_associating hm b
  have si := assoc_inv_right hs
  have ti := assoc_inv_right ht
  refine ⟨shift x y p ∘ shift x y q ∘ shift x y t⁻¹ ∘ shift x y s⁻¹,
    shift x y p⁻¹ ∘ shift x y q⁻¹ ∘ shift x y t⁻¹⁻¹ ∘ shift x y s⁻¹⁻¹,
    (shift_inj hp).comp ((shift_inj hq).comp ((shift_inj ti).comp (shift_inj si))),
    (shift_inj (assoc_inv_right hp)).comp ((shift_inj (assoc_inv_right hq)).comp
      ((shift_inj (assoc_inv_right ti)).comp (shift_inj (assoc_inv_right si)))),?_,?_⟩
  · simp only [Function.comp_apply,shift_cls si,MoufangLoop.inv_mul_cancel_left,shift_cls ti,
      inv_mul_self,shift_cls hq,MoufangLoop.mul_one,shift_cls hp]
  · intro i j h
    exact (edge_shift hp _ _).mpr ((edge_shift hq _ _).mpr
      ((edge_shift ti _ _).mpr ((edge_shift si _ _).mpr h)))

end MoufangAssoc.Research
