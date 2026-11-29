import PEqualNP.Co61155Cut

namespace Co61155Join

open Co61155Model Co61155Cut Finset

theorem filled_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W : Finset α) (U : Finset β) (sub : ∀ z ∈ W, key z ∈ U)
    (unit : ∀ i ∈ U, (W.filter (fun z => key z = i)).card = 1) : W.image key = U := by
  ext i
  constructor
  · intro present
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp present
    exact sub z hz
  · intro hi
    obtain ⟨z,eq⟩ := Finset.card_eq_one.mp (unit i hi)
    have hz : z ∈ W.filter (fun x => key x = i) := eq.symm ▸ Finset.mem_singleton_self z
    exact Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

private theorem merge_lines {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (key : α → β) (I E : Finset α) (U : Finset β)
    (inI : ∀ z ∈ I, key z ∈ U) (inE : ∀ z ∈ E, key z ∉ U)
    (i1 : ∀ i ∈ U, (I.filter (fun z => key z = i)).card = 1)
    (e1 : ∀ i ∉ U, (E.filter (fun z => key z = i)).card = 1) (i : β) :
    ((I ∪ E).filter (fun z => key z = i)).card = 1 := by
  by_cases hi : i ∈ U
  · have eq : (I ∪ E).filter (fun z => key z = i) = I.filter (fun z => key z = i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hz,eq⟩
        exact ⟨hz.resolve_right (fun he => inE z he (eq.symm ▸ hi)),eq⟩
      · exact fun ⟨hz,eq⟩ => ⟨Or.inl hz,eq⟩
    rw [eq, i1 i hi]
  · have eq : (I ∪ E).filter (fun z => key z = i) = E.filter (fun z => key z = i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hz,eq⟩
        exact ⟨hz.resolve_left (fun hI => hi (eq ▸ inI z hI)),eq⟩
      · exact fun ⟨hz,eq⟩ => ⟨Or.inr hz,eq⟩
    rw [eq, e1 i hi]

theorem join {n : ℕ} (X Y I E : Board n) (A B U V : Shore n)
    (uA : U ⊆ A) (vB : V ⊆ B)
    (inner : I ∈ pieces X U V)
    (outer : E ∈ pieces (Y \ (A ×ˢ B)) (complSet U) (complSet V)) :
    I ∪ E ∈ pieces (entries X Y A B) Finset.univ Finset.univ ∧
    (I ∪ E) ∩ (A ×ˢ B) = I ∧ (I ∪ E) \ (A ×ˢ B) = E ∧
    keys (I ∪ E) A B = (U,V) := by
  classical
  obtain ⟨ig,ix,ir,ic⟩ := (mem_pieces _ _ _ _).mp inner
  obtain ⟨eg,ey,er,ec⟩ := (mem_pieces _ _ _ _).mp outer
  have ui (z : Fin n × Fin n) (hz : z ∈ I) : z.1 ∈ U := (Finset.mem_product.mp (ig hz)).1
  have vi (z : Fin n × Fin n) (hz : z ∈ I) : z.2 ∈ V := (Finset.mem_product.mp (ig hz)).2
  have ue (z : Fin n × Fin n) (hz : z ∈ E) : z.1 ∉ U :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (eg hz)).1).2
  have ve (z : Fin n × Fin n) (hz : z ∈ E) : z.2 ∉ V :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (eg hz)).2).2
  have boxI (z : Fin n × Fin n) (hz : z ∈ I) : z ∈ A ×ˢ B :=
    Finset.mem_product.mpr ⟨uA (ui z hz),vB (vi z hz)⟩
  have notE (z : Fin n × Fin n) (hz : z ∈ E) : z ∉ A ×ˢ B := (Finset.mem_sdiff.mp (ey hz)).2
  have whole : I ∪ E ∈ pieces (entries X Y A B) Finset.univ Finset.univ := by
    apply (mem_pieces _ _ _ _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro z _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ix hz,boxI z hz⟩)
      · exact Finset.mem_union_right _ (ey hz)
    · intro i _
      exact merge_lines Prod.fst I E U ui ue ir
        (fun j h => er j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)) i
    · intro i _
      exact merge_lines Prod.snd I E V vi ve ic
        (fun j h => ec j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)) i
  have cutI : (I ∪ E) ∩ (A ×ˢ B) = I := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h,hbox⟩
      exact h.resolve_right (fun he => notE z he hbox)
    · exact fun hi => ⟨Or.inl hi,boxI z hi⟩
  have cutE : (I ∪ E) \ (A ×ˢ B) = E := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h,hbox⟩
      exact h.resolve_left (fun hi => hbox (boxI z hi))
    · exact fun he => ⟨Or.inr he,notE z he⟩
  refine ⟨whole,cutI,cutE,?_⟩
  change (((I ∪ E) ∩ (A ×ˢ B)).image Prod.fst,((I ∪ E) ∩ (A ×ˢ B)).image Prod.snd) = (U,V)
  rw [cutI, filled_image Prod.fst I U ui ir, filled_image Prod.snd I V vi ic]

end Co61155Join
