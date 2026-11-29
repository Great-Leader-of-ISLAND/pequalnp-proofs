import PEqualNP.Co61003Table

namespace Co61003Cone

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem absent_rows (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M)
    (a b : Fin 5) (ha : a.val ∉ raws M) (hb : b.val ∉ raws M) (v : Fin 5) :
    table a v = table b v := by
  rw [← output_value M valid form a v, ← output_value M valid form b v]
  refine agrees_on_wires M valid form (row_mem a v) (row_mem b v) ?_ 16 ?_
  · intro w hw
    have aa : w ≠ a.val := fun e => ha (e ▸ hw)
    have bb : w ≠ b.val := fun e => hb (e ▸ hw)
    rw [Promise.repRow_testBit a.isLt, Promise.repRow_testBit b.isLt]
    simp [aa, bb]
  · exact Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩

theorem absent_columns (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M)
    (a b : Fin 5) (ha : 5 + a.val ∉ raws M) (hb : 5 + b.val ∉ raws M) (u : Fin 5) :
    table u a = table u b := by
  rw [← output_value M valid form u a, ← output_value M valid form u b]
  refine agrees_on_wires M valid form (row_mem u a) (row_mem u b) ?_ 16 ?_
  · intro w hw
    have aa : w ≠ 5 + a.val := fun e => ha (e ▸ hw)
    have bb : w ≠ 5 + b.val := fun e => hb (e ▸ hw)
    rw [Promise.repRow_testBit u.isLt, Promise.repRow_testBit u.isLt]
    simp [aa, bb]
  · exact Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩

def leftUsed (M : Model) : Finset (Fin 5) := Finset.univ.filter fun v => v.val ∈ raws M
def rightUsed (M : Model) : Finset (Fin 5) := Finset.univ.filter fun v => 5 + v.val ∈ raws M

private theorem left_profile_count : ∀ S : Finset (Fin 5),
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table a c = table b c) →
    3 ≤ S.card := by decide

private theorem right_profile_count : ∀ S : Finset (Fin 5),
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table c a = table c b) →
    3 ≤ S.card := by decide

theorem each_shore (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M) :
    3 ≤ (leftUsed M).card ∧ 3 ≤ (rightUsed M).card := by
  constructor
  · apply left_profile_count
    intro a b ha hb c
    exact absent_rows M valid form a b (by simpa [leftUsed] using ha) (by simpa [leftUsed] using hb) c
  · apply right_profile_count
    intro a b ha hb c
    exact absent_columns M valid form a b (by simpa [rightUsed] using ha) (by simpa [rightUsed] using hb) c

theorem raw_count (M : Model) : (raws M).card = (leftUsed M).card + (rightUsed M).card := by
  have split : raws M = (leftUsed M).image (fun x => x.val) ∪
      (rightUsed M).image (fun x => 5 + x.val) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro use
      have high := (Finset.mem_filter.mp use).2
      by_cases low : w < 5
      · exact Or.inl ⟨⟨w, low⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, use⟩, rfl⟩
      · have eq : 5 + (w - 5) = w := by omega
        exact Or.inr ⟨⟨w - 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ use⟩, eq⟩
    · rintro (⟨v, use, rfl⟩ | ⟨v, use, rfl⟩)
      · exact (Finset.mem_filter.mp use).2
      · exact (Finset.mem_filter.mp use).2
  have disjoint : Disjoint ((leftUsed M).image fun x => x.val)
      ((rightUsed M).image fun x => 5 + x.val) := by
    apply Finset.disjoint_left.mpr
    intro w a b
    obtain ⟨u, _, eq₁⟩ := Finset.mem_image.mp a
    obtain ⟨v, _, eq₂⟩ := Finset.mem_image.mp b
    have := u.isLt
    omega
  rw [split, Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ Fin.val_injective]
  rw [Finset.card_image_of_injective _ (fun (x y : Fin 5) h => Fin.ext (by
    change 5 + x.val = 5 + y.val at h
    omega))]

theorem raw_lower (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M) :
    6 ≤ (raws M).card := by
  rw [raw_count]
  have := each_shore M valid form
  omega

#print axioms raw_lower
#print axioms absent_rows
#print axioms absent_columns
end Co61003Cone
