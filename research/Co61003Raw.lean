import PEqualNP.Co61003Table

namespace Co61003Cone

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem absent_rows (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M)
    (a b : Fin 5) (ha : a.val ∉ raws M) (hb : b.val ∉ raws M) (v : Fin 5) :
    table a v = table b v := by
  rw [← output_value M valid form a v, ← output_value M valid form b v]
  apply agrees_on_wires M valid form (row_mem a v) (row_mem b v) _ 16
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
  apply agrees_on_wires M valid form (row_mem u a) (row_mem u b) _ 16
  · intro w hw
    have aa : w ≠ 5 + a.val := fun e => ha (e ▸ hw)
    have bb : w ≠ 5 + b.val := fun e => hb (e ▸ hw)
    rw [Promise.repRow_testBit u.isLt, Promise.repRow_testBit u.isLt]
    simp [aa, bb]
  · exact Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩

#print axioms absent_rows
#print axioms absent_columns
end Co61003Cone
