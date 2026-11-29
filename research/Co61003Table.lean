import PEqualNP.Co61003Cone

namespace Co61003Cone

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem row_class : ∀ a b : Fin 5, (∀ col, table a col = table b col) ↔
    a = b ∨ (3 ≤ a.val ∧ 3 ≤ b.val) := by decide

theorem column_class : ∀ a b : Fin 5, (∀ row, table row a = table row b) ↔
    a = b ∨ (a.val ≤ 1 ∧ b.val ≤ 1) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) := by decide

theorem mixed_rows : ∀ a : Fin 5, ∃ b low high : Fin 5,
    table a low = true ∧ table b low = false ∧
    table a high = false ∧ table b high = true := by decide

theorem mixed_columns : ∀ a b : Fin 5, (¬ ∀ row, table row a = table row b) →
    ∃ low high : Fin 5, table low a = true ∧ table low b = false ∧
      table high a = false ∧ table high b = true := by decide

theorem raw_insufficient : ∀ w : Fin 10, ∃ u v : Fin 5,
    (Promise.repRow 5 u v).testBit w.val ≠ table u v := by decide

theorem row_mem (a b : Fin 5) : Promise.repRow 5 a b ∈ rows := by
  unfold rows Promise.repRows
  exact List.mem_flatMap.mpr ⟨a, by simp, List.mem_map.mpr ⟨b, by simp, rfl⟩⟩

theorem output_active (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) : ¬ M.pad 10 6 := by
  intro endPad
  have allPads (j : ℕ) (hj : j < 7) : M.pad 10 j :=
    pad_prefix M form 6 (by decide) endPad j (by omega)
  have prove_eq (a b : Fin 5) :
      M.sv 10 7 M.so (Promise.repRow 5 a b) = table a b := by
    exact (valid.out_eq _ (row_mem a b)).trans (Promise.gMask_row (n := 5) (m := 5) 7573372 a b)
  by_cases raw : M.so < 10
  · obtain ⟨a, b, h⟩ := raw_insufficient ⟨M.so, raw⟩
    exact h (by simpa [Model.sv, raw] using prove_eq a b)
  · by_cases gate : M.so < 17
    · have falseRow : table (0 : Fin 5) 0 = false := by decide
      have v := prove_eq 0 0
      have gateOp : M.op (M.so - 10) = 2 := (allPads _ (by omega)).1
      rw [Model.sv, if_neg raw, if_pos (by omega),
        valid.w_eq _ (by omega) _ (row_mem 0 0)] at v
      simpa [gfun, gateOp, falseRow] using v
    · have trueRow : table (0 : Fin 5) 2 = true := by decide
      have v := prove_eq 0 2
      simpa [Model.sv, raw, gate, trueRow] using v

theorem output_value (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (a b : Fin 5) :
    observed M 16 (Promise.repRow 5 a b) = table a b := by
  have out : M.so = 16 := (form.out (by decide)).resolve_right (output_active M valid form)
  have h := (valid.out_eq _ (row_mem a b)).trans (Promise.gMask_row (n := 5) (m := 5) 7573372 a b)
  simpa [out, Model.sv, observed] using h

#print axioms row_class
#print axioms mixed_columns
#print axioms output_value
end Co61003Cone
