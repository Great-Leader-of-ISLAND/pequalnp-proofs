import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61318
-- A program of 7 gates found by exact SAT search (side5.py); the table is checked on all 25 cells.

abbrev Cell := Fin 5 × Fin 5
abbrev G := Set Cell × Set Cell × Bool

abbrev F (A : Set (Set Cell)) (g : G) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

abbrev base : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

theorem keep (l : List G) : ∀ (A : Set (Set Cell)) (x : Set Cell), x ∈ A → x ∈ l.foldl F A := by
  induction l with
  | nil => intro A x h; exact h
  | cons g l ih => intro A x h; exact ih (F A g) x (Or.inl h)

theorem lift (l m : List G) (A : Set (Set Cell)) (x : Set Cell) (h : x ∈ l.foldl F A) :
    x ∈ (l ++ m).foldl F A := by
  rw [List.foldl_append]; exact keep m _ x h

theorem gate_and (l : List G) (A : Set (Set Cell)) (X Y : Set Cell)
    (h1 : X ∈ l.foldl F A) (h2 : Y ∈ l.foldl F A) : X ∩ Y ∈ (l ++ [(X, Y, true)]).foldl F A := by
  rw [List.foldl_append]; exact Or.inr ⟨h1, h2, rfl⟩

theorem gate_or (l : List G) (A : Set (Set Cell)) (X Y : Set Cell)
    (h1 : X ∈ l.foldl F A) (h2 : Y ∈ l.foldl F A) : X ∪ Y ∈ (l ++ [(X, Y, false)]).foldl F A := by
  rw [List.foldl_append]; exact Or.inr ⟨h1, h2, rfl⟩

abbrev C7 : Set Cell := {p | p.2 ∈ ({i : Fin 5 | i.val ∈ ([0, 1, 2] : List ℕ)} : Set (Fin 5))}
abbrev C10 : Set Cell := {p | p.2 ∈ ({i : Fin 5 | i.val ∈ ([1, 3] : List ℕ)} : Set (Fin 5))}
abbrev C17 : Set Cell := {p | p.2 ∈ ({i : Fin 5 | i.val ∈ ([0, 4] : List ℕ)} : Set (Fin 5))}
abbrev C20 : Set Cell := {p | p.2 ∈ ({i : Fin 5 | i.val ∈ ([2, 4] : List ℕ)} : Set (Fin 5))}
abbrev R10 : Set Cell := {p | p.1 ∈ ({i : Fin 5 | i.val ∈ ([1, 3] : List ℕ)} : Set (Fin 5))}
abbrev R17 : Set Cell := {p | p.1 ∈ ({i : Fin 5 | i.val ∈ ([0, 4] : List ℕ)} : Set (Fin 5))}
abbrev R22 : Set Cell := {p | p.1 ∈ ({i : Fin 5 | i.val ∈ ([1, 2, 4] : List ℕ)} : Set (Fin 5))}
abbrev R28 : Set Cell := {p | p.1 ∈ ({i : Fin 5 | i.val ∈ ([2, 3, 4] : List ℕ)} : Set (Fin 5))}

abbrev S0 : Set Cell := R22 ∩ C10
abbrev g0 : G := (R22, C10, true)
abbrev S1 : Set Cell := R10 ∩ C20
abbrev g1 : G := (R10, C20, true)
abbrev S2 : Set Cell := S0 ∪ S1
abbrev g2 : G := (S0, S1, false)
abbrev S3 : Set Cell := R28 ∪ C7
abbrev g3 : G := (R28, C7, false)
abbrev S4 : Set Cell := C17 ∩ R17
abbrev g4 : G := (C17, R17, true)
abbrev S5 : Set Cell := S4 ∪ S2
abbrev g5 : G := (S4, S2, false)
abbrev S6 : Set Cell := S5 ∩ S3
abbrev g6 : G := (S5, S3, true)

theorem m0 : S0 ∈ List.foldl F base [g0] :=
  gate_and [] base R22 C10 (keep [] base R22 (Or.inl ⟨_, rfl⟩)) (keep [] base C10 (Or.inr ⟨_, rfl⟩))
theorem m1 : S1 ∈ List.foldl F base [g0, g1] :=
  gate_and [g0] base R10 C20 (keep [g0] base R10 (Or.inl ⟨_, rfl⟩)) (keep [g0] base C20 (Or.inr ⟨_, rfl⟩))
theorem m2 : S2 ∈ List.foldl F base [g0, g1, g2] :=
  gate_or [g0, g1] base S0 S1 (lift [g0] [g1] base S0 m0) (lift [g0, g1] [] base S1 m1)
theorem m3 : S3 ∈ List.foldl F base [g0, g1, g2, g3] :=
  gate_or [g0, g1, g2] base R28 C7 (keep [g0, g1, g2] base R28 (Or.inl ⟨_, rfl⟩)) (keep [g0, g1, g2] base C7 (Or.inr ⟨_, rfl⟩))
theorem m4 : S4 ∈ List.foldl F base [g0, g1, g2, g3, g4] :=
  gate_and [g0, g1, g2, g3] base C17 R17 (keep [g0, g1, g2, g3] base C17 (Or.inr ⟨_, rfl⟩)) (keep [g0, g1, g2, g3] base R17 (Or.inl ⟨_, rfl⟩))
theorem m5 : S5 ∈ List.foldl F base [g0, g1, g2, g3, g4, g5] :=
  gate_or [g0, g1, g2, g3, g4] base S4 S2 (lift [g0, g1, g2, g3, g4] [] base S4 m4) (lift [g0, g1, g2] [g3, g4] base S2 m2)
theorem m6 : S6 ∈ List.foldl F base [g0, g1, g2, g3, g4, g5, g6] :=
  gate_and [g0, g1, g2, g3, g4, g5] base S5 S3 (lift [g0, g1, g2, g3, g4, g5] [] base S5 m5) (lift [g0, g1, g2, g3] [g4, g5] base S3 m3)

theorem table : {p : Fin 5 × Fin 5 | Nat.testBit 28977345 (5 * p.1.val + p.2.val) = true} = S6 := by
  ext p; revert p; decide

end PEqualNP.Outside.L_meta_61318

theorem PEqualNP.Outside.L_meta_61318 : (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28977345 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  refine ⟨PEqualNP.Outside.L_meta_61318.[PEqualNP.Outside.L_meta_61318.g0, PEqualNP.Outside.L_meta_61318.g1, PEqualNP.Outside.L_meta_61318.g2, PEqualNP.Outside.L_meta_61318.g3, PEqualNP.Outside.L_meta_61318.g4, PEqualNP.Outside.L_meta_61318.g5, PEqualNP.Outside.L_meta_61318.g6], by decide, ?_⟩
  rw [PEqualNP.Outside.L_meta_61318.table]
  exact PEqualNP.Outside.L_meta_61318.m6
