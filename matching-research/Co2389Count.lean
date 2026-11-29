import PEqualNP.Defs

open Relation

namespace Co2389Count

variable {V : Type} [DecidableEq V]

def arc (F : Finset (V × V)) (a b : V) : Prop := (a, b) ∈ F

private theorem edges_of_path (F : Finset (V × V)) {a b : V}
    (h : TransGen (arc F) a b) :
    ∃ e ∈ F, ∃ f ∈ F, e.1 = a ∧ f.2 = b ∧
      (e = f ∨ TransGen (arc F) e.1 f.1) := by
  induction h with
  | @single a b step =>
    exact ⟨(a, b), step, (a, b), step, rfl, rfl, Or.inl rfl⟩
  | @tail a b c earlier step ih =>
    obtain ⟨e, he, _, _, ha, _, _⟩ := ih
    exact ⟨e, he, (b, c), step, ha, rfl, Or.inr (ha.symm ▸ earlier)⟩

private theorem pair_swap {α : Type} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc : c = a ∨ c = b := by
    have h' : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  have hd : d = a ∨ d = b := by
    have h' : d ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  have hb : b = c ∨ b = d := by
    have h' : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  rcases hc with hca | hcb
  · rcases hd with hda | hdb
    · rcases hb with hbc | hbd
      · exact Or.inl ⟨hca.symm, hbc.trans (hca.trans hda.symm)⟩
      · exact Or.inl ⟨hca.symm, hbd⟩
    · exact Or.inl ⟨hca.symm, hdb.symm⟩
  · rcases hd with hda | hdb
    · exact Or.inr ⟨hda.symm, hcb.symm⟩
    · have ha : a = c ∨ a = d := by
        have h' : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
        simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
      rcases ha with hac | had
      · exact Or.inr ⟨hac.trans (hcb.trans hdb.symm), hcb.symm⟩
      · exact Or.inr ⟨had, hcb.symm⟩

/-- Acyclic directed paths are determined by their first/last edges for counting:
    reversing their order would produce a cycle. -/
theorem card_le_arcs (F G : Finset (V × V))
    (acyclic : ∀ a, ¬ TransGen (arc F) a a)
    (reach : ∀ z ∈ G, TransGen (arc F) z.2 z.1) :
    G.card ≤ (F.card + 1).choose 2 := by
  classical
  let S := {z // z ∈ G}
  have hpath (z : S) := edges_of_path F (reach z.1 z.2)
  choose first havF last havL start finish order using hpath
  let pack : S → Finset (V × V) := fun z => {first z, last z}
  have ordered : Function.Injective pack := by
    intro z w eq
    apply Subtype.ext
    change ({first z, last z} : Finset (V × V)) = {first w, last w} at eq
    rcases pair_swap eq with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · exact Prod.ext ((finish z).symm.trans ((congrArg Prod.snd hl).trans (finish w)))
        ((start z).symm.trans ((congrArg Prod.fst hf).trans (start w)))
    · have same : first z = last z := by
        rcases order z with hy | hz
        · exact hy
        rcases order w with hy | hw
        · exact hf.trans (hy.symm.trans hl.symm)
        · rw [← hf, ← hl] at hw
          exact (acyclic _ (hz.trans hw)).elim
      have hf' : first z = first w := same.trans hl
      have hl' : last z = last w := same.symm.trans hf
      exact Prod.ext ((finish z).symm.trans ((congrArg Prod.snd hl').trans (finish w)))
        ((start z).symm.trans ((congrArg Prod.fst hf').trans (start w)))
  let U := F.powersetCard 1 ∪ F.powersetCard 2
  have hpack (z : S) : pack z ∈ U := by
    have sub : pack z ⊆ F := by
      intro e he
      change e ∈ ({first z, last z} : Finset (V × V)) at he
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using he : e = first z ∨ e = last z) with he | he
      · exact he.symm ▸ havF z
      · exact he.symm ▸ havL z
    by_cases eq : first z = last z
    · apply Finset.mem_union_left
      apply Finset.mem_powersetCard.mpr
      exact ⟨sub, by simp [pack, eq]⟩
    · apply Finset.mem_union_right
      apply Finset.mem_powersetCard.mpr
      exact ⟨sub, by simp [pack, eq]⟩
  let enc : S → {u // u ∈ U} := fun z => ⟨pack z, hpack z⟩
  have hinj : Function.Injective enc := fun _ _ h => ordered (congrArg Subtype.val h)
  have card := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_coe, Fintype.card_coe] at card
  refine card.trans ?_
  have subcard := Finset.card_union_le (F.powersetCard 1) (F.powersetCard 2)
  simpa [U, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm] using subcard

/-- There is at most one orientation of a comparable unordered pair. -/
theorem card_le_vertices [Fintype V] (F G : Finset (V × V))
    (acyclic : ∀ a, ¬ TransGen (arc F) a a)
    (reach : ∀ z ∈ G, TransGen (arc F) z.2 z.1) :
    G.card ≤ (Fintype.card V).choose 2 := by
  classical
  let U := (Finset.univ : Finset V).powersetCard 2
  have distinct (z : {z // z ∈ G}) : z.1.1 ≠ z.1.2 := by
    intro h
    exact acyclic _ (h ▸ reach z.1 z.2)
  let enc : {z // z ∈ G} → {u // u ∈ U} := fun z =>
    ⟨{z.1.1, z.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [distinct z]⟩⟩
  have hinj : Function.Injective enc := by
    intro z w eq
    apply Subtype.ext
    have he : ({z.1.1, z.1.2} : Finset V) = {w.1.1, w.1.2} := congrArg Subtype.val eq
    rcases pair_swap he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Prod.ext ha hb
    · have hw := reach w.1 w.2
      rw [← ha, ← hb] at hw
      exact (acyclic _ ((reach z.1 z.2).trans hw)).elim
  have card := Fintype.card_le_of_injective enc hinj
  simpa [U, Fintype.card_coe] using card

end Co2389Count
