import PEqualNP.Co2389Board
import PEqualNP.Co2389Count
import PEqualNP.Co2389Reach

open Relation Co2389Board

namespace Co2389Upper

variable {V : Type} [Fintype V] [DecidableEq V]

def edge (E : Board V) (a b : V) : Prop := (a,b) ∈ E

theorem gain_path (E : Board V) (hd : diag ⊆ E) (a b : V) :
    (a,b) ∈ gains E ↔ (a,b) ∉ E ∧ ReflTransGen (edge E) b a := by
  classical
  have loop (i : V) : edge E i i := hd ((mem_diag (i,i)).mpr rfl)
  rw [mem_gains]
  constructor
  · rintro ⟨none, p, added, wrong⟩
    obtain ⟨i, missing⟩ := not_forall.mp wrong
    have pair : (i, p i) = (a,b) := (Finset.mem_insert.mp (added i)).resolve_right missing
    have ia : i = a := congrArg Prod.fst pair
    subst i
    refine ⟨none, Co2389Reach.reach_of_perm (edge E) p (congrArg Prod.snd pair) ?_⟩
    intro j ne
    rcases Finset.mem_insert.mp (added j) with eq | old
    · exact (ne (congrArg Prod.fst eq)).elim
    · exact old
  · rintro ⟨none, path⟩
    obtain ⟨p, closing, old⟩ := Co2389Reach.perm_of_reach (edge E) loop path
    refine ⟨none, p, ?_, ?_⟩
    · intro j
      by_cases eq : j = a
      · subst j
        simpa only [closing] using (Finset.mem_insert_self (a,b) E)
      · exact Finset.mem_insert_of_mem (old j eq)
    · intro valid
      exact none (closing ▸ valid a)

private theorem to_offdiag (E : Board V) {a b : V} (h : ReflTransGen (edge E) a b)
    (ab : a ≠ b) : TransGen (Co2389Count.arc (E \ diag)) a b := by
  have pass (u v : V) (arc : edge E u v) : ReflTransGen (Co2389Count.arc (E \ diag)) u v := by
    by_cases equal : u = v
    · subst v; exact .refl
    · exact .single (Finset.mem_sdiff.mpr ⟨arc, fun h' => equal ((mem_diag (u,v)).mp h')⟩)
  have out : ReflTransGen (Co2389Count.arc (E \ diag)) a b := reflTransGen_closed pass a b h
  exact (reflTransGen_iff_eq_or_transGen.mp out).resolve_left (Ne.symm ab)

private theorem no_offdiag_cycle (E : Board V) (hd : diag ⊆ E)
    (unique : ∀ p, Valid E p → p = Equiv.refl V) :
    ∀ a, ¬ TransGen (Co2389Count.arc (E \ diag)) a a := by
  intro a h
  obtain ⟨b, first, rest⟩ := TransGen.head'_iff.mp h
  have hb := Finset.mem_sdiff.mp first
  have rev : ReflTransGen (edge E) b a :=
    ReflTransGen.mono (fun _ _ h' => (Finset.mem_sdiff.mp h').1) b a rest
  have equal := Co2389Reach.reach_antisymm (edge E)
    (fun i => hd ((mem_diag (i,i)).mpr rfl)) unique (.single hb.1) rev
  exact hb.2 ((mem_diag (a,b)).mpr equal)

theorem general {n t : Nat} (E : Board (Fin n)) (he : E.card = n+t)
    (hu : (matchings E).card = 1) : (gains E).card ≤ (min n (t+1)).choose 2 := by
  classical
  obtain ⟨s, hd, unique⟩ := diagonal_of_one E hu
  let B := norm s E
  let F := B \ diag
  have hF : F.card = t := by
    have hn : B.card = n+t := by
      change (E.map (Co2389Board.col s).toEmbedding).card = n+t
      rw [Finset.card_map]
      exact he
    have hb := Finset.card_sdiff_of_subset hd
    change F.card = B.card - (diag : Board (Fin n)).card at hb
    rw [hn, card_diag] at hb
    simpa using hb
  have hpath (z : Fin n × Fin n) (hz : z ∈ gains B) : TransGen (Co2389Count.arc F) z.2 z.1 := by
    have h := (gain_path B hd z.1 z.2).mp hz
    apply to_offdiag B h.2
    intro equal
    exact h.1 (hd ((mem_diag _).mpr equal.symm))
  have irreflexive : ∀ a, ¬ TransGen (Co2389Count.arc F) a a := no_offdiag_cycle B hd unique
  have h₁ := Co2389Count.card_le_vertices F (gains B) irreflexive hpath
  have h₂ := Co2389Count.card_le_arcs F (gains B) irreflexive hpath
  rw [hF] at h₂
  rw [gains_norm_card s E]
  rcases le_total n (t+1) with h | h
  · simpa [min_eq_left h] using h₁
  · simpa [min_eq_right h] using h₂

end Co2389Upper
