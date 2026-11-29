import PEqualNP.Co61163Recover
import PEqualNP.Co61163Tagged

namespace Co61163Registered

open Co61155Model Co61163Recover Co61163Tagged

noncomputable def deskPieces {n : ℕ} (D : Board n) (U V : Shore n) : Finset (Board n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((U ×ˢ V).powerset.filter (fun W => W ⊆ D ∧
    (∀ i ∈ U, (W.filter (fun a => a.1 = i)).card = 1) ∧
      ∀ j ∈ V, (W.filter (fun a => a.2 = j)).card = 1))

private theorem ordinary_filter {α : Type*} (W : Finset α) (good : α → Prop) [DecidablePred good] :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; W.filter good) = W.filter good := by
  ext z
  simp only [Finset.mem_filter]

theorem pieces_agree {n : ℕ} (D : Board n) (U V : Shore n) :
    deskPieces D U V = pieces D U V := by
  ext W
  simp only [deskPieces,Finset.mem_filter,Finset.mem_powerset,mem_pieces,ordinary_filter]

theorem certify {n t M : ℕ} (hM : 2 ≤ M) (R C : Shore n) (rBound : R.card ≤ t+1)
    (cBound : C.card ≤ t+1) (D E : Board n) (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) :
    (∀ Y, (deskPerms (t := t) D Y).card % M = (deskPerms E Y).card % M) ↔
      ∀ U ⊆ R, ∀ V ⊆ C, U.card = V.card →
        (deskPieces D U V).card % (modulus n t M U.card) =
          (deskPieces E U V).card % (modulus n t M U.card) := by
  simp only [pieces_agree]
  exact (modular_bridge (t := t) M D E).trans (clean_iff (by omega) rBound cBound hD hE)

end Co61163Registered
