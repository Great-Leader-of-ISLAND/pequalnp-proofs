import PEqualNP.Co2859Board

namespace Co2859FastAll

open Co2859Board

private def occupied (a : Fin 5) : Bool := a != 0 && a != 4

private def pair (a b : Fin 5) : Bool := occupied a && occupied b && a != b

def atZero (d : Word) : ℕ :=
  let a := d 1
  let b := d 2
  let c := d 3
  let singles := (occupied a).toNat + (occupied b).toNat + (occupied c).toNat
  let pairs := (pair a b).toNat + (pair a c).toNat + (pair b c).toNat
  let triple := (pair a b && pair a c && pair b c).toNat
  (6 + pairs) - (2*singles + triple)

def fastCnt (d : Word) (z : Move) : ℕ :=
  atZero (rename (Equiv.swap z.1 0) (Equiv.swap z.2 0) d)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_table : ∀ a b c e : Fin 5,
    let d : Word := ![a,b,c,e]
    cnt d (0,0) = atZero d := by
  intro a
  fin_cases a <;> decide

theorem cnt_eq_fast (d : Word) (z : Move) : cnt d z = fastCnt d z := by
  rcases z with ⟨i,j⟩
  let r := Equiv.swap i (0 : I)
  let c := Equiv.swap j (0 : I)
  let w := rename r c d
  have move : cnt w (0,0) = cnt d (i,j) := by
    simpa only [w,r,c,Equiv.swap_apply_left] using cnt_rename r c d i j
  have table := small_table (w 0) (w 1) (w 2) (w 3)
  have eta : (![w 0,w 1,w 2,w 3] : Word) = w := by
    funext i
    fin_cases i <;> rfl
  change cnt (![w 0,w 1,w 2,w 3] : Word) (0,0) =
    atZero (![w 0,w 1,w 2,w 3] : Word) at table
  rw [eta] at table
  exact move.symm.trans table

end Co2859FastAll
