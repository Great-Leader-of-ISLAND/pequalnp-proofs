import PEqualNP.Co2859Adaptive
import PEqualNP.Co2859Board
import PEqualNP.Co2859FastAll

namespace Co2859Cert

open Co2859Adaptive Co2859Board Co2859FastAll

def decode (code : ℕ) : Word := fun i =>
  ⟨(code / 5^i.val) % 5, Nat.mod_lt _ (by decide)⟩

def encode (w : Word) : ℕ :=
  (w 0).val + 5*(w 1).val + 25*(w 2).val + 125*(w 3).val

theorem decode_encode (w : Word) : decode (encode w) = w := by
  funext i
  apply Fin.ext
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have h3 := (w 3).isLt
  fin_cases i <;> norm_num [decode,encode] <;> omega

abbrev Jump := ℕ × ℕ × Fin 24 × Fin 24
abbrev StateTable := ℕ → Array (List ℕ)
abbrev MoveTable := ℕ → Array (Array Jump)

def words (table : StateTable) (d i : ℕ) : List ℕ := (table d).getD i []

def pick (moves : MoveTable) (d i : ℕ) (q : Move) : Jump :=
  ((moves d).getD i #[]).getD (4*q.1.val+q.2.val) (0,0,0,0)

def leafCheck (S : List ℕ) : Bool :=
  match S with
  | a :: b :: _ => decide (decode a ≠ decode b)
  | _ => false

def moved (perms : Fin 24 → Equiv.Perm I) (j : Jump) (a : ℕ) : Word :=
  rename (perms j.2.2.1).symm (perms j.2.2.2).symm (decode a)

def stepCheck (perms : Fin 24 → Equiv.Perm I) (table : StateTable) (moves : MoveTable)
    (d i : ℕ) (q : Move) : Bool :=
  let j := pick moves (d+1) i q
  decide (j.1 < (table d).size) &&
    (words table d j.1).all (fun a =>
      let w := moved perms j a
      decide (encode w ∈ words table (d+1) i ∧ fastCnt w q = j.2.1))

private theorem checked_leaf (S : List ℕ) (h : leafCheck S = true) :
    Good cnt 0 (S.map decode) := by
  match S with
  | [] => contradiction
  | [_] => contradiction
  | a :: b :: rest =>
    change decide (decode a ≠ decode b) = true at h
    exact ⟨decode a, by simp, decode b, by simp, of_decide_eq_true h⟩

theorem checked_table (perms : Fin 24 → Equiv.Perm I) (table : StateTable) (moves : MoveTable)
    (leaf : ∀ i < (table 0).size, leafCheck (words table 0 i) = true)
    (step : ∀ d < 6, ∀ i < (table (d+1)).size, ∀ q, stepCheck perms table moves d i q = true) :
    ∀ d ≤ 6, ∀ i < (table d).size, Good cnt d ((words table d i).map decode) := by
  intro d
  induction d with
  | zero =>
    intro _ i hi
    exact checked_leaf _ (leaf i hi)
  | succ d ih =>
    intro hd i hi q
    let j := pick moves (d+1) i q
    let r := (perms j.2.2.1).symm
    let c := (perms j.2.2.2).symm
    let pair := Equiv.prodCongr r c
    have validity := step d (by omega) i hi q
    change (decide (j.1 < (table d).size) &&
      (words table d j.1).all (fun a =>
        decide (encode (moved perms j a) ∈ words table (d+1) i ∧
          fastCnt (moved perms j a) q = j.2.1))) = true at validity
    obtain ⟨smaller, members⟩ := Bool.and_eq_true_iff.mp validity
    have child := ih (by omega) j.1 (of_decide_eq_true smaller)
    have renamed := child.map (rename r c) pair (rename_injective r c) pair.surjective
      (fun a t => cnt_rename r c a t.1 t.2)
    refine ⟨j.2.1, renamed.mono ?_⟩
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have good := of_decide_eq_true (List.all_eq_true.mp members u hu)
    exact List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_,good.1,decode_encode _⟩,decide_eq_true ((cnt_eq_fast _ _).trans good.2)⟩

end Co2859Cert
