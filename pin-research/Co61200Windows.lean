import PEqualNP.Defs

namespace Co61200Windows

def width (q : Nat) := q + 1

def len (q k : Nat) := ((k + 1) / 2) * (q + 1)

def base (q j : Nat) := (j / 2) * (q + 1)

def start (q : Nat) {k : Nat} (j : Fin k) := base q j.val + j.val % 2

def view (q k : Nat) (j : Fin k) : Finset (Fin (len q k)) :=
  Finset.univ.filter (fun p => start q j ≤ p.val ∧ p.val < start q j + q)

private theorem block_end {q k : Nat} (j : Fin k) :
    base q j.val + (q + 1) ≤ len q k := by
  have hj := j.isLt
  have h : j.val / 2 + 1 ≤ (k + 1) / 2 := by omega
  simpa [base, len, Nat.add_mul] using Nat.mul_le_mul_right (q + 1) h

private theorem parity (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega

private def cell (q k : Nat) (j : Fin k) (r : Nat) (hr : r ≤ q) : Fin (len q k) :=
  ⟨base q j.val + r, by have h := block_end (q := q) j; omega⟩

def port (q k : Nat) (j : Fin k) : Fin (len q k) :=
  cell q k j (q * (j.val % 2)) (by rcases parity j.val with h | h <;> simp [h])

private theorem mem_view {q k : Nat} {j : Fin k} {p : Fin (len q k)} :
    p ∈ view q k j ↔ start q j ≤ p.val ∧ p.val < start q j + q := by
  simp [view]

theorem intervals {q k : Nat} (_hq : 2 ≤ q) :
    ∀ i : Fin k, ∃ l : Nat, l + q ≤ len q k ∧ view q k i =
      Finset.univ.filter (fun p : Fin (len q k) => l ≤ p.val ∧ p.val < l + q) := by
  intro i
  refine ⟨start q i, ?_, rfl⟩
  have h := block_end (q := q) i
  dsimp [start]
  omega

private theorem block_cell {q k : Nat} (j : Fin k) (r : Nat) (hr : r ≤ q) :
    (cell q k j r hr).val / (q + 1) = j.val / 2 := by
  apply Nat.div_eq_of_lt_le
  · change j.val / 2 * (q + 1) ≤ j.val / 2 * (q + 1) + r
    omega
  · change j.val / 2 * (q + 1) + r < (j.val / 2 + 1) * (q + 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem block_port {q k : Nat} (j : Fin k) :
    (port q k j).val / (q + 1) = j.val / 2 := block_cell j _ _

theorem block_of_mem {q k : Nat} {j : Fin k} {p : Fin (len q k)}
    (hp : p ∈ view q k j) : p.val / (q + 1) = j.val / 2 := by
  obtain ⟨hl, hu⟩ := mem_view.mp hp
  dsimp [start, base] at hl hu
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem port_owner {q k : Nat} (hq : 2 ≤ q) {i j : Fin k}
    (hm : port q k i ∈ view q k j) : i = j := by
  have hb := (block_port (q := q) i).symm.trans (block_of_mem hm)
  have he : base q i.val = base q j.val := by simp only [base, hb]
  obtain ⟨hl, hu⟩ := mem_view.mp hm
  change base q j.val + j.val % 2 ≤ base q i.val + q * (i.val % 2) at hl
  change base q i.val + q * (i.val % 2) < base q j.val + j.val % 2 + q at hu
  rw [he] at hl hu
  apply Fin.ext
  rcases parity i.val with ei | ei <;> rcases parity j.val with ej | ej <;>
    simp only [ei, ej, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hl hu <;> omega

private theorem port_mem {q k : Nat} (hq : 2 ≤ q) (i : Fin k) :
    port q k i ∈ view q k i := by
  apply mem_view.mpr
  change base q i.val + i.val % 2 ≤ base q i.val + q * (i.val % 2) ∧
    base q i.val + q * (i.val % 2) < base q i.val + i.val % 2 + q
  rcases parity i.val with h | h <;> simp only [h, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

theorem shape {q k : Nat} (hq : 2 ≤ q) :
    Function.Injective (port q k) ∧
    (∀ p : Fin (len q k), (Finset.univ.filter (fun j : Fin k => p ∈ view q k j)).card ≤ 2) ∧
    ∀ u : Fin k, (Finset.univ.filter (fun j : Fin k => port q k u ∈ view q k j)).card ≤ 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply port_owner hq
    rw [h]
    exact port_mem hq j
  · intro p
    let A := Finset.univ.filter (fun j : Fin k => p ∈ view q k j)
    let tag : ↥A → Fin 2 := fun j => ⟨j.val.val % 2, by omega⟩
    have hi : Function.Injective tag := by
      intro i j h
      have h1 : p ∈ view q k i.val := (Finset.mem_filter.mp i.property).2
      have h2 : p ∈ view q k j.val := (Finset.mem_filter.mp j.property).2
      have hb := (block_of_mem h1).symm.trans (block_of_mem h2)
      have ht := congrArg Fin.val h
      change i.val.val % 2 = j.val.val % 2 at ht
      apply Subtype.ext
      apply Fin.ext
      omega
    change A.card ≤ 2
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective tag hi
  · intro u
    have incl : Finset.univ.filter (fun j : Fin k => port q k u ∈ view q k j) ⊆ {u} := by
      intro j hj
      exact Finset.mem_singleton.mpr (port_owner hq (Finset.mem_filter.mp hj).2).symm
    simpa using Finset.card_le_card incl

private theorem paired_oriented {q k : Nat} (hq : 2 ≤ q)
    (f : Fin (len q k) → Fin q) (legal : ∀ j, Set.InjOn f (↑(view q k j) : Set _))
    (i j : Fin k) (hb : i.val / 2 = j.val / 2) (ei : i.val % 2 = 0) (ej : j.val % 2 = 1) :
    f (port q k i) = f (port q k j) := by
  let v : Fin q → Fin (len q k) := fun t => cell q k i t.val (Nat.le_of_lt t.isLt)
  have in_left (t : Fin q) : v t ∈ view q k i := by
    apply mem_view.mpr
    change base q i.val + i.val % 2 ≤ base q i.val + t.val ∧
      base q i.val + t.val < base q i.val + i.val % 2 + q
    rw [ei]
    have h := t.isLt
    omega
  have inj : Function.Injective (fun t : Fin q => f (v t)) := by
    intro t z h
    have ht := congrArg Fin.val (legal i (in_left t) (in_left z) h)
    change base q i.val + t.val = base q i.val + z.val at ht
    exact Fin.ext (by omega)
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj (f (port q k j))
  have eqbase : base q i.val = base q j.val := by simp only [base, hb]
  have tzero : t.val = 0 := by
    by_contra hn
    have in_right : v t ∈ view q k j := by
      apply mem_view.mpr
      change base q j.val + j.val % 2 ≤ base q i.val + t.val ∧
        base q i.val + t.val < base q j.val + j.val % 2 + q
      rw [eqbase,ej]
      have h := t.isLt
      omega
    have e := congrArg Fin.val (legal j in_right (port_mem hq j) ht)
    change base q i.val + t.val = base q j.val + q * (j.val % 2) at e
    rw [eqbase, ej, Nat.mul_one] at e
    have h := t.isLt
    omega
  have ep : port q k i = v t := by
    apply Fin.ext
    change base q i.val + q * (i.val % 2) = base q i.val + t.val
    simp [ei, tzero]
  rw [ep]
  exact ht

theorem paired {q k : Nat} (hq : 2 ≤ q) (f : Fin (len q k) → Fin q)
    (legal : ∀ j, Set.InjOn f (↑(view q k j) : Set _)) (i j : Fin k)
    (hb : i.val / 2 = j.val / 2) : f (port q k i) = f (port q k j) := by
  rcases parity i.val with ei | ei <;> rcases parity j.val with ej | ej
  · have h : i = j := Fin.ext (by omega)
    rw [h]
  · exact paired_oriented hq f legal i j hb ei ej
  · exact (paired_oriented hq f legal j i hb.symm ej ei).symm
  · have h : i = j := Fin.ext (by omega)
    rw [h]

private theorem decompose {q k : Nat} {p : Fin (len q k)} {j : Fin k} (hp : p ∈ view q k j) :
    p.val = base q j.val + p.val % (q + 1) := by
  have h := Nat.div_add_mod p.val (q + 1)
  rw [block_of_mem hp] at h
  simpa only [base, Nat.mul_comm (q + 1)] using h.symm

private theorem coord_inj (q a b e : Nat) (hq : 2 ≤ q) (he : e = 0 ∨ e = 1)
    (ha : e ≤ a ∧ a < e + q) (hb : e ≤ b ∧ b < e + q)
    (h : a % q = b % q) : a = b := by
  by_cases ap : a < q
  · rw [Nat.mod_eq_of_lt ap] at h
    by_cases bp : b < q
    · rwa [Nat.mod_eq_of_lt bp] at h
    · have eq : b = q := by rcases he with rfl | rfl <;> omega
      rw [eq, Nat.mod_self] at h
      rcases he with rfl | rfl <;> omega
  · have eq : a = q := by rcases he with rfl | rfl <;> omega
    rw [eq, Nat.mod_self] at h
    by_cases bp : b < q
    · rw [Nat.mod_eq_of_lt bp] at h
      rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl <;> omega

theorem all_true {q k : Nat} (hq : 2 ≤ q) (a : Fin q) :
    ∃ f : Fin (len q k) → Fin q,
      (∀ j, Set.InjOn f (↑(view q k j) : Set _)) ∧ ∀ j, f (port q k j) = a := by
  classical
  let z : Fin q := ⟨0, by omega⟩
  let color : Fin (len q k) → Fin q := fun p => ⟨(p.val % (q + 1)) % q, Nat.mod_lt _ (by omega)⟩
  refine ⟨fun p => Equiv.swap z a (color p), ?_, ?_⟩
  · intro j u hu v hv eq
    have h := congrArg Fin.val ((Equiv.swap z a).injective eq)
    change (u.val % (q + 1)) % q = (v.val % (q + 1)) % q at h
    have du := decompose hu
    have dv := decompose hv
    obtain ⟨ul, uh⟩ := mem_view.mp hu
    obtain ⟨vl, vh⟩ := mem_view.mp hv
    dsimp [start] at ul uh vl vh
    have bu : j.val % 2 ≤ u.val % (q + 1) ∧ u.val % (q + 1) < j.val % 2 + q := by omega
    have bv : j.val % 2 ≤ v.val % (q + 1) ∧ v.val % (q + 1) < j.val % 2 + q := by omega
    have e := coord_inj q _ _ _ hq (parity j.val) bu bv h
    apply Fin.ext
    omega
  · intro j
    have h := decompose (port_mem hq j)
    change base q j.val + q * (j.val % 2) = base q j.val + (port q k j).val % (q + 1) at h
    have eq : color (port q k j) = z := by
      apply Fin.ext
      change ((port q k j).val % (q + 1)) % q = 0
      have he : (port q k j).val % (q + 1) = q * (j.val % 2) := by omega
      rw [he]
      rcases parity j.val with e | e <;> simp [e]
    change (Equiv.swap z a) (color (port q k j)) = a
    rw [eq]
    exact Equiv.swap_apply_left z a

end Co61200Windows
