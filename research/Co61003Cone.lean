import PEqualNP.Defs
import PEqualNP.Library.LRAT.PromiseN

namespace Co61003Cone

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

abbrev table (u v : Fin 5) : Bool := (7573372 : ℕ).testBit (5 * u.val + v.val)
abbrev target : ℕ → Bool := Promise.gMask 5 5 7573372
abbrev rows : List ℕ := Promise.repRows 5 5

/-- Use the repository's normalization, including padding and all implicit constants. -/
theorem normalize (C : Circuit) (legal : FanInTwo C) (size : C.size ≤ 7)
    (rep : Represents table C) :
    ∃ M, Valid 10 7 target (· ∈ rows) M ∧ NF 10 7 M := by
  have model : ∃ M, Valid 10 7 target (· ∈ rows) M := by
    refine ⟨ofCirc 10 7 C, valid_ofCirc 10 7 target (· ∈ rows) C legal size ?_⟩
    intro r hr
    obtain ⟨u, v, rfl⟩ : ∃ u : Fin 5, ∃ v : Fin 5, Promise.repRow 5 u v = r := by
      simpa [rows, Promise.repRows] using hr
    change C.eval (List.ofFn fun i : Fin (5 + 5) => (Promise.repRow 5 u v).testBit i) =
      target (Promise.repRow 5 u v)
    rw [Promise.repRow_eq u v, rep u v, Promise.gMask_row (n := 5) (m := 5) 7573372 u v]
  obtain ⟨M, hM, hnf, _⟩ := exists_nf2 model
  exact ⟨M, hM, hnf⟩

def inputs (M : Model) (j : ℕ) : List ℕ :=
  if M.op j = 3 then [M.s1 j] else [M.s1 j, M.s2 j]

def live (M : Model) : List ℕ := (List.range 7).filter fun j => !decide (M.pad 10 j)

def uses (M : Model) : List ℕ := (live M).flatMap (inputs M)

def raws (M : Model) : Finset ℕ := (uses M).toFinset.filter (· < 10)

def notCount (M : Model) : ℕ := ((live M).filter fun j => decide (M.op j = 3)).length

private theorem live_iff (M : Model) (j : ℕ) : j ∈ live M ↔ j < 7 ∧ ¬ M.pad 10 j := by
  simp [live]

theorem gate_budget (M : Model) : (live M).length ≤ 7 := by
  simpa [live] using List.length_filter_le (fun j : ℕ => !decide (M.pad 10 j)) (List.range 7)

theorem read_sum (M : Model) : (uses M).length + notCount M = 2 * (live M).length := by
  unfold uses notCount
  generalize live M = gates
  induction gates with
  | nil => rfl
  | cons j tail ih =>
    by_cases neg : M.op j = 3 <;>
      simp [inputs, neg, List.flatMap_cons, List.filter_cons] at * <;> omega

private theorem pad_prefix (M : Model) (form : NF 10 7 M) :
    ∀ j < 7, M.pad 10 j → ∀ i ≤ j, M.pad 10 i := by
  intro j
  induction j with
  | zero =>
    intro _ h i hi
    have : i = 0 := by omega
    simpa [this] using h
  | succ j ih =>
    intro hj h i hi
    by_cases eq : i = j + 1
    · simpa [eq] using h
    · exact ih (by omega) (form.pre j hj h) i (by omega)

theorem reads_previous (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {j w : ℕ} (hj : j ∈ live M) (hw : w ∈ inputs M j) :
    w < 10 + j ∧ (10 ≤ w → w - 10 ∈ live M) := by
  obtain ⟨index, nonpad⟩ := (live_iff M j).mp hj
  have ne := form.noF j index nonpad
  have back : M.s1 j < 10 + j ∧ M.s2 j < 10 + j :=
    ⟨lt_of_le_of_ne (valid.s1_le j index) ne.1, lt_of_le_of_ne (valid.s2_le j index) ne.2⟩
  have operand : w = M.s1 j ∨ w = M.s2 j := by
    by_cases neg : M.op j = 3 <;> simp_all [inputs]
  have before : w < 10 + j := by
    rcases operand with same | same
    · simpa [same] using back.1
    · simpa [same] using back.2
  refine ⟨before, fun low => (live_iff M _).mpr ⟨by omega, ?_⟩⟩
  intro pad
  have excluded := form.noPadRd j index (w - 10) (by omega) pad
  have equal : 10 + (w - 10) = w := by omega
  rw [equal] at excluded
  exact operand.elim (fun e => excluded.1 e.symm) (fun e => excluded.2 e.symm)

theorem read_internal (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {j : ℕ} (hj : j ∈ live M) (early : j < 6) :
    10 + j ∈ uses M := by
  obtain ⟨index, nonpad⟩ := (live_iff M j).mp hj
  obtain ⟨i, later, bound, h⟩ := form.used j (by omega) nonpad
  have active : ¬ M.pad 10 i := fun pad => nonpad (pad_prefix M form i bound pad j later.le)
  apply List.mem_flatMap.mpr
  refine ⟨i, (live_iff M i).mpr ⟨bound, active⟩, ?_⟩
  by_cases neg : M.op i = 3
  · have same := valid.not_eq i bound neg
    simp only [inputs, if_pos neg, List.mem_singleton]
    exact h.elim Eq.symm (fun e => (same.trans e).symm)
  · simpa [inputs, neg, eq_comm] using h

def observed (M : Model) (w r : ℕ) : Bool :=
  if w < 10 then r.testBit w else M.w (w - 10) r

private theorem observed_source (M : Model) {j w r : ℕ} (before : w < 10 + j) :
    M.sv 10 j w r = observed M w r := by
  by_cases raw : w < 10 <;> simp [Model.sv, observed, raw, before]

theorem agrees_on_wires (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ} (ha : a ∈ rows) (hb : b ∈ rows)
    (same : ∀ w ∈ raws M, a.testBit w = b.testBit w) :
    ∀ w, ((w ∈ raws M) ∨ (10 ≤ w ∧ w - 10 ∈ live M)) →
      observed M w a = observed M w b := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rintro (raw | ⟨large, active⟩)
    · exact by simpa [observed, (Finset.mem_filter.mp raw).2] using same w raw
    · let j := w - 10
      have equal : w = 10 + j := by dsimp [j]; omega
      have bound := ((live_iff M j).mp active).1
      have child (x : ℕ) (hx : x ∈ inputs M j) : M.sv 10 j x a = M.sv 10 j x b := by
        have back := reads_previous M valid form active hx
        rw [observed_source M back.1, observed_source M back.1]
        apply ih x (by omega)
        by_cases left : x < 10
        · apply Or.inl
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
            (List.mem_flatMap.mpr ⟨j, active, hx⟩), left⟩
        · exact Or.inr ⟨by omega, back.2 (by omega)⟩
      change observed M w a = observed M w b
      rw [observed, observed, if_neg (by omega), if_neg (by omega)]
      change M.w j a = M.w j b
      rw [valid.w_eq j bound a ha, valid.w_eq j bound b hb]
      have c1 : M.sv 10 j (M.s1 j) a = M.sv 10 j (M.s1 j) b := by
        apply child
        by_cases neg : M.op j = 3 <;> simp [inputs, neg]
      by_cases neg : M.op j = 3
      · simpa [gfun, neg] using congrArg (fun t : Bool => !t) c1
      · have c2 : M.sv 10 j (M.s2 j) a = M.sv 10 j (M.s2 j) b :=
          child _ (by simp [inputs, neg])
        rw [c1, c2]

#print axioms normalize
#print axioms read_sum
#print axioms reads_previous
#print axioms read_internal
#print axioms agrees_on_wires
end Co61003Cone
