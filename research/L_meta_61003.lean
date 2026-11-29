import PEqualNP.Defs
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61003_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

abbrev table (u v : Fin 5) : Bool := (7573372 : ℕ).testBit (5 * u.val + v.val)
abbrev target : ℕ → Bool := Promise.gMask 5 5 7573372
abbrev rows : List ℕ := Promise.repRows 5 5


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
    rw [Promise.repRow_eq u v, rep u v]
    exact (Promise.gMask_row (n := 5) (m := 5) 7573372 u v).symm
  obtain ⟨M, hM, hnf, _⟩ := exists_nf2 model
  exact ⟨M, hM, hnf⟩

def inputs (M : Model) (j : ℕ) : List ℕ :=
  if M.op j = 3 then [M.s1 j] else [M.s1 j, M.s2 j]

def live (M : Model) : List ℕ := (List.range 7).filter fun j => !decide (M.pad 10 j)

def uses (M : Model) : List ℕ := (live M).flatMap (inputs M)

def raws (M : Model) : Finset ℕ := (uses M).toFinset.filter (· < 10)

def notCount (M : Model) : ℕ := ((live M).filter fun j => decide (M.op j = 3)).length

theorem live_iff (M : Model) (j : ℕ) : j ∈ live M ↔ j < 7 ∧ ¬ M.pad 10 j := by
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
      simp [inputs, neg, List.flatMap_cons] at * <;> omega

theorem pad_prefix (M : Model) (form : NF 10 7 M) :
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

theorem observed_source (M : Model) {j w r : ℕ} (before : w < 10 + j) :
    M.sv 10 j w r = observed M w r := by
  by_cases raw : w < 10 <;> simp [Model.sv, observed, raw, before]

theorem agrees_on_wires (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ} (ha : a ∈ rows) (hb : b ∈ rows)
    (same : ∀ w ∈ raws M, a.testBit w = b.testBit w) :
    ∀ w, ((w ∈ raws M) ∨ (10 ≤ w ∧ w - 10 ∈ live M)) →
      observed M w a = observed M w b := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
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

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem absent_rows (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M)
    (a b : Fin 5) (ha : a.val ∉ raws M) (hb : b.val ∉ raws M) (v : Fin 5) :
    table a v = table b v := by
  rw [← output_value M valid form a v, ← output_value M valid form b v]
  refine agrees_on_wires M valid form (row_mem a v) (row_mem b v) ?_ 16 ?_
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
  refine agrees_on_wires M valid form (row_mem u a) (row_mem u b) ?_ 16 ?_
  · intro w hw
    have aa : w ≠ 5 + a.val := fun e => ha (e ▸ hw)
    have bb : w ≠ 5 + b.val := fun e => hb (e ▸ hw)
    rw [Promise.repRow_testBit u.isLt, Promise.repRow_testBit u.isLt]
    simp [aa, bb]
  · exact Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩

def leftUsed (M : Model) : Finset (Fin 5) := Finset.univ.filter fun v => v.val ∈ raws M
def rightUsed (M : Model) : Finset (Fin 5) := Finset.univ.filter fun v => 5 + v.val ∈ raws M

private theorem left_profile_count : ∀ S : Finset (Fin 5),
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table a c = table b c) →
    3 ≤ S.card := by decide

private theorem right_profile_count : ∀ S : Finset (Fin 5),
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table c a = table c b) →
    3 ≤ S.card := by decide

theorem each_shore (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M) :
    3 ≤ (leftUsed M).card ∧ 3 ≤ (rightUsed M).card := by
  constructor
  · apply left_profile_count
    intro a b ha hb c
    exact absent_rows M valid form a b (by simpa [leftUsed] using ha) (by simpa [leftUsed] using hb) c
  · apply right_profile_count
    intro a b ha hb c
    exact absent_columns M valid form a b (by simpa [rightUsed] using ha) (by simpa [rightUsed] using hb) c

theorem raw_count (M : Model) : (raws M).card = (leftUsed M).card + (rightUsed M).card := by
  have split : raws M = (leftUsed M).image (fun x => x.val) ∪
      (rightUsed M).image (fun x => 5 + x.val) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro use
      have high := (Finset.mem_filter.mp use).2
      by_cases low : w < 5
      · exact Or.inl ⟨⟨w, low⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, use⟩, rfl⟩
      · have eq : 5 + (w - 5) = w := by omega
        exact Or.inr ⟨⟨w - 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ use⟩, eq⟩
    · rintro (⟨v, use, rfl⟩ | ⟨v, use, rfl⟩)
      · exact (Finset.mem_filter.mp use).2
      · exact (Finset.mem_filter.mp use).2
  have disjoint : Disjoint ((leftUsed M).image fun x => x.val)
      ((rightUsed M).image fun x => 5 + x.val) := by
    apply Finset.disjoint_left.mpr
    intro w a b
    obtain ⟨u, _, eq₁⟩ := Finset.mem_image.mp a
    obtain ⟨v, _, eq₂⟩ := Finset.mem_image.mp b
    have := u.isLt
    omega
  rw [split, Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ Fin.val_injective]
  rw [Finset.card_image_of_injective _ (fun (x y : Fin 5) h => Fin.ext (by
    change 5 + x.val = 5 + y.val at h
    omega))]

theorem raw_lower (M : Model) (valid : Valid 10 7 target (· ∈ rows) M) (form : NF 10 7 M) :
    6 ≤ (raws M).card := by
  rw [raw_count]
  have := each_shore M valid form
  omega

open PEqualNP.Library.LRAT.LinkN

def internalReads (M : Model) : Finset ℕ :=
  ((live M).toFinset.erase 6).image (fun j => 10 + j)

theorem used_wires (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) :
    (uses M).toFinset = raws M ∪ internalReads M := by
  ext w
  simp only [Finset.mem_union]
  constructor
  · intro h
    by_cases raw : w < 10
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, raw⟩)
    · obtain ⟨j, hj, operand⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      have bounds := reads_previous M valid form hj operand
      have jBound : j < 7 := ((live_iff M j).mp hj).1
      have early : w - 10 ≠ 6 := by omega
      exact Or.inr (Finset.mem_image.mpr ⟨w - 10,
        Finset.mem_erase.mpr ⟨early, List.mem_toFinset.mpr (bounds.2 (by omega))⟩, by omega⟩)
  · rintro (h | h)
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ne, inLive⟩ := Finset.mem_erase.mp hj
      have range : j < 7 := ((live_iff M j).mp (List.mem_toFinset.mp inLive)).1
      exact List.mem_toFinset.mpr (read_internal M valid form (List.mem_toFinset.mp inLive) (by omega))

theorem distinct_budget (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) :
    (raws M).card + (live M).length ≤ (uses M).toFinset.card + 1 := by
  have disjoint : Disjoint (raws M) (internalReads M) := by
    apply Finset.disjoint_left.mpr
    intro w hw h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hw).2
    omega
  rw [used_wires M valid form, Finset.card_union_of_disjoint disjoint]
  have imageCard : (internalReads M).card = ((live M).toFinset.erase 6).card := by
    unfold internalReads
    apply Finset.card_image_of_injective
    intro a b h
    change 10 + a = 10 + b at h
    omega
  have nodup : (live M).Nodup := by
    unfold live
    exact (List.nodup_range).filter _
  have small : (live M).toFinset ⊆ insert 6 ((live M).toFinset.erase 6) := by
    intro j hj
    by_cases same : j = 6
    · subst j
      simp
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same, hj⟩)
  have leq := (Finset.card_le_card small).trans (Finset.card_insert_le _ _)
  rw [List.toFinset_card_of_nodup nodup, ← imageCard] at leq
  omega

theorem size_and_reuse (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (rawBound : 6 ≤ (raws M).card) (hasNot : 1 ≤ notCount M)
    (hasReuse : (uses M).toFinset.card < (uses M).length) :
    (raws M).card = 6 ∧ (live M).length = 7 ∧ notCount M = 1 ∧
      (uses M).length = (uses M).toFinset.card + 1 := by
  have a := gate_budget M
  have b := read_sum M
  have c := distinct_budget M valid form
  omega

theorem one_repeat (xs : List ℕ) (gap : xs.length = xs.toFinset.card + 1) :
    ∃ w, xs.count w = 2 ∧ ∀ v, v ≠ w → xs.count v ≤ 1 := by
  have redundant : ¬ xs.Nodup := by
    intro h
    have eq := List.toFinset_card_of_nodup h
    omega
  have existsRepeat : ∃ w, 1 < xs.count w := by
    by_contra h
    push_neg at h
    exact redundant (List.nodup_iff_count_le_one.mpr h)
  obtain ⟨w, twice⟩ := existsRepeat
  have hw : w ∈ xs := List.count_pos_iff.mp (by omega)
  have erased : (xs.erase w).toFinset = xs.toFinset := by
    ext v
    simp only [List.mem_toFinset]
    by_cases same : v = w
    · subst v
      have stays : w ∈ xs.erase w := List.count_pos_iff.mp (by
        rw [List.count_erase_self]
        omega)
      exact iff_of_true stays hw
    · exact List.mem_erase_of_ne same
  have len : (xs.erase w).length = (xs.erase w).toFinset.card := by
    rw [List.length_erase_of_mem hw, erased, gap]
    omega
  have clean : (xs.erase w).Nodup := by
    change (↑(xs.erase w) : Multiset ℕ).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    exact len.symm
  have small := List.nodup_iff_count_le_one.mp clean
  refine ⟨w, ?_, ?_⟩
  · have bound := small w
    rw [List.count_erase_self] at bound
    omega
  · intro v different
    have bound := small v
    rwa [List.count_erase_of_ne different] at bound

open PEqualNP.Library.LRAT.LinkN

def sign (op : ℕ) (value : Bool) : Bool :=
  if op = 3 then !value else value

def step (M : Model) (a b : ℕ × Bool) : Prop :=
  ∃ j ∈ live M, a.1 ∈ inputs M j ∧ b.1 = 10 + j ∧ b.2 = sign (M.op j) a.2

abbrev path (M : Model) := Relation.ReflTransGen (step M)

def changedStep (M : Model) (a b : ℕ) (src dst : ℕ × Bool) : Prop :=
  step M src dst ∧ observed M src.1 a ≠ observed M src.1 b ∧
    observed M dst.1 a ≠ observed M dst.1 b

private theorem input_change (op : ℕ) (bound : op < 4) (notConst : op ≠ 2)
    (a₁ a₂ b₁ b₂ : Bool) (diff : gfun op a₁ a₂ ≠ gfun op b₁ b₂) :
    (a₁ ≠ b₁ ∧ gfun op a₁ a₂ = sign op a₁) ∨
    (op ≠ 3 ∧ a₂ ≠ b₂ ∧ gfun op a₁ a₂ = sign op a₂) := by
  interval_cases op <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp_all [gfun, sign]

theorem change_path (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ} (ha : a ∈ rows) (hb : b ∈ rows) :
    ∀ w, (w ∈ raws M ∨ (10 ≤ w ∧ w - 10 ∈ live M)) →
    observed M w a ≠ observed M w b →
    ∃ v ∈ raws M, a.testBit v ≠ b.testBit v ∧
      Relation.ReflTransGen (changedStep M a b) (v, a.testBit v) (w, observed M w a) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rintro (raw | ⟨high, active⟩) diff
    · have low := (Finset.mem_filter.mp raw).2
      simp only [observed, if_pos low] at diff ⊢
      exact ⟨w, raw, diff, .refl⟩
    · let j := w - 10
      have equal : w = 10 + j := by dsimp [j]; omega
      obtain ⟨bound, np⟩ := (live_iff M j).mp active
      have opSound : M.op j ≠ 2 := fun h => np (form.padOp j bound h)
      have output (r : ℕ) (hr : r ∈ rows) :
          observed M w r = gfun (M.op j) (M.sv 10 j (M.s1 j) r) (M.sv 10 j (M.s2 j) r) := by
        simp only [observed, if_neg (by omega : ¬w < 10)]
        exact valid.w_eq j bound r hr
      have fromInput (x : ℕ) (hx : x ∈ inputs M j)
          (different : M.sv 10 j x a ≠ M.sv 10 j x b)
          (value_eq : observed M w a = sign (M.op j) (M.sv 10 j x a)) :
          ∃ v ∈ raws M, a.testBit v ≠ b.testBit v ∧
            Relation.ReflTransGen (changedStep M a b) (v, a.testBit v) (w, observed M w a) := by
        have read := reads_previous M valid form active hx
        rw [observed_source M read.1, observed_source M read.1] at different
        rw [observed_source M read.1] at value_eq
        have used : x ∈ raws M ∨ (10 ≤ x ∧ x - 10 ∈ live M) := by
          by_cases low : x < 10
          · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
              (List.mem_flatMap.mpr ⟨j, active, hx⟩), low⟩)
          · exact Or.inr ⟨by omega, read.2 (by omega)⟩
        obtain ⟨v, raw, flipped, route⟩ := ih x (by omega) used different
        exact ⟨v, raw, flipped,
          route.tail ⟨⟨j, active, hx, equal, value_eq⟩, different, diff⟩⟩
      rw [output a ha, output b hb] at diff
      rcases input_change (M.op j) (valid.op_lt j bound) opSound _ _ _ _ diff with first | second
      · apply fromInput (M.s1 j) (by by_cases h : M.op j = 3 <;> simp [inputs, h]) first.1
        rw [output a ha]
        exact first.2
      · apply fromInput (M.s2 j) (by simp [inputs, second.1]) second.2.1
        rw [output a ha]
        exact second.2.2

theorem step_increases (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ × Bool} (next : step M a b) : a.1 < b.1 := by
  obtain ⟨j, liveGate, input, dst, _⟩ := next
  exact dst.symm ▸ (reads_previous M valid form liveGate input).1

theorem path_increases (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ × Bool} (walk : path M a b) :
    a = b ∨ a.1 < b.1 := by
  induction walk with
  | refl => exact Or.inl rfl
  | tail prior next ih =>
    have bigger := step_increases M valid form next
    apply Or.inr
    rcases ih with eq | lower
    · rw [eq]
      exact bigger
    · exact lower.trans bigger

theorem unique_sign (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (unique : Relator.RightUnique (step M))
    {a b c : ℕ × Bool} (left : path M a b) (right : path M a c) (same : b.1 = c.1) :
    b = c := by
  rcases Relation.ReflTransGen.total_of_right_unique unique left right with route | route
  · rcases path_increases M valid form route with eq | less
    · exact eq
    · omega
  · rcases path_increases M valid form route with eq | less
    · exact eq.symm
    · omega

private theorem two_users (gates : List ℕ) (read : ℕ → List ℕ)
    (x i j : ℕ) (different : i ≠ j) (hi : i ∈ gates) (hj : j ∈ gates)
    (ri : x ∈ read i) (rj : x ∈ read j) : 2 ≤ (gates.flatMap read).count x := by
  induction gates with
  | nil => simp at hi
  | cons k rest ih =>
    simp only [List.mem_cons] at hi hj
    simp only [List.flatMap_cons, List.count_append]
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · contradiction
    · have a := List.one_le_count_iff.mpr ri
      have b := List.one_le_count_iff.mpr (List.mem_flatMap.mpr ⟨j, hj, rj⟩)
      omega
    · have a := List.one_le_count_iff.mpr rj
      have b := List.one_le_count_iff.mpr (List.mem_flatMap.mpr ⟨i, hi, ri⟩)
      omega
    · have := ih hi hj
      omega

theorem unique_step (M : Model) {a b c : ℕ × Bool}
    (atMostOne : (uses M).count a.1 ≤ 1) (left : step M a b) (right : step M a c) :
    b = c := by
  obtain ⟨i, hi, pi, headB, signB⟩ := left
  obtain ⟨j, hj, pj, headC, signC⟩ := right
  have same : i = j := by
    by_contra different
    have := two_users (live M) (inputs M) a.1 i j different hi hj pi pj
    exact (not_le_of_gt (show 1 < (uses M).count a.1 by exact this)) atMostOne
  subst j
  exact Prod.ext (headB.trans headC.symm) (signB.trans signC.symm)

theorem same_sign_before (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ × Bool} (walk : path M a b)
    (noFlip : ∀ j ∈ live M, 10 + j ≤ b.1 → M.op j ≠ 3) : a.2 = b.2 := by
  induction walk with
  | refl => rfl
  | @tail p q prior next ih =>
    have order := step_increases M valid form next
    obtain ⟨j, liveGate, _, dst, nextSign⟩ := next
    have gateBound : 10 + j ≤ q.1 := dst.symm.le
    have stable := ih (fun p used bound => noFlip p used (bound.trans order.le))
    rw [sign, if_neg (noFlip j liveGate gateBound)] at nextSign
    exact stable.trans nextSign.symm

def stopAt (M : Model) (w : ℕ) (a b : ℕ × Bool) : Prop :=
  a.1 ≠ w ∧ step M a b

theorem split_path (M : Model) (w : ℕ) {a b : ℕ × Bool} (walk : path M a b) :
    Relation.ReflTransGen (stopAt M w) a b ∨
    ∃ t, t.1 = w ∧ Relation.ReflTransGen (stopAt M w) a t ∧ path M t b := by
  induction walk with
  | refl => exact Or.inl .refl
  | @tail p q earlier next ih =>
    rcases ih with before | ⟨t, atWire, before, after⟩
    · by_cases atWire : p.1 = w
      · exact Or.inr ⟨p, atWire, before, Relation.ReflTransGen.single next⟩
      · exact Or.inl (before.tail ⟨atWire, next⟩)
    · exact Or.inr ⟨t, atWire, before, after.tail next⟩

open PEqualNP.Library.LRAT.LinkN

abbrev stoppedPath (M : Model) (w : ℕ) := Relation.ReflTransGen (stopAt M w)

theorem stop_right_unique (M : Model) (w : ℕ)
    (off : ∀ z, z ≠ w → (uses M).count z ≤ 1) : Relator.RightUnique (stopAt M w) := by
  intro a b c ab ac
  exact unique_step M (off a.1 ab.1) ab.2 ac.2

theorem stopped_path_forget (M : Model) {w : ℕ} {a b : ℕ × Bool}
    (p : stoppedPath M w a b) : path M a b := by
  induction p with
  | refl => exact .refl
  | tail prior edge ih => exact ih.tail edge.2

theorem stopped_same_endpoint (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    {a b c : ℕ × Bool} (p : stoppedPath M w a b) (q : stoppedPath M w a c)
    (addr : b.1 = c.1) : b = c := by
  rcases Relation.ReflTransGen.total_of_right_unique (stop_right_unique M w off) p q with h | h
  · rcases path_increases M valid form (stopped_path_forget M h) with e | lt
    · exact e
    · omega
  · rcases path_increases M valid form (stopped_path_forget M h) with e | lt
    · exact e.symm
    · omega

theorem stopped_if_end_le (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w : ℕ} {a b : ℕ × Bool} (p : path M a b)
    (bound : b.1 ≤ w) : stoppedPath M w a b := by
  induction p with
  | refl => exact .refl
  | @tail x y prior edge ih =>
    have lt := step_increases M valid form edge
    exact (ih (lt.le.trans bound)).tail ⟨by omega, edge⟩

theorem stopped_blocked (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    {a t b : ℕ × Bool} (atWire : t.1 = w) (beyond : w < b.1)
    (touch : stoppedPath M w a t) : ¬ stoppedPath M w a b := by
  intro pass
  rcases Relation.ReflTransGen.total_of_right_unique (stop_right_unique M w off) touch pass with h | h
  · rcases h.cases_head with eq | ⟨next, edge, _⟩
    · have same := congrArg Prod.fst eq
      omega
    · exact edge.1 atWire
  · rcases path_increases M valid form (stopped_path_forget M h) with eq | lt
    · have same := congrArg Prod.fst eq
      omega
    · omega

theorem share_binate_prefix (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w v out : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    (positive : path M (v, true) (out, true)) (negative : path M (v, true) (out, false)) :
    w < out ∧ ∃ s, stoppedPath M w (v, true) (w, s) := by
  have clash (p : stoppedPath M w (v, true) (out, true))
      (q : stoppedPath M w (v, true) (out, false)) : False := by
    have eq := stopped_same_endpoint M valid form off p q rfl
    exact Bool.noConfusion (congrArg Prod.snd eq)
  constructor
  · by_contra! bound
    exact clash (stopped_if_end_le M valid form positive bound)
      (stopped_if_end_le M valid form negative bound)
  · rcases split_path M w positive with p | ⟨⟨u,s⟩, h, p, _⟩
    · rcases split_path M w negative with q | ⟨⟨u,s⟩, h, q, _⟩
      · exact (clash p q).elim
      · change u = w at h
        subst u
        exact ⟨s, q⟩
    · change u = w at h
      subst u
      exact ⟨s, p⟩

private def opposite (a : ℕ × Bool) : ℕ × Bool := (a.1, !a.2)

private theorem stopped_flip (M : Model) {w : ℕ} {a b : ℕ × Bool} (p : stoppedPath M w a b) :
    stoppedPath M w (opposite a) (opposite b) := by
  induction p with
  | refl => exact .refl
  | @tail x y prior edge ih =>
    obtain ⟨away, j, hj, hx, addr, bit⟩ := edge
    apply ih.tail
    refine ⟨away, j, hj, hx, addr, ?_⟩
    change (!y.2) = sign (M.op j) (!x.2)
    rw [bit]
    by_cases neg : M.op j = 3 <;> simp [sign, neg]

theorem share_retag_prefix (M : Model) {w v : ℕ} {s : Bool}
    (p : stoppedPath M w (v, true) (w,s)) (bit : Bool) :
    ∃ t, stoppedPath M w (v,bit) (w,t) := by
  cases bit with
  | false => exact ⟨!s, stopped_flip M p⟩
  | true => exact ⟨s, p⟩

theorem share_every_path (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w v out : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    {bit t stopBit : Bool} (beyond : w < out)
    (touch : stoppedPath M w (v,bit) (w,stopBit)) (walk : path M (v,bit) (out,t)) :
    path M (w,stopBit) (out,t) := by
  rcases split_path M w walk with escape | ⟨u, addr, prefixPath, rest⟩
  · exact (stopped_blocked M valid form off rfl beyond touch escape).elim
  · have same := stopped_same_endpoint M valid form off prefixPath touch addr
    exact same ▸ rest

private theorem same_sign_after (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {a b : ℕ × Bool} (walk : path M a b)
    (noFlip : ∀ j ∈ live M, a.1 < 10 + j → M.op j ≠ 3) : a.2 = b.2 := by
  induction walk with
  | refl => rfl
  | @tail x y prior edge ih =>
    have before : a.1 ≤ x.1 := by
      rcases path_increases M valid form prior with eq | lt
      · exact (congrArg Prod.fst eq).le
      · exact lt.le
    have next := step_increases M valid form edge
    obtain ⟨j, active, _, addr, bit⟩ := edge
    have lt : a.1 < 10 + j := by omega
    rw [sign, if_neg (noFlip j active lt)] at bit
    exact ih.trans bit.symm

theorem share_binate_not_after (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w v out : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    (positive : path M (v, true) (out, true)) (negative : path M (v, true) (out, false)) :
    ∃ j ∈ live M, w < 10 + j ∧ M.op j = 3 := by
  obtain ⟨below, s, touch⟩ := share_binate_prefix M valid form off positive negative
  by_contra! none
  have p := share_every_path M valid form off below touch positive
  have q := share_every_path M valid form off below touch negative
  have hp : s = true := same_sign_after M valid form p none
  have hq : s = false := same_sign_after M valid form q none
  exact Bool.noConfusion (hp.symm.trans hq)

theorem share_no_not_before (M : Model) {w : ℕ} (onlyOne : notCount M = 1)
    (after : ∃ j ∈ live M, w < 10 + j ∧ M.op j = 3) :
    ∀ k ∈ live M, 10 + k ≤ w → M.op k ≠ 3 := by
  obtain ⟨j, hj, above, neg⟩ := after
  intro k hk below negK
  let gates := (live M).filter fun i => decide (M.op i = 3)
  have len : gates.length = 1 := onlyOne
  obtain ⟨i, singleton⟩ := List.length_eq_one_iff.mp len
  have mem (p : ℕ) (liveP : p ∈ live M) (negP : M.op p = 3) : p = i := by
    have h : p ∈ gates := List.mem_filter.mpr ⟨liveP, by simp [negP]⟩
    simpa [singleton] using h
  have eq := (mem j hj neg).trans (mem k hk negK).symm
  omega

theorem share_changed_at (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w v out a b : ℕ} (off : ∀ z, z ≠ w → (uses M).count z ≤ 1)
    (positive : path M (v, true) (out, true)) (negative : path M (v, true) (out, false))
    {bit t : Bool} (walk : Relation.ReflTransGen (changedStep M a b) (v,bit) (out,t)) :
    observed M w a ≠ observed M w b := by
  obtain ⟨beyond, s, pref⟩ := share_binate_prefix M valid form off positive negative
  obtain ⟨q, touch⟩ := share_retag_prefix M pref bit
  intro equal
  have avoiding {x y : ℕ × Bool} (p : Relation.ReflTransGen (changedStep M a b) x y) :
      stoppedPath M w x y := by
    induction p with
    | refl => exact .refl
    | @tail x' y' before edge ih =>
      apply ih.tail
      refine ⟨?_, edge.1⟩
      intro atWire
      exact edge.2.1 (by simpa only [atWire] using equal)
  exact stopped_blocked M valid form off rfl beyond touch (avoiding walk)

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def Binate (M : Model) (w : ℕ) : Prop :=
  path M (w, true) (16, true) ∧ path M (w, true) (16, false)

theorem forget_change (M : Model) {a b : ℕ} {p q : ℕ × Bool}
    (h : Relation.ReflTransGen (changedStep M a b) p q) : path M p q := by
  induction h with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail last.1

theorem row_changed_route (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (a b v : Fin 5) (absent : b.val ∉ raws M)
    (h : table a v ≠ table b v) :
    a.val ∈ raws M ∧ Relation.ReflTransGen
      (changedStep M (Promise.repRow 5 a v) (Promise.repRow 5 b v))
      (a.val, true) (16, table a v) := by
  have out : observed M 16 (Promise.repRow 5 a v) ≠ observed M 16 (Promise.repRow 5 b v) := by
    simpa only [output_value M valid form] using h
  obtain ⟨w, hw, diff, walk⟩ := change_path M valid form (row_mem a v) (row_mem b v) 16
    (Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩) out
  have wb : w ≠ b.val := fun e => absent (e ▸ hw)
  have wa : w = a.val := by
    by_contra hwa
    apply diff
    rw [Promise.repRow_testBit a.isLt, Promise.repRow_testBit b.isLt]
    simp [hwa, wb]
  subst w
  have one : (Promise.repRow 5 a v).testBit a.val = true := by
    rw [Promise.repRow_testBit a.isLt]
    simp
  exact ⟨hw, by simpa only [one, output_value M valid form] using walk⟩

theorem column_changed_route (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (u a b : Fin 5) (absent : 5 + b.val ∉ raws M)
    (h : table u a ≠ table u b) :
    5 + a.val ∈ raws M ∧ Relation.ReflTransGen
      (changedStep M (Promise.repRow 5 u a) (Promise.repRow 5 u b))
      (5 + a.val, true) (16, table u a) := by
  have out : observed M 16 (Promise.repRow 5 u a) ≠ observed M 16 (Promise.repRow 5 u b) := by
    simpa only [output_value M valid form] using h
  obtain ⟨w, hw, diff, walk⟩ := change_path M valid form (row_mem u a) (row_mem u b) 16
    (Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩) out
  have wb : w ≠ 5 + b.val := fun e => absent (e ▸ hw)
  have wa : w = 5 + a.val := by
    by_contra hwa
    apply diff
    rw [Promise.repRow_testBit u.isLt, Promise.repRow_testBit u.isLt]
    simp [hwa, wb]
  subst w
  have one : (Promise.repRow 5 u a).testBit (5 + a.val) = true := by
    rw [Promise.repRow_testBit u.isLt]
    simp
  exact ⟨hw, by simpa only [one, output_value M valid form] using walk⟩

theorem binate_row (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (a b lo hi : Fin 5) (absent : b.val ∉ raws M)
    (alo : table a lo = true) (blo : table b lo = false)
    (ahi : table a hi = false) (bhi : table b hi = true) : Binate M a.val := by
  have rise := (row_changed_route M valid form a b lo absent (by simp [alo, blo])).2
  have fall := (row_changed_route M valid form a b hi absent (by simp [ahi, bhi])).2
  exact ⟨by simpa only [alo] using forget_change M rise,
    by simpa only [ahi] using forget_change M fall⟩

theorem binate_col (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (a b lo hi : Fin 5) (absent : 5 + b.val ∉ raws M)
    (alo : table lo a = true) (blo : table lo b = false)
    (ahi : table hi a = false) (bhi : table hi b = true) : Binate M (5 + a.val) := by
  have rise := (column_changed_route M valid form lo a b absent (by simp [alo, blo])).2
  have fall := (column_changed_route M valid form hi a b absent (by simp [ahi, bhi])).2
  exact ⟨by simpa only [alo] using forget_change M rise,
    by simpa only [ahi] using forget_change M fall⟩

private theorem col_witness : ∀ b : Fin 5, ∃ a lo hi : Fin 5,
    table lo a = true ∧ table lo b = false ∧ table hi a = false ∧ table hi b = true := by decide

theorem some_binate (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (small : (raws M).card ≤ 9) : ∃ w, Binate M w := by
  by_cases leftMissing : ∃ a : Fin 5, a.val ∉ raws M
  · obtain ⟨b, hb⟩ := leftMissing
    obtain ⟨a, hi, lo, bhi, ahi, blo, alo⟩ := mixed_rows b
    exact ⟨a.val, binate_row M valid form a b lo hi hb alo blo ahi bhi⟩
  · have rightMissing : ∃ b : Fin 5, 5 + b.val ∉ raws M := by
      by_contra noRight
      have l : leftUsed M = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra ha
          exact leftMissing ⟨a, ha⟩⟩
      have r : rightUsed M = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro b
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hb
          exact noRight ⟨b, hb⟩⟩
      have size := raw_count M
      rw [l, r] at size
      have c : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
      omega
    obtain ⟨b, hb⟩ := rightMissing
    obtain ⟨a, lo, hi, alo, blo, ahi, bhi⟩ := col_witness b
    exact ⟨5 + a.val, binate_col M valid form a b lo hi hb alo blo ahi bhi⟩

theorem necessary_not (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) : 1 ≤ notCount M := by
  have d := distinct_budget M valid form
  have t := List.toFinset_card_le (uses M)
  have s := read_sum M
  have l := gate_budget M
  obtain ⟨w, h⟩ := some_binate M valid form (by omega)
  by_contra none
  have noFlip (j : ℕ) (hj : j ∈ live M) : M.op j ≠ 3 := by
    intro neg
    have mem : j ∈ (live M).filter (fun k => decide (M.op k = 3)) :=
      List.mem_filter.mpr ⟨hj, by simp [neg]⟩
    have nz := List.length_pos_of_mem mem
    change 0 < notCount M at nz
    omega
  have bad : true = false := same_sign_before M valid form h.2 (fun j hj _ => noFlip j hj)
  cases bad

private theorem left_three : ∀ S : Finset (Fin 5), S.card = 3 →
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table a c = table b c) →
    (3 : Fin 5) ∉ S ∧ (4 : Fin 5) ∉ S := by decide

private theorem right_three : ∀ S : Finset (Fin 5), S.card = 3 →
    (∀ a b : Fin 5, a ∉ S → b ∉ S → ∀ c : Fin 5, table c a = table c b) →
    ∀ v ∈ S, ∃ b ∉ S, ∃ lo hi : Fin 5, table lo v = true ∧ table lo b = false ∧
      table hi v = false ∧ table hi b = true := by decide

theorem six_binate (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) (six : (raws M).card = 6) :
    (3 : ℕ) ∉ raws M ∧ (4 : ℕ) ∉ raws M ∧ Binate M 0 ∧ Binate M 1 ∧
      (∀ v ∈ rightUsed M, Binate M (5 + v.val)) := by
  have both := each_shore M valid form
  have total := raw_count M
  obtain ⟨h3, h4⟩ := left_three (leftUsed M) (by omega) (by
    intro a b ha hb c
    exact absent_rows M valid form a b (by simpa [leftUsed] using ha)
      (by simpa [leftUsed] using hb) c)
  have a3 : (3 : ℕ) ∉ raws M := by simpa [leftUsed] using h3
  have a4 : (4 : ℕ) ∉ raws M := by simpa [leftUsed] using h4
  refine ⟨a3, a4, ?_, ?_, ?_⟩
  · exact binate_row M valid form 0 3 3 0 a3 (by decide) (by decide) (by decide) (by decide)
  · exact binate_row M valid form 1 3 3 2 a3 (by decide) (by decide) (by decide) (by decide)
  · intro v mem
    obtain ⟨b, hb, lo, hi, alo, blo, ahi, bhi⟩ := right_three (rightUsed M) (by omega) (by
      intro a b ha hb c
      exact absent_columns M valid form a b (by simpa [rightUsed] using ha)
        (by simpa [rightUsed] using hb) c) v mem
    exact binate_col M valid form v b lo hi (by simpa [rightUsed] using hb) alo blo ahi bhi

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

private theorem source_live_or_raw (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w : ℕ} (used : w ∈ uses M) :
    w ∈ raws M ∨ (10 ≤ w ∧ w - 10 ∈ live M) := by
  by_cases raw : w < 10
  · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr used, raw⟩)
  · obtain ⟨j, liveGate, reads⟩ := List.mem_flatMap.mp used
    exact Or.inr ⟨by omega, (reads_previous M valid form liveGate reads).2 (by omega)⟩

private theorem used_row_bit {M : Model} {c : Fin 5} {v : ℕ}
    (omitted : (3 : ℕ) ∉ raws M) (used : v ∈ raws M)
    (changed : (Promise.repRow 5 0 c).testBit v ≠ (Promise.repRow 5 3 c).testBit v) :
    (Promise.repRow 5 0 c).testBit v = true := by
  have neThree : v ≠ 3 := fun eq => omitted (eq ▸ used)
  rw [Promise.repRow_testBit (by decide : (0 : ℕ) < 5),
      Promise.repRow_testBit (by decide : (3 : ℕ) < 5)] at changed
  rw [Promise.repRow_testBit (by decide : (0 : ℕ) < 5)]
  by_cases zero : v = 0
  · simp [zero]
  · exfalso
    exact changed (by simp [zero, neThree])

private theorem shared_value_on_row_zero (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {w : ℕ} (used : w ∈ uses M) (omitted : (3 : ℕ) ∉ raws M)
    (noFlip : ∀ j ∈ live M, 10 + j ≤ w → M.op j ≠ 3)
    (c : Fin 5)
    (changed : observed M w (Promise.repRow 5 0 c) ≠ observed M w (Promise.repRow 5 3 c)) :
    observed M w (Promise.repRow 5 0 c) = true := by
  obtain ⟨v, hv, bitChanged, walk⟩ := change_path M valid form (row_mem 0 c) (row_mem 3 c) w
    (source_live_or_raw M valid form used) changed
  have route : path M (v, (Promise.repRow 5 0 c).testBit v)
      (w, observed M w (Promise.repRow 5 0 c)) := forget_change M walk
  have same := same_sign_before M valid form route noFlip
  exact same.symm.trans (used_row_bit omitted hv bitChanged)

private theorem column_of_change {v : ℕ}
    (changed : (Promise.repRow 5 0 0).testBit v ≠ (Promise.repRow 5 0 3).testBit v) :
    5 ≤ v := by
  by_contra notCol
  rw [Promise.repRow_testBit (by decide : (0 : ℕ) < 5),
      Promise.repRow_testBit (by decide : (0 : ℕ) < 5)] at changed
  have notFive : v ≠ 5 + 0 := by omega
  have notEight : v ≠ 5 + 3 := by omega
  exact changed (by simp [notFive, notEight])

private theorem output_live (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) : (16 : ℕ) ∈ raws M ∨ (10 ≤ 16 ∧ 16 - 10 ∈ live M) :=
  Or.inr ⟨by decide, (live_iff M 6).mpr ⟨by decide, output_active M valid form⟩⟩

private theorem repeat_of_binate (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) {v : ℕ} (mixed : Binate M v) :
    (uses M).toFinset.card < (uses M).length := by
  by_contra noRepeat
  have eq : (uses M).toFinset.card = (uses M).length :=
    Nat.le_antisymm (List.toFinset_card_le _) (by omega)
  have clean : (uses M).Nodup := by
    change (↑(uses M) : Multiset ℕ).Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp eq
  have atMostOne := List.nodup_iff_count_le_one.mp clean
  have rightUnique : Relator.RightUnique (step M) := by
    intro a b c left right
    exact unique_step M (atMostOne a.1) left right
  have same := unique_sign M valid form rightUnique mixed.1 mixed.2 rfl
  exact Bool.noConfusion (congrArg Prod.snd same)

theorem exclude_model (M : Model) (valid : Valid 10 7 target (· ∈ rows) M)
    (form : NF 10 7 M) : False := by
  have notLower : 1 ≤ notCount M := necessary_not M valid form
  have rawUpper : (raws M).card ≤ 7 := by
    have h₁ := gate_budget M
    have h₂ := read_sum M
    have h₃ := distinct_budget M valid form
    have h₄ := List.toFinset_card_le (uses M)
    omega
  obtain ⟨r, mixed⟩ := some_binate M valid form (by omega)
  have reuse := repeat_of_binate M valid form mixed
  obtain ⟨six, _, one, extra⟩ := size_and_reuse M valid form (raw_lower M valid form) notLower reuse
  obtain ⟨w, twice, off⟩ := one_repeat (uses M) extra
  have used : w ∈ uses M := List.count_pos_iff.mp (by omega)
  obtain ⟨omitted, _, rowMixed, _, columnsMixed⟩ := six_binate M valid form six
  have after := share_binate_not_after M valid form off rowMixed.1 rowMixed.2
  have noFlip := share_no_not_before M one after
  have on (c : Fin 5) (diff : table 0 c ≠ table 3 c) : observed M w (Promise.repRow 5 0 c) = true := by
    obtain ⟨_, route⟩ := row_changed_route M valid form 0 3 c omitted diff
    have changed := share_changed_at M valid form off rowMixed.1 rowMixed.2 route
    exact shared_value_on_row_zero M valid form used omitted noFlip c changed
  have diff : observed M 16 (Promise.repRow 5 0 0) ≠ observed M 16 (Promise.repRow 5 0 3) := by
    have low : observed M 16 (Promise.repRow 5 0 0) = false :=
      (output_value M valid form 0 0).trans (by decide)
    have high : observed M 16 (Promise.repRow 5 0 3) = true :=
      (output_value M valid form 0 3).trans (by decide)
    intro equal
    exact Bool.false_ne_true (low.symm.trans (equal.trans high))
  obtain ⟨v, raw, bitDiff, route⟩ :=
    change_path M valid form (row_mem 0 0) (row_mem 0 3) 16 (output_live M valid form) diff
  have lower := column_of_change bitDiff
  have upper := (Finset.mem_filter.mp raw).2
  let c : Fin 5 := ⟨v - 5, by omega⟩
  have address : 5 + c.val = v := by dsimp [c]; omega
  have active : c ∈ rightUsed M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, address.symm ▸ raw⟩
  have colMixed : Binate M v := address ▸ columnsMixed c active
  have different := share_changed_at M valid form off colMixed.1 colMixed.2 route
  exact different ((on 0 (by decide)).trans (on 3 (by decide)).symm)




end PEqualNP.Outside.L_meta_61003_aux

theorem PEqualNP.Outside.L_meta_61003 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7573372 : ℕ).testBit (5 * u.val + v.val)) C) := by
  rintro ⟨C, legal, size, rep⟩
  obtain ⟨M, valid, form⟩ := PEqualNP.Outside.L_meta_61003_aux.normalize C legal size rep
  exact PEqualNP.Outside.L_meta_61003_aux.exclude_model M valid form
