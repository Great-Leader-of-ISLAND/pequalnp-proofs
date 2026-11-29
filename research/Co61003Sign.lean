import PEqualNP.Co61003Cone

namespace Co61003Cone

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
  | tail prior next ih =>
    have order := step_increases M valid form next
    obtain ⟨j, liveGate, _, dst, nextSign⟩ := next
    have gateBound : 10 + j ≤ b.1 := by omega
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

#print axioms change_path
#print axioms unique_sign
end Co61003Cone
