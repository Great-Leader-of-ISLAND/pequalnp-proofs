import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_129409__k12

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 4574021631112934768
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix

namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 256 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-256]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 128-1]?.getD 0 :: extras dictionary k (v/128)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
open SixInputPrefix SixInputCompact MorningSuffix
namespace FrontierProof
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[], #[0x2e18714,0x2eb2820,0x3eeaa28,0x16b,0x920010,0x710020,0xf34920,0x67,0x6b,0x14b,0x57,0x147,0x163,0x37,0x127,0xb7,0x97,0x8b,0x283,0x93,0x4f,0x20b,0x12b,0x213,0x4b,0x10f,0x193,0xaf,0x2f,0x10b,0x223,0x23,0x113,0x107,0x53,0x83,0x143,0x17,0x13,0x27,0xa7,0x47,0x87,0x2e38714,0x37cc328,0x120010,0x714120,0x63,0x33,0x123,0xb3,0xd3,0x203,0x2b,0x714920,0x7,0xb,0x2e98714,0xc3,0x43,0xf,0x8f,0x183,0x1b,0x103,0x3b,0xab,0xa3,0x7141c4,0x3ee8b28,0x37c4120,0x29,0x51,0x99,0x91,0x1d,0xd,0x19,0x27cc328,0x2eeaa28,0x25,0x7cc328,0xfe8b28,0x15]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr0 : Array State := #[⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],9,2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 (j : Nat) : Option State := if j < arr0.size then arr0[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr1 : Array State := #[⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],9,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],8,2⟩,
⟨[0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],8,2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 (j : Nat) : Option State := if j < arr1.size then arr1[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr2 : Array State := #[⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],8,1⟩,
⟨[0x505050505050505,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafa00000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],7,2⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],7,2⟩,
⟨[0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xfff0fff0fff0fff0,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xffff000000000000,0xffffffff00000000],7,2⟩,
⟨[0x55555555,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],8,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffffaaaaaaaa],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000],7,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],7,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff000000000000],7,2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 (j : Nat) : Option State := if j < arr2.size then arr2[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr3 : Array State := #[⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff0000000000,0xfff0fff0fff0fff0,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffffaaaaaaaa],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafaf0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff000000000000],7,1⟩,
⟨[0x505050505050505,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],7,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,2⟩,
⟨[0x55555555,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffffaaaaaaaa],6,2⟩,
⟨[0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000],6,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff000000000000],6,2⟩,
⟨[0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,2⟩,
⟨[0xf5f0f5f0f5f0f5f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,2⟩,
⟨[0x55555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],6,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaa00000000,0xffaaffaaffaaffaa],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff000000000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff000000000000],6,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffff0000ffff0000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaa00000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff000000000000],6,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xfff0fff0fff0fff0,0xffff000000000000],6,2⟩,
⟨[0x55555555,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],7,1⟩,
⟨[0x50505050f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffaaffaaaaaaaaaa,0xffffffff00000000],6,2⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],6,2⟩,
⟨[0x55005555555555,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],7,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],6,2⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 (j : Nat) : Option State := if j < arr3.size then arr3[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr4 : Array State := #[⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffff0000ffff0000],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaa00000000,0xffaaffaaffaaffaa],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff000000000000],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff000000000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffff0000ffff0000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaa00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff000000000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff0000000000,0xfff0fff0fff0fff0,0xffff000000000000],6,1⟩,
⟨[0xf0a0f0a0a0a0a0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffaaffaaaaaaaaaa,0xffffffff00000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],6,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],6,1⟩,
⟨[0x3f2a3f2a3f2a3f2a,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff0000ffff0000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xff00ff00ff00ff00,0xffff000000000000],6,1⟩,
⟨[0x3f7f3f7f3f7f3f7f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],5,2⟩,
⟨[0x55555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaa00000000,0xffaaffaaffaaffaa],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff000000000000],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff000000000000],5,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffff0000ffff0000],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaa00000000],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff000000000000],5,2⟩,
⟨[0x55555555,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],6,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffaaffaaaaaaaaaa,0xffffffff00000000],5,2⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,2⟩,
⟨[0x55005555555555,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,2⟩,
⟨[0x55555555,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,2⟩,
⟨[0xf5f0f5f0f5f0f5f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],6,1⟩,
⟨[0xf5f0f5f0f5f0f5f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],6,1⟩,
⟨[0x55555555,0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,2⟩,
⟨[0x55555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],6,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff000000000000],5,2⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],6,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],5,2⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],6,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaaaaaaaaaa],5,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xfffaf0f0f0f0f0f0],5,2⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xf0f5f0f5f5f5f5f5,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],6,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xf0f5f0f5f5f5f5f5,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffffffff00000000],6,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],6,1⟩,
⟨[0x55005555555555,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],6,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 (j : Nat) : Option State := if j < arr4.size then arr4[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr5 : Array State := #[⟨[0xf0a0f0a0f0a0f0a,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffff000000000000,0xffffffff00000000],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffff0000ffff0000],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaa00000000],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffff000000000000],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],5,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffff000000000000],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaaaaaaaaaa],5,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffaaffaa00000000,0xfffaf0f0f0f0f0f0],5,1⟩,
⟨[0xf0a0f0a0a0a0a0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,1⟩,
⟨[0x3f2a3f2a3f2a3f2a,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0x3f2a3f2a3f2a3f2a,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff0000ffff0000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaa00000000,0xffaaffaaffaaffaa],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffff0000ffff0000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaa00000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff000000000000],5,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],6,0⟩,
⟨[0x3f2a3f2a2a2a2a2a,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffaaffaaaaaaaaaa,0xffffffff00000000],5,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],6,0⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,1⟩,
⟨[0x3f7f3f7f3f7f3f7f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0x3f7f3f7f3f7f3f7f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffff00000000],5,1⟩,
⟨[0x55555555,0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],4,2⟩,
⟨[0x55555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff000000000000],4,2⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],5,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa],4,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],4,2⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],5,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaaaaaaaaaa],4,2⟩,
⟨[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xfffaf0f0f0f0f0f0],4,2⟩,
⟨[0x55005555555555,0xc0d5c0d5d5d5d5d5,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],5,1⟩,
⟨[0xc0d5c0d5d5d5d5d5,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000],5,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffffffff00000000],5,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,1⟩,
⟨[0x55005555555555,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],5,1⟩,
⟨[0x55555555,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0xf5f0f5f0f5f0f5f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],5,1⟩,
⟨[0x55555555,0xcccccccccccccccc,0xf0a0f0a0f0a0f0a0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],5,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaffaaffaa],5,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],4,2⟩,
⟨[0x50f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa],5,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000],5,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xfffaf0f0f0f0f0f0],4,2⟩,
⟨[0x50f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000],5,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xf0f5f0f5f5f5f5f5,0xff00ff00ff00ff00,0xffff000000000000],5,1⟩,
⟨[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xf0f5f0f5f5f5f5f5,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 (j : Nat) : Option State := if j < arr5.size then arr5[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr6 : Array State := #[⟨[0xf0a0f0a0f0a0f0a,0xcc88cc88cc88cc88,0xf0f0f0f0f0f0f0f0,0xffff000000000000,0xffffffffaaaaaaaa],4,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffff000000000000],4,1⟩,
⟨[0xf0a0f0a0f0a0f0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaaaaaaaaa],4,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0xf0f0f0f0f0f0f0f,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0x3f2a3f2a3f2a3f2a,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],4,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffff000000000000],4,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,0⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff0000ffff0000],5,0⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa],4,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaa00000000,0xffff0000ffff0000],5,0⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000,0xffaaffaaaaaaaaaa],4,1⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffaaffaa00000000,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0x55005555555555,0x3f2a3f2a2a2a2a2a,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],5,0⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa0000aaaa0000,0xffffffff00000000],5,0⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],5,0⟩,
⟨[0x3f2a3f2a2a2a2a2a,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],4,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],5,0⟩,
⟨[0x55555555,0x3f7f3f7f3f7f3f7f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff0000ffff0000,0xffffffff00000000],5,0⟩,
⟨[0x3f7f3f7f3f7f3f7f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000,0xffffffffaaaaaaaa],4,1⟩,
⟨[0x55555555,0xc080c080c080c080,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],4,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],4,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaffaaffaa],4,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],3,2⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000],4,1⟩,
⟨[0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xfffaf0f0f0f0f0f0],3,2⟩,
⟨[0x55005555555555,0xc0d5c0d5d5d5d5d5,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],4,1⟩,
⟨[0xc0d5c0d5d5d5d5d5,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xffff000000000000],4,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0x50f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa],4,1⟩,
⟨[0x55005555555555,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfffaf0f0f0f0f0f0],4,1⟩,
⟨[0x50f0f0f0f0f0f,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa],4,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 (j : Nat) : Option State := if j < arr6.size then arr6[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr7 : Array State := #[⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],4,0⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xffaa000000000000,0xffaaffaaffaaffaa],4,0⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],3,1⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffaa000000000000],4,0⟩,
⟨[0x3f3f3f3f3f3f3f3f,0xff00ff00ff00ff00,0xffaaffaaaaaaaaaa,0xfffaf0f0f0f0f0f0],3,1⟩,
⟨[0x55005555555555,0x3f2a3f2a2a2a2a2a,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff000000000000],4,0⟩,
⟨[0x55555555,0x3f7f3f7f3f7f3f7f,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0xffff000000000000],4,0⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],3,1⟩,
⟨[0x55005555555555,0xc0c0c0c0c0c0c0c0,0xff00ff00ff00ff00,0xfffaf0f0f0f0f0f0],3,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 (j : Nat) : Option State := if j < arr7.size then arr7[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def arr8 : Array State := #[⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xffaaffaaffaaffaa,0xfffaf0f0f0f0f0f0],3,0⟩,
⟨[0x55005555555555,0x3f3f3f3f3f3f3f3f,0xff00ff00ff00ff00,0xfffaf0f0f0f0f0f0],3,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 (j : Nat) : Option State := if j < arr8.size then arr8[j]? else none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at9 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound9 : ∀ j t, at9 j = some t → ¬Possible full target t := by intro j t h; contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g8_0 : chunk book at8 at9 0 0 2 0x1a6009 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe8 : SafeN at8 0 2 := (chunkSafe sound9 g8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ j t, at8 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 2
  · exact safe8 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr8.size := h
    simp [at8,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : chunk book at7 at8 0 0 4 0x801a600004e9800013a6009 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_4 : chunk book at7 at8 0 4 4 0x1001001801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_8 : chunk book at7 at8 0 8 1 0x801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 9 := (appendSafe (appendSafe (chunkSafe sound8 g7_0) (chunkSafe sound8 g7_4)) (chunkSafe sound8 g7_8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 9
  · exact safe7 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr7.size := h
    simp [at7,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : chunk book at6 at7 0 0 4 0xa9809a98090019b809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_4 : chunk book at6 at7 0 4 4 0x2980269800013a6009001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : chunk book at6 at7 0 8 4 0x1802a600404e9801002076a600b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_12 : chunk book at6 at7 0 12 4 0x1802a00e00380180d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : chunk book at6 at7 0 16 4 0x1801800d00780002816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_20 : chunk book at6 at7 0 20 4 0xe0080d001c00f003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_24 : chunk book at6 at7 0 24 4 0x5007040210501013c00603a5a9700e01027 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_28 : chunk book at6 at7 0 28 4 0x40049ba5a04f803001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_32 : chunk book at6 at7 0 32 1 0x82009 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 33 := (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe sound7 g6_0) (chunkSafe sound7 g6_4)) (appendSafe (chunkSafe sound7 g6_8) (chunkSafe sound7 g6_12))) (appendSafe (appendSafe (chunkSafe sound7 g6_16) (chunkSafe sound7 g6_20)) (appendSafe (chunkSafe sound7 g6_24) (chunkSafe sound7 g6_28)))) (chunkSafe sound7 g6_32))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 33
  · exact safe6 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr6.size := h
    simp [at6,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : chunk book at5 at6 0 0 4 0x20068f8009c01f9c0099b809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_4 : chunk book at5 at6 0 4 4 0x9ba5c9b80096a8c0ee0065400649b80c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : chunk book at5 at6 0 8 4 0x2006a0018139b80401a5c96a700ee6e9726e00a5a9c03b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_12 : chunk book at5 at6 0 12 4 0xa600a04e909ba6e9c2700c60038a426e932089c035 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : chunk book at5 at6 0 16 4 0x4a9804018ca600e05f24c8fa4c8f80a9c2701269802813 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_20 : chunk book at5 at6 0 20 4 0x180580ea600c04e9803013a60120501d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : chunk book at5 at6 0 24 4 0x440e01f002c0f01c0e05b1f01380680e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_28 : chunk book at5 at6 0 28 4 0x302403640380fc4991f4ec060452647d384e0100d180780e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : chunk book at5 at6 0 32 4 0xaa5c9725a0a02da82603e801680980f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_36 : chunk book at5 at6 0 36 4 0x2e0400fb00e03e5c9702c9680c0c6768fa3e9323e0aa3e8f84f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : chunk book at5 at6 0 40 4 0xd032a220a820180df20580fc25a9725c052560df09702e9725a04837 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_44 : chunk book at5 at6 0 44 4 0x380166e9ba6e9ba6e9ba700d84fd81c03f48220c8281a80037 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : chunk book at5 at6 0 48 4 0x24c932709324c9302a9304fb02403f28f82c9ba3e0e02010720780f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_52 : chunk book at5 at6 0 52 4 0x9324c9323e0ea709302e930599326e932709324c9324c9c02c9306d9302a04e3e9c013 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_56 : chunk book at5 at6 0 56 4 0x341003e82808a90379303e9c26e9323e0ca4c13e6e0f25a07700f25c0e806a8837 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_60 : chunk book at5 at6 0 60 3 0x138499264e11f063374dd264dc13c082010 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 63 := (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe sound6 g5_0) (chunkSafe sound6 g5_4)) (appendSafe (chunkSafe sound6 g5_8) (chunkSafe sound6 g5_12))) (appendSafe (appendSafe (chunkSafe sound6 g5_16) (chunkSafe sound6 g5_20)) (appendSafe (chunkSafe sound6 g5_24) (chunkSafe sound6 g5_28)))) (appendSafe (appendSafe (appendSafe (chunkSafe sound6 g5_32) (chunkSafe sound6 g5_36)) (appendSafe (chunkSafe sound6 g5_40) (chunkSafe sound6 g5_44))) (appendSafe (appendSafe (chunkSafe sound6 g5_48) (chunkSafe sound6 g5_52)) (appendSafe (chunkSafe sound6 g5_56) (chunkSafe sound6 g5_60)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 63
  · exact safe5 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr5.size := h
    simp [at5,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : chunk book at4 at5 0 0 4 0x18034980bd4ed234dc044993b4dd264dd3b47c38e0123e8f8009c03480091a4691a469ba4c9ba3e91a7e8f879 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_4 : chunk book at4 at5 0 4 4 0x423e9ba3e8fa709da3e9ba3e92a3e9da5c9c25a9b80e012708fa3e96a6e8fa4c8fa7e44ba6e9726e00a5aa303fe9ba5c9ba5c9b80096a8c14f0049d8029302b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : chunk book at4 at5 0 8 4 0x26e9726e0301096a4c1166e028120525c96a4c1165374b937011374b92d4e02a426e9726e9726e01a5a9c054 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_12 : chunk book at4 at5 0 12 4 0x626ea526ea426e932089c0549ba5c9b8160425a93045b4ed264dc11580693018 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : chunk book at4 at5 0 16 4 0xe521484dd374e13808137499374dd374e1374dd254e031cdd474ed3747d0449822e01aa3a6e8fa0893040 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_20 : chunk book at4 at5 0 20 4 0x20a623ea581e91a4691a469305f9ba0c9b8108fa089ba6e9324c9306dc47d3b4dd3b49d3b48d064e0084ed374ec0e4e1374dd1f495264ed304e13b4ed044dd3b4993b4d49d626ea526ea426e932089c054 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : chunk book at4 at5 0 24 4 0xaa4c8f8229da3e932760824c9c069aa3e9da980902d9d8288fa768fa3e9da9609a4c9c06d930249324c930228fa4c8fa3e9323e07a709c095 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_28 : chunk book at4 at5 0 28 4 0xc82c8fa3ea682dca3e8fa3e08f09da468f82e8fa3e9da4c9c05fb29809019 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : chunk book at4 at5 0 32 4 0xfa768fa3e8f8240f0418fa3e0e82e9323e9d8388fa76090369323e9c2700d0a99d8099c2709c24c8fa3e08a709c059 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_36 : chunk book at4 at5 0 36 4 0x11a5c9725c96842958428c224b92e4b92d08021428f84091a4691a4691a4691a461aa709c270932700b24c9d83e0ea709c077 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : chunk book at4 at5 0 40 4 0x1425c9704e9725a09842952e4b92e0992d048214a9323e9324c11a3e1223e9725c9723e96a3e0889c8fa3e122768fa3e9323e9da3e8fa3e1123e8f895 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_44 : chunk book at4 at5 0 44 4 0x2b4182a41905410170852a5c9725c9682c95842952e4b92e4b4154ac215014a5c9725c968289584c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : chunk book at4 at5 0 48 4 0x1374dc2e4dd374dd374dd374dd374dd380b445ce1384dd384ed3b091384e13b4e036c7d06419054101940022d61620c8320a820308004c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_52 : chunk book at4 at5 0 52 4 0xc9370991f07817569323e8f84a8fa4c93276a20621727682a76822760e8b0ad060c1064150407021621523e1823e1326e8f85e0d060 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : chunk book at4 at5 0 56 4 0xd12e47d38049384e1384e13808d260cd264b9264b8074b5264b04fc99260cd2649938499264992649926089261172a881920a8203e80842 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_60 : chunk book at4 at5 0 60 4 0x24c9124c9da4c9823e9324c9fa601aa4c8f8669323e9824c9d8489323e9da3e8fa60436701186a9725c968689604fd52649822049a2769301a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : chunk book at4 at5 0 64 4 0x9c2709c0701424c9724c1ba4c9701296a4c960959324c9306e9324c9324c9323e932709304e930959324c1b24c9ba4c9c24c9324c9324c9324c9c04c930a99c2709c2709c2709c27012a4c9724c9724c1b01096a4c960bd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_68 : chunk book at4 at5 0 68 4 0xec2c0f1064140d53d00099384e1380ed380ad260e926511264140c411265144fc99260e92649926499384dd2647c2a49840f0148729725c0529c9584c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : chunk book at4 at5 0 72 4 0x24c930749324c9324c932709ba4c8f8609308bf9384e1264993847c214dd37495374dd254dd3747d37495374dd254dd374e135499370b9374e03d4e13749486fa9ba6e9ba4c9b838 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_76 : chunk book at4 at5 0 76 2 0x26e8fa3e9ba6e8fa3e9ba4c8f86c9c2701926e9326e9ba3e9ba6e3464c930749ba4c9324c9c24c9aa6e9324c1b26e9324c9ba4a9ba4c9323e9827018a4c1f24c9324c9a93f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 78 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe sound5 g4_0) (chunkSafe sound5 g4_4)) (appendSafe (chunkSafe sound5 g4_8) (chunkSafe sound5 g4_12))) (appendSafe (appendSafe (chunkSafe sound5 g4_16) (chunkSafe sound5 g4_20)) (appendSafe (chunkSafe sound5 g4_24) (chunkSafe sound5 g4_28)))) (appendSafe (appendSafe (appendSafe (chunkSafe sound5 g4_32) (chunkSafe sound5 g4_36)) (appendSafe (chunkSafe sound5 g4_40) (chunkSafe sound5 g4_44))) (appendSafe (appendSafe (chunkSafe sound5 g4_48) (chunkSafe sound5 g4_52)) (appendSafe (chunkSafe sound5 g4_56) (chunkSafe sound5 g4_60))))) (appendSafe (appendSafe (chunkSafe sound5 g4_64) (chunkSafe sound5 g4_68)) (appendSafe (chunkSafe sound5 g4_72) (chunkSafe sound5 g4_76))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 78
  · exact safe4 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr4.size := h
    simp [at4,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : chunk book at3 at4 0 0 4 0x23e0423e9ba3e8fa708fa3e03a768fa6e8fa4a8fa76972709da3e9ba3e92a3e9da5c9c25a9b80a00a708fa3e96a6e8fa4c8fa7e667276a026e02a5c93280a026ea0254a02809724ca026ea0254a02800024ca028096a809ba6ea0280a028c8fa3e5860069d80400a7693280a0276a0274932809ba80a0000a026e9326e9da3ea02608fa3e4466e9ba6e9ba6e9ba469ba6e9ba6e9ba789ba6e9c26e9da6e9b8c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_4 : chunk book at3 at4 0 4 4 0x1a062769ba809da809d26ea026ea02809c24ca0260a026e9326e9c26ea024a8fa3e422d3b4dd1f4ec074ed2648d3b4dd3b49d1f4ed234b9264b537018044993b4ed2d4dd374dd3b47d3b4c11f47cac5a769ba769724c91a6e9726e01a809b8109da4c96a4c2ba46052769ba7693a7691a5c932769ba7693a769da460124c9da6e04a5c932769da5a9ba6e9ba768fa769823e8f967 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : chunk book at3 at4 0 8 4 0x110393b4ed37419384dd38035374dd3747d264112614b148d3751d264ed3751d3b4e1374ed3b4dd3747d0449857c1234dd234a523501064993b48d3703d47499374dd3b49d3b47d234bd2648d23411374dd3748d1f48d2247d1f2c7c9ba5c9ba5c9b8189ba6e0423e9325a93086 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_12 : chunk book at3 at4 0 12 4 0x26e9ba6e9ba6e9ba6e9ba469ba6e9ba6e9ba789ba6e9ba6e9c2769b8db9c2709ba709c26e9c26e9c2789c24c8326e9ba6e9da7603a709ba709c2089ba6e9ba709ba7092a3e8f9499ba6e9e26e9ba6e0926e9ba6e9326e9ba789ba6e9ba6e9c26e9ba6e9ba703be6e9b8249ba6e9ba4c9326e9ba6e9c26e9ba6e92a6e9c0b3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : chunk book at3 at4 0 16 4 0x2709c2709ba709e2709320c9ba6e9ba700901c9c24c9aa6e9ba6e9182c0aa709ba709c2089ba6e9ba709ba7092a3e9b97bb2469ba0c9da6e832769c26e9c2769ba6e0423e8226e9ba4c9324c35e769d82a07a3e9da6e9da4e9da46832700a2769ba7693a7691a0c9c0109da6e9d8269c26e9ba3e92a4c9da609c2769da089ba76932769a9b79ba909ba7691a089ba3e8f859 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_20 : chunk book at3 at4 0 20 4 0x9c2709aa709c2709c2709c24c88a709c270102709c276932709323e8f8309c27040fe0f2760ea700e23e8fa3ea02869c2768fa80a0270a0280a02929c280a02769da80a024c9c1278f8368f8340ca3e9da3e9da3e0c2768fa769d23e9da3ea1a768fa769d23ea0280a002ea02769da769826a9da7659e3e8fa3e9ba768fa6e8fa70932769ba6e9326e9ba709ba3e92a6e9b8db = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : chunk book at3 at4 0 24 4 0x4e8f84c91a4691a469725ca025ca025ca025aa004aa02562ea70122709c2709da701024c9c2709c2709c26a9da70932449c2709c24c0f83693270932769327e9fa769c1539c270122709c27010a4c9c2709c24c9c038932709c24c9d8461124c9c2709c0f99d8429c2769da769c2469da4ca0276a1a4c9da3e9c2769c0bd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_28 : chunk book at3 at4 0 28 4 0xb52647c294ed1f47d2609d3b4b93b4b92e4b93b4b53b06d3b4ac675a8fa761525c9725c9725a0d2561aa761623e8fa3e8fa3e15a76972769725c9727696a760ca76958c7930549324c930528fa4c9323e9324c1323e1423e9723e9725c9723e96a3e0c0f9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : chunk book at3 at4 0 32 4 0xc42e47d1f4dd06419064b90407d2b0e98a3e8fa3e8320c8320a8203c8006ac13b4ed1f0bd1f47d1f48d064190648d0548d0448c1d48d0018970549725c9725c9683895856 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_36 : chunk book at3 at4 0 36 4 0x23e8f86c17a4c8fa3e1aa3e8f8548fa4c93276832768306819a7682a7682276111039da0c82a0c820428020c13e6e9ba6e9ba3e8f8529c0649c2889c20a9c2089c0409da722f6709c0649c2709c2469ba709c2709c26e9c24e9da76142709ba709ba709ba70952769c117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : chunk book at3 at4 0 40 4 0x1264e1260e926499384982747d2e47d2e47d2e0192d47d2c47d2b1a3384e1384e1380e9384e1384e138099260e5264b9264b9264b8054b5264b077cdd374dd374dd370b93b0e0364e1444e1054e1064e1044e024405001b7c2768fa3e9b8548320c1ba0a820468087e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_44 : chunk book at3 at4 0 44 4 0x499304c03f49926489264ed264c11f499264fd30499224993b4993047d2647d264c03d4991f0e52647d304993b0a12647d3b47d1f4c0d6fc9304e9725c9725a1e25895860f9384e0260f52e4b92e4b43b4b035789d8769724ca02809da809d24c9ba80a0280a02809ba3e9c2808fa809823e8f900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : chunk book at3 at4 0 48 4 0x9324c9c24c218889c0588fa5c8fa5c8fa5c0525a8fa588fa5631e709c2709c0869c2709c2709c0569325c9325c930849325c04a5a93258396709c0809c2709c2709c2709c2709c2709c0549325c9325c9325c930820425a9325843670202708fa709327e9c2709aa708fa709fa4c9c07c9c24c1d2708f8529c2601fa609725c9700e96a6096153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_52 : chunk book at3 at4 0 52 4 0x24c932709308c9308e9c24c930608fa0c8fa0c8fa0a082088fa048fa00396709c270232709c2709c2709c05e9320c9308a9320c9320a07a089328a3964c9ba4c932709324c9c24c2005c8fa5c8fa5c8fa5c0725a8fa588fa563964c9324c9324c9c24c932709308016a3e9723e9723e9701696a3e9623e958ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : chunk book at3 at4 0 56 4 0x8fa3e8fa3e8fa6e9da3e9ba3e9c24c9da6e9326e9c26e8fa4a9c26e36e709c2709c26a9c2709da709c24a9aa709c2709c24c8fa449787e9326a9c270192709da3e932709da70932709aa7697a6a6166e9ba6e932709327e9ba70a22709b2709b270092708123e800c79326e9324c9c26e932709326a9324c18a3e8323e8323e828228223e8123e800f9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_60 : chunk book at3 at4 0 60 4 0x270232709c2709fa769c26a932709c270202769c24c9aa70932709fa4c9c2761b27091288260929120a0aa089128a5c6709c270232709c2709c2709c2701aa4c8324c25a4c8324c828288224ca28ef9324c2624c9308a9ba4c9324c9c24c9aa4c930969ba4c932709326a9ba4c930829ba4c9326e92a6e9324c8fa609c068930949324c9326a6de6e92a4a24a6e9ba6e92a6e9ba4a9ba6e8fa6e92a6e9ba6e9ba4a9ba6e8fa6e92a6e9ba4a9ba6e9c26a9326e19a6e9c0909c26e929a3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : chunk book at3 at4 0 64 2 0x9326e9324c932709ba4c9324c93270930801c24c9c24c9323ea223e26a3e8282c8223e8123e809358fa3e26a6e8fa3e9da6e8fa6e8fa3e8fa6e8fa6e8fa4a8fa6e9323e20a709c24c1ba6e932709da6e9ba709ba3e92a6e9b985 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 66 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe sound4 g3_0) (chunkSafe sound4 g3_4)) (appendSafe (chunkSafe sound4 g3_8) (chunkSafe sound4 g3_12))) (appendSafe (appendSafe (chunkSafe sound4 g3_16) (chunkSafe sound4 g3_20)) (appendSafe (chunkSafe sound4 g3_24) (chunkSafe sound4 g3_28)))) (appendSafe (appendSafe (appendSafe (chunkSafe sound4 g3_32) (chunkSafe sound4 g3_36)) (appendSafe (chunkSafe sound4 g3_40) (chunkSafe sound4 g3_44))) (appendSafe (appendSafe (chunkSafe sound4 g3_48) (chunkSafe sound4 g3_52)) (appendSafe (chunkSafe sound4 g3_56) (chunkSafe sound4 g3_60))))) (chunkSafe sound4 g3_64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 66
  · exact safe3 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr3.size := h
    simp [at3,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : chunk book at2 at3 0 0 4 0x4dc0d4dd374f1374f137031374dd374dd37499374dd3c4dd3c4dd374dd374dd37499204dd374853c471374f1374a537485264853f4dd214dd374dd21499214dd214dd3749938475384dd26d814918129c0109da689ba768324c9da689227091a769a26e9a2429a2688324c9a2708ea6e9a2429a2708ea709a26803a4c9c2429ba6890a6e9a2429a27691a468fa6898a4c9a2409a2688226e9ba6e9a23e9a2408fa3eada7603276028089da4696a7693a469da469d80691a5c9da6091a7c9da469227693a48942469da469da469227c972769826896a6890a68012769a0029a24091a489225a91a5291a5291a4291a4691a4891a5e9226491a5e91a62b166e0026e9ba6e9ba089ba789ba6e9ba6e91a6e9ba6e9ba529ba789ba6e9ba6e91a7c9ba6e9e26e90a6e9ba6e9ba429c26e9ba429e27a9ba7891a428c26e90a6e91a469224690a6e90a43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_4 : chunk book at2 at3 0 4 4 0x27009a709c2309c2789c27091a700724c8c27092a709c2708c2709e2308e2709c2469c24c8c2268327092a709e27006a709c24c0580c9326a9c20c9c2308c2089c278932529180093270932309c24e8c21a91a5e9c252ac6709c0269c2709c26e9c278082709320c9ba709c2709ba709e2709320c9ba6e9ba70060109c24c9aa6e9ba709e26e9c26a9c27093246090229c24c9aa6e9c2429c2708226e9ba6e9c26e9c24a8fa6e9d646082469ba7091a468fa469ba4694a469c246a020c8fa6e9ba469326891a489da3e91a468226e9ba6e9326e92a469b81e9327091a7691a5e9da769da4697a769c252846709c2309c2709c2709c2309ba709e2709c2309c2709323a9ba7092a709c01c9c26e9c2789c2469c24c8326e9c26e9c2789c24c8326e9ba6e9da7601a709ba709c2089ba6e9ba709ba7092a3e8fa6b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : chunk book at2 at3 0 8 4 0x9a8349a83288a309a8300ba449aa309aa309aa849226a912669aa3a8ea480b02a9023a9124891282a0a488c15d9324c9ba4c9326e9da6e9324c9326e92a6e9da4c9ba4c8fa0c8fa0c8fa0a8f828918008fa048fa004fe4c9324c9324c9326e9326e9324c9ba4c9ba6e8fa4c9da3e8323e8323e82a3e832468223e8123e8013f8f8288fa3e8fa468fa768fa768fa7698a3e92a3e8fa468fa629da3e9da3e9da5e8fa4a9da3e9da3e9da3e98a769aa3e902469224691a5294a3e91a4494a7694a769da6a9da4e98a1a9da5294a61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_12 : chunk book at2 at3 0 12 4 0x13b099374ed3b4ed3b4dd3b4e1404ed434e13b4e13b48d0648d064190548d0448c1848d0048d0626b374dd274dd374dd374dd374dd274dd374dc254dd374dd3b4dd3747d1f07138091384193841938415384113805d3b4e4bdc61127610a6e1023e8fa3ea02869ba768fa80a026ea02809ba54a0280a0280a02769da0c83268832688326897268822680b268959a08f83e8f83c0ea3e9da3e9da3e9da3e0e2769d23e9da3ea1a768fa869da3ea0280a0036a02769da769da5c972489725c9724896a480aa48959c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : chunk book at2 at3 0 16 4 0x5c9da809305aa02809da4ca026093280a028093280a00369323e9325c97268972689726896a68162689626895964930569324c9824ca024c8fa4c8fa4c1524c89a4ca024c89a3e9323e9328093226a0036a023e9323e8fa5c97262972629700496a6296262959c19b8529ba6e9ba6e9ba769b84a9ba6e9ba6e93a6e9ba4e9da6e9ba6e9ba6e9c0460fa709da709da30832308320c82a30822300d202801ad9ba6e14a6e9ba6e9b84c9ba6e9ba6e9ba6e1026e9ba6e9ba709d85013a70832708327082a7083270822700ca0280171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_20 : chunk book at2 at3 0 20 4 0x24c930689324c932769323e9323e9c24c9aa4c9324c9124c9324c932809323e9323e9c24c1883c8fa5c8fa5c8fa5c8fa5c02a5a8fa588fa567064c9124c9306693276932608fa4c8fa4c9da4c9823e9824c9da4c8fa4c8fa4c192760ea4c8fa4c8fa3e97a5c97a5c9725c0225a97a5897a56706769da4c8fa3e91a769da4c9da60a024ca02769da4c8fa769326a91a5c91a5c9a25c91a5a91a5c91a5891a56576709fa709c0629c23e9c24c9fa709c27e9f8609c2709aa708fa709fa4c9c2709aa708fa709fa4c9c05a9c24c152708f8389c26017a60972609725c9700696a6096207 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : chunk book at2 at3 0 24 4 0x24c930709324c9324c91a4c8fa4c8fa709324c932609ba4c9ba4c932609ba4c9ba6e8fa709326a9324c1123e8323e8323e8323e828148223e8123e801df9306e9324c93246932448fa4c8fa4c9324c982469323e9323e9306c8fa4c9823e9323e93260918429323e9323e8fa868320c83286828128228681286801e99324c1aa4c9ba4c8fa709324c9324c9324c8fa4c8fa4c8fa70930621023e9723e9723e9723e9701096a3e9623e9597193068932769323e9323e9327e980609324493276932608fa4c8fa4c9f85c9323e15a4c9d83e9323e9323e8fa5e9725e9725c9700c96a5e9625e959d5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_28 : chunk book at2 at3 0 28 4 0x2709aa6a1d2709c2709c2709aa709c2769aa749c27092a6a9c2709c2709aa709c2769c24c9aa7092a6a86a709c2709c24c8fa449785e9326a9c24a9c0489c2768fa4c9aa7090a769c24c9aa7093a6a86a7697a6aa766e9ba4a9ba6e9b8729ba6e9ba6e9ba6e92a6e8fa4c9ba6e9ba4c9ba708327083270832709b27006a708123e801679ba6e1ca6e9ba6e8fa6e9ba4c9ba6e9c24c9fa6e9c26c9c26c9c26c9c26c9c0189c2048fa004ae4c930709ba4c9306a932709326a9324c9826e9324c932709ba4c9326e92a6e8fa4c8fa4c9323e11a3e8323e8323e8323e970168223e8123e959cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : chunk book at2 at3 0 32 4 0x9c26a9a87e9c2701b2709c2709fa769c26a932709c07c9c2709c2769c26a932709c27018a769c24c9aa70932709fa4c9c27613a709120c9120c1e8789120a08a089128a86e3e8fa3e8fa4c8fa4c8fa4c8fa441324c9da0c9da0a9da0c082089da049da009da0c4364c9324c9ba4c9324c9ba769ba4c9324c9ba4a9ba3e932769ba3e8323e8323e82a3e1da4607a3e8123e801539ba4a9ba6e9ba6e92a6e9ba6e9ba6e92a6e9ba3e9ba6e9ba6e9ba709326a980609b84a9ba3e9323e9ba6a1d26aa226a8281c8226a8125e9c9c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_36 : chunk book at2 at3 0 36 2 0x9ba6e92a6e9ba4a9ba6e92a6e9ba3e9ba6e9b8729ba6e9c24c1aa6e9ba6e9ba70932302087e9b8529ba70932709ba6aa226a82a6a830268226a81202801e99324c20a4c932449ba4c9324c8fa709324c9826e9324c9c26e9324c9826e9324c9ba4a9ba4c93270930621424c9c24c9323e8323e8323e2023e828248223e8123e80a11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 38 := (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe sound3 g2_0) (chunkSafe sound3 g2_4)) (appendSafe (chunkSafe sound3 g2_8) (chunkSafe sound3 g2_12))) (appendSafe (appendSafe (chunkSafe sound3 g2_16) (chunkSafe sound3 g2_20)) (appendSafe (chunkSafe sound3 g2_24) (chunkSafe sound3 g2_28)))) (appendSafe (chunkSafe sound3 g2_32) (chunkSafe sound3 g2_36)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 38
  · exact safe2 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr2.size := h
    simp [at2,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : chunk book at1 at2 0 0 4 0x2600c2600b82c9802a9825e9825e9802891266982489826497a6097a6009a4098824982480624497a4097a5e9725c8625c9725c00a5a86258862567564e08a4e0825494a4e94a4e0781c94a4e94a4e9425293a509224e90a4290a429201a06230922309220c832128320c82a128221205a02801b7930149324c9324c04a4c92a469323e9323e9324c9324c9124c92a46932408fa4c8fa4c9324a932408fa4c8fa4c8fa4c9023e9024e8824c92a469224691a4490a3e9023e8320c8f20c8f20a8f010890008f2048f200a9e3003a300323a88a088c23888a300280889a0c8c21a88a3088a128c23884a3688a308923089a128d20c8c21a8aa328a8068aa308900400a2e8b22a8322284a12822228a22685a240022688a2684a2283a1287a248622285abb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_4 : chunk book at1 at2 0 4 4 0x8fa5e8fa3e1123e91a3e9da3e8fa4a97a3e8fa468fa5e9da3e9da3e9da5e8fa4a9da3e9da3e9da3e97a769aa3e9025e9924607a3e9da3e9da6a8f8429da769da6a9da4e9d20c9d20c8320a02a089d2049d2009d20ca9e6e92a4a86a6e92a6e92a6e92a6e94a6e92a6e92a4e86a6e92a6e92a4a1026e9ba6e9ba6e92a6e9ba3e92a5e9ba6e9ba6e92a6e9ba3e9ba6e9ba6e9ba709326a980289b81c9ba3e9323e9ba6a0fa6a8326a8326a828088226a8125e9cae39b83c9ba6e92a6e92a6e0ea6e9ba6e9ba6e8fa6e9ba4a9ba4a9ba6e9ba6e90a6e9ba3e9ba6e90a4e86a6e92a3e97a4c9026e93a4e9ba429ba70932409ba429ba70932709ba0c8322a8322a8322a9b22a01a2a8123c802b1930389324c0da440d24c92a4c0ca4c982689323e9323e9326a93260902649324a93244932609a24c9023e9323e9326890a4c9023e9024e8824c92a3e98a4c9023e98a4c9823e9125e9a01a9323e9323e8fa0c8323c8323c8323c970048223c8123c95b15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : chunk book at1 at2 0 8 3 0x24a12a4a94a4a93a4a97a4a1024a92a5292a1a93a4a97a4a9383c93a4a9a8380c25208a4a8c0149aa4e8420c8420c8320a03a088420480a007066e92a4a12a6e9ba4a92a6e9ba4a9ba6e8f8449ba6e9ba6e92a6e92a6e9ba4a9ba6e8fa6e9ba6e0ea6e9ba70930329ba4e9ba4e9ba4e9ba4a9c26a93230120469b8209ba70932709ba6a8326a8326a82a6a8300c8226a81202802cf9ba529ba6e9ba6e92a4e9ba6e91a6e9ba6e9ba6e94a6e94a6e92a5286a6e9ba469ba6e9ba6e93a6e92a6e9ba709a02a9ba529ba7091a6e94a6e92a709aa46902709ba22832228322a82a228222283222812028029d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 11 := (appendSafe (appendSafe (chunkSafe sound2 g1_0) (chunkSafe sound2 g1_4)) (chunkSafe sound2 g1_8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 11
  · exact safe1 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr1.size := h
    simp [at1,hn] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : chunk book at0 at1 0 0 1 0x21a0521a04a200421a83a1a0380c8521a85a1a87a0e86a1886a1c02a1c86a1802006858048521200a1083a0c832068320c828008220681202801cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe0 : SafeN at0 0 1 := (chunkSafe sound1 g0_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound0 : ∀ j t, at0 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases h : j < 1
  · exact safe0 j (Nat.zero_le _) h t get
  · have hn : ¬ j < arr0.size := h
    simp [at0,hn] at get
end FrontierProof
open SixInputPrefix MorningSuffix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checkedFloor (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 12 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (sampleTarget i)
  obtain ⟨b,u,hbu,run⟩ := initial fan rep
  have binary : 9 ≤ b := by
    by_contra! small
    have chk : Matrix.binateClique (rootState 8 u).words [12297829382473034410,17361641481138401520,18374966859414961920,18446744069414584320] (rootState 8 u).bin = true := by
      change Matrix.binateClique roots [12297829382473034410,17361641481138401520,18374966859414961920,18446744069414584320] 8 = true
      decide +kernel
    exact Matrix.binateClique_sound chk ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  have drop := checked_chain_bound (r := 0) (xs := [8,40,56,60,62,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [8,40,56,60,62,63] := by decide
  have inv : 2 ≤ u := by
    by_contra! small
    have choices : u = 0 ∨ u = 1 := by omega
    rcases choices with h|h <;> subst u <;> norm_num at drop <;> omega
  by_contra! low
  have bad := FrontierProof.sound0 0 (rootState 9 2) (by decide +kernel)
  apply bad
  exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 2; omega,run⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_129409__k12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_129409__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4574021631112934768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4574021631112934768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_129409__k12.witness, by simp [PEqualNP.Outside.V_meta_129409__k12.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_129409__k12.checkedFloor
