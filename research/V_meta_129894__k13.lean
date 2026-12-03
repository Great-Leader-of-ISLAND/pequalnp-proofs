import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_129894__k13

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
def target : Nat := 13532678948752558473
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
namespace BudgetB10U2
open SixInputPrefix SixInputCompact MorningSuffix
def shortCode (s : Nat) : Nat := if s % 16 = 15 then (s >>> 4) % 2048 else 899 + s % 16
def shortTail (s : Nat) : Nat := if s % 16 = 15 then s >>> 15 else s >>> 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 899 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-899]?.getD 0) && wideEdges book next width ts tail
theorem wideEdges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : wideEdges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [wideEdges] at ok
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
def wideRowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && wideEdges book next width (Fused.children s) data
theorem wideRowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : wideRowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact wideEdges_sound past steps t mem r
def wideChunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      wideRowOK book next width s (bits % (2^n)) && wideChunk book bank next width (start+1) len (bits >>> n)
theorem wideChunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : wideChunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [wideChunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [wideChunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ wideRowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
def wideExtras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: wideExtras dictionary k (v/256)
def wideDecodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 6 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0x7,0xb,0x13,0x43,0xf,0x23,0x83,0x1b,0x203,0x17,0x103,0x2b,0x4b,0x27,0x2a48200,0x2a88200,0x143,0x2f,0x53,0x47,0x33,0x283,0x1164920,0x659440,0xa3,0x8b,0x20b,0x5b,0x107,0x2e9a480,0x93,0x10b,0x3b,0x403,0x4f,0x2e70400,0x10f,0xc1,0x69a480,0x213,0x2eb0400,0x85,0x113,0x153,0x147,0x14b,0x25,0x87,0x1f,0x63,0x2a68a20,0x243,0x207,0x2eb0c20,0x123,0x45,0x15,0x91,0x11b,0xa7,0x9a6180,0xa1,0x105,0x111,0x249440,0xab,0x109,0xd,0xaf,0x2e98400,0x57,0x121,0x61,0x89,0x181,0x223,0x1470c20,0x8f,0x12b,0x29,0xb3,0x14f,0x2a8a480,0x73,0x117,0x127,0x21b,0x28a480,0x49,0x2a3,0x141,0x2a68a00,0x9b,0xc3,0x659140,0x965140,0x2e59440,0x65,0x293,0x2a70400,0x37,0x15b,0x163,0x28b,0x10c200,0xbb,0x97,0x2ab0c20,0x35,0xc9,0x2e9a180,0x2d,0x6b,0xc5,0x133,0x157,0x183,0x185,0x189,0x191,0x22b,0x24b,0x69a180,0x218ea88,0x2aa0400,0x2ab0400,0x3a48200,0x3a68a00,0x51,0x5f,0x6b0400,0xcb2480,0xeb0400,0x154ea48,0x21a4920,0x258ea88,0x2a68200,0x2ea4100,0x2ea4920,0x67,0x6d,0x6f,0x8d,0x95,0x9f,0xcb,0x12f,0x253,0x92ea88,0x9b2480,0x1142a48,0x114ea48,0x1170c20,0x2182a88,0x218ea48,0x21a6a60,0x2a88400,0x2a9a480,0x2e0c100,0x2e64100,0x3e58400,0x3e59440,0x31,0x4d,0xb7,0xc7,0x221,0x1460c20]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0x5000505050505,0xf000f000f0f0f,0xf000f0f0f0f0f,0x33003300333333,0x3300330033ffff,0x33003333333333,0x45004545454545,0x50005050505050,0x55005500555555,0x55005555555555,0x550055ffffffff,0xaa00aaaaaaaaaa,0xcc00cc00cccccc,0xcc00cccccccccc,0xcd00cdcdcdcdcd,0xef00efefefefef,0xf000f0f0f0f0f0,0xfa00fa00fafafa,0xfa00fafafafafa,0xfc00fcfcfcfcfc,0xfe00fefefefefe,0xff0000ffff0000,0xff00ff00ff0000,0xff00ff00ffffff,0xff00ff55ff55ff,0xff00ffffff0000,0xff00ffffffffff,0x101010101010101,0x101010105050505,0x303030303030303,0x30303030f0f0f0f,0x1010101010101010,0x1010101050505050,0x1111111111111111,0x1111111111113333,0x1111111111115555,0x1111111111551155,0x1111111155555555,0x11111111ffffffff,0x1133113311331133,0x1155115511551155,0x1155115555555555,0x11ff11ff11ff11ff,0x11ff11ffffffffff,0x2222222222222222,0x22222222aaaaaaaa,0x3030303030303030,0x30303030f0f0f0f0,0x3200320032003200,0x3232323232323232,0x32323232fafafafa,0x3300330033003300,0x3322332233223322,0x3323332323232323,0x3330333033303330,0x3332333232323232,0x33330000ffff0000,0x3333333300000000,0x3333333333330000,0x3333333333333333,0x333333333333ffff,0x3333333333ff33ff,0x3333333377777777,0x33333333ffff0000,0x33333333ffffffff,0x3377337733773377,0x3377337777777777,0x33ff33ff33ff33ff,0x33ff33ffffff0000,0x33ff33ffffffffff,0x8888888888888888,0xa8fca8fcfcfcfcfc,0xaa00aa00aa00aa00,0xaa22aa2222222222,0xaaaaaaaa00000000,0xaaaaaaaaaaaa0000,0xaafaaafafafafafa,0xaafeaafefefefefe,0xaaffaaffaaffaaaa,0xaaffaaffffffffff,0xabababababababab,0xb0b0b0b0b0b0b0b0,0xba00ba00ba00ba00,0xba30ba30ba30ba30,0xbabababababababa,0xbabababafafafafa,0xbb00bb00bb00bb00,0xbb33bb33bb33bb33,0xbbbbbbbb00000000,0xbbbbbbbb33333333,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbbbb3333,0xbbbbbbbbbbbbaaaa,0xbbbbbbbbbbbbbbbb,0xbbbbbbbbffffffff,0xc8c8c8c8c8c8c8c8,0xcc00cc0000000000,0xcc00cc00cc00cc00,0xcc88cc8888888888,0xcc88cc88cc88cc88,0xcccccccc00000000,0xcccccccc88888888,0xcccccccccc00cc00,0xcccccccccccc0000,0xccdcccdcdcdcdcdc,0xcceecceeeeeeeeee,0xccfcccfcfcfcfcfc,0xccfeccfeccfefefe,0xee00ee0000000000,0xee00ee00ee00ee00,0xeeaaeeaaaaaaaaaa,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc,0xeeeeeeee00000000,0xeeeeeeee22222222,0xeeeeeeeeaaaaaaaa,0xeeeeeeeeeeaaeeaa,0xeeeeeeeeeeeeaaaa,0xeeeeeeeeeeeecccc,0xeeeeeeeeeeeeeeee,0xf030f03030303030,0xf0faf0fafafafafa,0xf2f2f2f2f2f2f2f2,0xf2f2f2f2fafafafa,0xfa00fa00fa00fa00,0xfa32fa3232323232,0xfabafabababababa,0xfaf0faf0faf0faf0,0xfaf2faf2f2f2f2f2,0xfafafafafafaf0f0,0xfafafafafafafafa,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfcfcfc,0xfefefefebabababa,0xfefefefefafafafa,0xfefefefefefefefe,0xff00ff0000000000,0xff00ff0011001100,0xff00ff0032003200,0xff00ff0033003300,0xff00ff00aa00aa00,0xff00ff00bb00bb00,0xff00ff00ff000000,0xff01ff0101010101,0xff03ff0303030303,0xff10ff1010101010,0xff11ff1100000000,0xff11ff1111111111,0xff11ff11ff11ff11,0xff22ff2222222222,0xff30ff3030303030,0xff32ff3200000000,0xff32ff3232323232,0xff32ff32ff323232,0xff32ff32ff32ff32,0xff33ff3300000000,0xff33ff3333333333,0xff33ff33aa22aa22,0xff33ff33ff333333,0xff33ff33ff33ff33,0xffaaffaa00000000,0xffaaffaa33223322,0xffaaffaaaaaaaaaa,0xffaaffaabbaabbaa,0xffaaffaaffaaaaaa,0xffaaffaaffaaffaa,0xffb0ffb0b0b0b0b0,0xffbaffbababababa,0xffbbffbb00000000,0xffbbffbbbbbbbbbb,0xffbbffbbffbbffbb,0xffccffcccccccccc,0xffccffccffcc0000,0xffccffccffcccccc,0xffccffccffccffcc,0xfff0fff0f0f0f0f0,0xfff0fff0fff0f0f0,0xfff0fff0fff0fff0,0xfffafffafafafafa,0xffff000000000000,0xffff3333ffff3333,0xffffaaaaffffaaaa,0xffffccccffff0000,0xffffccccffffcccc,0xffffeeeeffff0000,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffff11111111,0xffffffff32323232,0xffffffff33333333,0xffffffffaaaaaaaa,0xffffffffbbbbbbbb,0xffffffffcccccccc,0xffffffffff00ff00,0xffffffffffff0000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 24 16 #[0xbffebbfeb8feb6feb2fe62feaffe49fea6fe85ee83fe83ee47fe78fe3cfd3cf5,0xb4fec3fec3be89fec2fe65fec1fe4bfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 156 24 #[0xbf3cf53c3af5be3cf5bb3cf5b63cf5b53cf5b23cf5493cf5a63cf53c34f5a03cf5833cf5833ce53c2fe53c2df55e3cf5,0x833cfd833ced3c2fed473cfd473cf5783cfd783cf53c2dfd5e3cfd005efdb43cf5c33cf5c33cb5893cf5c23cf54b3cf5,0xbf3cfdbe3cfdbb3cfdb83cf5b63cfdb23cfd623cfd623cf5af3cfdaf3cf5493cfda63cfd3c34fda03cfd853ced853ce5,0xa678fe8878ee0088ee8578ee8378ee7822fd0022fdb43cfdc33cfdc33cbd893cfdc23cfd653cfd653cf5c13cf54b3cfd,0x6547feaf47fe8347eab478fec378fec378be8978fec278fe7872fe0072fe7865febf78febb78fe786efe7862feaf78fe,0xc383eec383ae8983eec283ee8365eec183eebf83eebb83eeb883ee837dee8362eeaf83eea683ee8360eec347be8947fe,0x71fec3a6be00a1fec1a6febfa6fe0064fec385ae8985ee8565eebf85ee8562ee001eedc383be8983fe8365feb483ee,0xc34bbe008dfe0066fec3bf3ebf897ec3b2bec362be0061febf62fe0070fe0044fdc3afbeaf89debfaffec349be0080ee,0xa389fe00a3fe891bfd001bfd0067fec365bec3657ec3653e89657eb765be00b7be8465ee7465fe0074fe6541fd0041fd,0x68fec38fbec38f9ec368bec34cbec389bec3897ec3893eba89be00babeb089eeac89fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 531 32 #[0x593cf5c05e3cf5bf5e3cf5be5e3cf5bb5e3cf55e573cf5ab5e3cf5a65e3cf55e3c34f5a05e3cf55e523ce5835e3cf1835e3ce5835e3ce15e3c2fe55e3c2df1,0xc33c2fa5893c2fe5493c2fe53c342fe500553ce500553ce1c33c2db5893c2df5a03c2df53c2f2de5007b3ce5b45e3cf5c35e3cf5c35e3cb5895e3cf5c25e3cf5,0xb4833ce5c3833ce5c3833ca589833ce5c2833ce5bf833ce5833c3ae5be833ce5bb833ce5b5833ce5837d3ce5a6833ce5833c34e5a0833ce5833c32e5003c32e5,0xc3a63cb500a13cf5bfa63cf5bea63cf5003c35f5c33c34b5893c34d5bf3c34f5be3c34f5c3a03cb5009c3cf5bfa03cf5bea03cf5c3833cb589833cf5003c32f5,0xc34b3cb5005a3cf5008d3cf5c3bf3c35bf893c75c33c3ab5005b3cf5008c3cf5008c3cd5c3be3c35be893c75c3b23cb5003c37f5c3493cb500803ce500583cf5,0x835ee900785ef9c38f3cb5c38f3c95c34c3cb5c33c3bb5c3893cb5c3893c75c3893c35ba893cb500ba3cb5b0893ce5a3893cf500a33cf59d893cf5009d3cf5,0xc35ebd00895efd00c25efd00655efd00c05efd00bf5efd00bb5efd00625efd00af5efd005e57fd00ab5efd00a65efd00855eed005e52ed00835ef900835eed,0x783cf5c35e3cbd895e3cfd655e3cf500be5efd625e3cf5af5e3cf5005e34fd00a05efd855e3ce5835e3ce9005e2fed785e3cf1005e2df900b45efd00c35efd,0xbf783cf5be783cf5bb783cf5786e3cf5a6783cf5783c34f5a0783cf588783ce500883ce583783ce5783c2fe5c33c2dbd893c2dfd653c2df5af3c2df5007b3ced,0x473c2fe5005e3cf5c3783cbd89783cfd78653cf578623cf5af783cf500883ced85783ce5b4783cf5c3783cf5c3783cb589783cf5c2783cf578723cf500723cf5,0xc33c2fad893c2fed653c2fe5623c2fe500553ced00553ce9c3473cbd89473cfd65473cf5af473cf583473ce900005efdc3473cb589473cf5a0473cf583473ce1,0x83653ce5c1833ce5bf833cedbe833cedbb833cedb8833ce5837d3ced83623ced83623ce5af833cedaf833ce5a6833ced833c34eda0833ced83603ce5003c32ed,0x85653ce585623ce5c3853ca589853ce5bf853ce5be853ce5853c34e5c3833cbd89833cfd83653cf5b4833cedc3833cedc3833cad89833cedc2833ced83653ced,0xbeaf3cf5c3493cbd00803ced00713cf5000058fdc3a63cbd00a13cfdc1a63cf5bfa63cfd00643cf5c33c34bd893c34ddc3a03cbd009c3cfdc3853cad89853ced,0xc3be3c3dbe893c7dc3b23cbdc3623cbd00613cfd00703cfdc3623cb500613cf5bf623cf5be623cf500703cf5c3af3cbdaf893cddc3af3cb5af893cd5bfaf3cf5,0xc3653c3589653c75b7653cb500b73cb584653ce574653cf500743cf5c34b3cbd00005afd008d3cfd00663cf5c3bf3c3dbf893c7d008c3cfd008c3cdd00653cf5,0xc3893c7dc3893c3dba893cbd00ba3cbdb0893cedac893cf5a3893cfd00a33cfd009d3cfd00673cf5c3653c3d89653c7d00b73cbd00743cfdc3653cb5c3653c75,0xbc22fd00bb22fd006222fd00af22fd00a622fd009522fd008522ed008322ed002220ed005e22f900683cf5c38f3cbdc38f3c9dc3683cb5c34c3cbdc3893cbd,0x781eedc38378ae898378ee008372eec37822bd897822fd007222fd006e22fd008822ed00b422fd00c322fd00c322bd008922fd00c222fd006522fd00bf22fd,0x7844fdc3af78beaf8978dec3a678be00a178fec38878ae898878ee008872ee00781ced00c388ae008988ee008865ee008862ee00001cedc38578ae898578ee,0x7827fd00c3723e000027fdc378653e8978657e00b778be007841fd008d78fe000074fec3bf783ebf89787ec3786ebe00786dfe00782bfdc37862be007861fe,0xaf8347eac38f78bec38f789ec38978bec389787ec389783eba8978be00ba78beb08978eeac8978f600a378fe89781bfd00781bfdc378723e8978727e00b978be,0xc3af83aeaf8983cec3a683ae00a183eec38360ae898360eec389473e00a347fa00471bfdc365473e004741fdc3af47beaf8947dec38347aa898347ea836547ea,0x8983656eb78365ae00b783ae008765ee008374ee836541ed008341ed008d83ee008366eec3bf832ebf89836ec3837dae89837dcec38362ae008361ee008344ed,0xc38f838ec38368aec38983aec389836ec389832eba8983ae00ba83ae00b389eeac8983ee00a383ee89831bed00831bed008367eec38365aec383656ec383652e,0xbf89856ec38562ae008561ee008544ed00c31ead00891eed00651eed00bf1eed00621eed000051edc389833e00831bfdc383653e008341fd008368eec38f83ae,0xc371be000028fd00c3a13e00000bfd0000a3fec3bfa63e00c364be000042fdc389852e00a385ee00851bedc385652e8985656e008574ee008541edc3bf852e,0xbf1b7d00c3613e00006ffe000046fdc3bf623e00c370be000029fd00c344bd00bf44fd0000adbec3af891e00afa3de00af1bdd00af8ddec3bfaf3e00c380ae,0xb741bd008441ed007441fd00c341bd00c3417d00c3413d0089417d004139bd004130ed00412efd00005ffd000019fd00003ffd00c38d3e00c3663e0089667e,0x651b7d00c3653ec384652e00651fedc374653e00b774be008474ee006526fd00c374be00c3747e00c3743e0089747e008774ee007426fd000026fdc365413d,0xba1bbd00b01bed00ac1bfd00a31bfd00c31bbd00c31b7d00c31b3d001b16bd001b11ed001b0efd001b0cfd000050fd000075fe00003efdc38f651e00ba653e,0x8903edc3ac893e008906fdc3a3893e00baa3be00b0a3ee00aca3fe00890afd00c3a3be00c3a37e00c3a33e00b3a3ee000063fe00a30afd00000afdc3891b3d,0xc3aebe00c3a5be00c318bdc3b18f8ec3ae8f9ec3a58f9ec38f189d00c3189d008f689e00c376be00c33dbd00c382ae00c377bec38f891e00c3893ec3b0892e,0x76fe00003dfd00c3b1ae]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 899 40 #[0xbb835e3ce1837d5e3ce1835e573ce1ab835e3ce1835e3c34e1a0835e3ce100835e32e1005e3c32e100005e32e1c35e3c2fa5895e3c2fe5005e553ce1c35e3c2db1895e3c2df1005e2f2de1007b5e3ce1,0x895e523ce5c3835e3cb189835e3cf100005e32f1c3835e3ca589835e3ce5bf835e3ce1a6835e3ce100005e32e5b4835e3ce1c3835e3ce1c3835e3ca189835e3ce1c2835e3ce1c0835e3ce1be835e3ce1,0xc3be5e3c35be895e3c75c35e573cb5895e573cd500c0573cf5c3ab5e3cb500a95e3cf5c3a65e3cb500a15e3cf5bfa65e3cf1c35e3c34b5895e3c34d5c3a05e3cb5009c5e3cf500bea05ef5c35e523ca5,0xaa5e3cf5a3895e3cf100a35e3cf500a35e3cf1009d895ef5009d5e3cf500009d5ef5008e5e3cf5008e5e3cd5c3c05e3c35c0895e3c75008d5e3cf5c3bf5e3c35bf895e3c75008c5e3cf5008c5e3cd5,0x9d3c2df50000963cf5c3a03c2db5c33c2f2da5893c2f2de500c37b3ca500897b3ce500003c32e5c38f5e3cb5c38f5e3c95c3895e3cb5c3895e3c75c3895e3c35ba895e3cb500ba5e3cb5b0895e3ce5,0x3c3231e5009b3c32e5c3893c2f2500a33c2fe5009d3c2fe50000973ce50000543ce500c3553ca50089553ce500553c34e500c3553ca10089553ce10055533ce100553c34e100553c32e1c3893c2d35,0xbea0833ce5c3833c32a589833c32e5007d3c32e500b43c32e500c33c32e500c33c32a500893c32e500c23c32e500bf3c32e500be3c32e500bd3c32e500bb3c32e500a63c32e5003c3432e500a03c32e5,0xbf89833c65c3833c3aa500835b3ce1008c833ce5008c833cc5c3be833c25be89833c65c3837d3ca589837d3cc5c3a6833ca500a1833ce5c3833c34a589833c34c5be833c34e5c3a0833ca5009c833ce5,0xc33c32b500893c32f5c38f833ca5c38f833c85c3833c3ba5c389833ca5c389833c65c389833c25ba89833ca500ba833ca500b3893ce500a3833ce59d89833ce5009d833ce5008d833ce5c3bf833c25,0xa23cf5c3bea63c3500bea13c7500c33c35b5c3893c3415c3bf3c3435bf893c3455c3be3c343500c39c3c3500009e3cf5c3bfa03c3500bf9c3c7500009d3cf5c3bea03c35c389833c35009d833cf5,0xc39d3c7500c39d3c35009d793ce5009d4a3cf500c35a3cb500c38d3c3500c35b3cb500a48c3cd5009d8c3cd500c38c3c3500c38c3c1500c3803ca500c3583cb500c3a13c350000a33cf5c3bfa63c35,0xc35d3cb5c38f893c1500c3893c35c3b0893c25c3a3893c3500baa33cb500b0a33ce500c3a33cb500c3a33c7500c3a33c3500b3a33ce5c39d893c3500ba9d3cb500b09d3ce500a39d3cf500c39d3cb5,0xaf835ee900835e57e900ab835ee90083605ee100005e55e900c3785eb90089785ef90000885ee900c3b13ca500c3a53cb500c39f3cb5c3b18f3c85c3a58f3c95c39f8f3c9500c3823ca500c35c3cb5,0xc3835eb90089835ef900c3835ead0089835eed00bf835ee900a6835ee900b4835ee900c3835ee900c3835ea90089835ee900c2835ee90083655ee900c0835ee900bb835ee900837d5ee90083625ee9,0xc3625ebd0000615efd0000705ef900c3af5ebd00af895edd00c35e57bd00895e57dd00c3ab5ebd0000a95efd00c3a65ebd0000a15efd00bfa65ef900c3855ead0089855eed00c35e52ad00895e52ed,0xaa5efd00a3895ef90000a35efd0000a35ef900c3655e3d0089655e7d0000b75ebd0000745ef900008e5efd00008e5edd00c3c05e3d00c0895e7d00008d5efd0000665ef500c3bf5e3d00bf895e7d,0x895e2fedc3785e3cb189785e3cf100885e3ce100c35e2db900895e2df900007b5ee900c38f5ebd00c38f5e9d00c3895ebd00c3895e7d00c3895e3d00ba895ebd0000ba5ebd00b0895eed00ac895ef5,0xc35e34bd00895e34dd00c3a05ebd00009c5efdc3855e3ca589855e3ce5c3835e3ca989835e3ce983655e3ce100be835ee983625e3ce1af835e3ce100835e34e900a0835ee900005e32e900c35e2fad,0xa35e3cf900009d5efdc3655e3c3589655e3c7500b75e3cb500745e3cf100008c5efd00008c5edd00c3be5e3d00be895e7dc3625e3cb500615e3cf500705e3cf1c3af5e3cb5af895e3cd500beaf5ef5,0x8983783ce50083723ce5c3783c2fa589783c2fe5c3893c2d3d0000963cfdc3653c2d350000733cf5c3af3c2db5af893c2dd500c37b3cad00897b3ced007b653ce500c3783cb50089783cf5c3895e3c3d,0xbe89783c75c3786e3cb500786d3cf5c3a6783cb500a1783cf5c3783c34b589783c34d5c3a0783cb5009c783cf5c388783ca58988783ce50088723ce500c3883ca50089883ce500883c34e5c383783ca5,0xba89783cb500ba783cb5b089783ce500a3783cf5009d783cf5c378723c358978723c7500b9783cb500c3723c35008d783cf50000743cf5c3bf783c35bf89783c75008c783cf5008c783cd5c3be783c35,0xb7783cb5c378623cb50078613cf5c3af783cb5af89783cd500c3883cad0089883ced0088653ce50088623ce5c385783ca58985783ce5c38f783cb5c38f783c95c389783cb5c389783c75c389783c35,0xa3473cf1009d473cf5c3a0473cb5c383473ca18983473ce1a083473ce100473c32e1c3473c2fa589473c2fe50055473ce100c35e3cb500895e3cf500835e3ce1c389783c3dc378653c358978653c75,0x62553ce10055533ce90088553ce1c389473c3d00a3473cf9c365473c35c3af473cb5af89473cd5c383473ca98983473ce98365473ce1af83473ce10000c35ebd0000895efd0000835ee9c389473c35,0xbe32ed00623c32e500af3c32e5c3893c2f2d00a33c2fed00009d2fed0000973cedc3653c2f2500743c2fe500c3553cad0089553ced0065553ce50062553ce500c3553ca90089553ce90065553ce1,0xc3af833cadaf89833ccdc3af833ca5af89833cc5beaf833ce5c3a6833cad00a1833cedc3833c34ad89833c34cdc3a0833cad009c833cedc383603ca58983603ce500c33c32ad00893c32ed00653c32e5,0x8d833ced0083663ce5c3bf833c2dbf89833c6d008c833ced008c833ccd0083653ce5c3be833c2dbe89833c6dc3837d3cad89837d3ccdc383623cad0083613cedc383623ca50083613ce5be83623ce5,0xb3893cedac89833ce500a3833ced009d833ced0083673ce5c383653c2d8983653c6d00b7833cadc383653ca5c383653c65c383653c258983653c65b783653ca500b7833ca50087653ce50083743ce5,0xbf89853c65c3be853c25be89853c65c3853c34a589853c34c5c389833c3dc383653c350083683ce5c38f833cadc38f833c8dc383683ca5c389833cadc389833c6dc389833c2dba89833cad00ba833cad,0xc3bfa63c3d00c3643cb5c3893c341d00a33c34dd00c39c3c3dc389853c2d00a3853cedc385653c258985653c650085743ce5c385623ca50085613ce5c389853c2500a3853ce5009d853ce5c3bf853c25,0xad3cbdc3af893c1d00afa33cdd0000ad3cb5c3af893c1500afa33cd500af9d3cd500af8d3cd5c3bfaf3c3500af8c3cd5c3beaf3c3500c3803cad00c3713cb50000c358bd00c3a13c3d0000a33cfd,0xc35abd00c38d3c3d00c3663c350089663c7500c38c3c3d00c38c3c1d00c3653c3500c3613c3d00006f3cfd00c3703cbd00c3613c3500006f3cf5c3bf623c35c3be623c3500c3703cb500be703cf5,0x633cf500c39d3c3d0000753cf500c3743c3d0089743c7dc38f653c1500ba653c35c384653c25c374653c3500b7743cb50084743ce500c3743cb500c3743c7500c3743c350089743c750087743ce5,0xc3763cb500c3823cad00c3773cb50000c35cbdc38f893c1d00c3893c3dc3b0893c2dc3ac893c35c3a3893c3d00baa33cbd00b0a33ced00aca33cf500c3a33cbd00c3a33c7d00c3a33c3d00b3a33ced,0xc38522ad00898522ed00c38322ad00898322ed00c32220ad00892220ed00c35e22b900895e22f90000763cf500c3b13cad00c3ae3cb500c3a53cbdc3b18f3c8dc3ae8f3c95c3a58f3c9d008f683c95,0x8965227d0000b722bd00008d22fd00c3bf223d00bf89227d00008a22fd00c3bc223d00bc89227d00c36222bd00006122fd00c3af22bd00af8922dd00c3a622bd0000a122fd00c39522bd00009322fd,0xc36e22bd00006d22fd00c38822ad00898822ed00c38f22bd00c38f229d00c38922bd00c389227d00c389223d00ba8922bd0000ba22bd00b08922ed00ac8922f50000a322fd00009422fd00c365223d,0x891ced0000651ced0000621cedc38985782e0085781bed00c3781ead0089781eed00007851e9c38983782e0083781bed00c383722e00008327edc38978223d00c372223d008972227d0000b922bd,0xc3a1783e0000780bfdc38988782e0088781bed00c388722e00008827ed00c3781cad0089781ced0000721ced00c389882e0000881bed00c388652e00008841ed00c38862ae00008844ed0000c31cad,0xc378413d008978417d00007819fd00000026fd00c38d783e0000c3743e00bf781b7d00c3786d3e0000782cfd00c3782bbd00c378613e00007846fd00c37844bd0000ad78bec3af89781e00af781bdd,0xc389781b3d00ba781bbd00b0781bed00ac781bf500c3781bbd00c3781b7d00c3781b3d00781b16bd00781b11ed00781b0ef500007850fd0078721b7d00c378273d008978277d0000c3273d0078651b7d,0x834741e9c3af8347aaaf898347ca00c3ae78b600c37818bdc3ae8f7896c38f78189d00c378189dc38f89781e00c389783ec3b089782e00897803edc3ac89783600897806f500c3a3783e0000780afd,0xad83aec3af89830e00af831bcd00c3a1832e0000830bedc38983602e0083601bed0000470af900c3471b3d00c347413d0000ad47bec3af89471e00af471bddc38983472a0083471be9c38365472a,0xc383416d00c383412d008983416d00834139ad00004133ed0000835fed00008319ed0000833fed00c38d832e00c383662e00bf831b6dc389837d0e00837d1bcd00c383612e00008346ed00c38344ad,0x1b13ed00831b0eed00008350ed0000833eedc38f83650e00ba83652e0083651b6d00c383652e00c387652e0000651ded00c383742e00008326edc38365412d00b78341ad00008741ed00c38341ad,0xc38f89830e00c389832e00c3b3892e00008901edc3ac89832e00898306ed00c3a3832e0000830aedc389831b2d00ba831bad0000b31bed00ac831bed00c3831bad00c3831b6d00c3831b2d00831b16ad,0xc3621ead0000611eed0000c351ad00008951ed00006551ed00006251ed00c3831b3d00c383413d0000833ded00c3ae83ae00c38318adc3ae8f838ec38f83188d00c383188d008f83688e00c3833dad,0x8526ed00c385412d008985416d0000855fed00bf851b6d00c385612e00008546ed00c38544ad00c3891e2d0000a31eed00000091ed00c3651e2d0089651e6d0000741eed00c3bf1e2d00bf891e6d,0xaf0add00c3af1b1d0000af19dd00c3af8d1e0000c328bd0000c30b3d0000000afd0000c3a33e0000c342bd00c3a3852e0000850aed00c3851b2d00000014ed00008550ed0085651b6d00c385742e,0x5641ed00c3412e3d00007c41ed0000c35f3d0000c3193d0000c33f3d0000893f7d0000661b7d0000c36f3e0000002afd0000c3463d0000c329bd00c3bf443d00000005bd0000ad891e00c3afa31e,0xc387742e0000741ded00c374263d00008726ed0000c326bd0000c3267d0000c3263d000089267d00002621ed00c384412d00c374413d00c38f411d000041403d0000ba413d0000c3413d00c341302d,0x110eed00c31b0c3d00007a1bed00006a1bfd0000c3503d00000025fd00c365181d00c3651f2d00c384742e0000741fed00c365263d0000b726bd00008426ed00c38f741e0000ba743e0000741b7d,0xc3a30a3d0000b30aed0000c30abd0000c30a7d0000c30a3d00000a08ed00c3b01b2d00c3ac1b3d00c3a31b3d00c38f1b1d00001b1a3d0000c31b3d00c31b112d00006b1bed00004d1bed00c31b0e3d,0xc389181d00c389032d00c389063d00c3b0a32e0000a303ed00c3aca33e0000a306fd00c3890a3d0000ba0abd0000b00aed0000ac0afd00c3a38f1e00c3b3a32e0000a301ed0000c3633e00000043fd,0xc309bd00c38f028d00c38f049d00c3aea59e00c38f099d00c3b1188d00c3ae189d00c3a5189d000018179d00c3180d9d000068189d00008f769e0000c324bd00008f3d9d0000c323bd00c3ae891e,0x24fd0000c302ad0000c304bd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 677 48 #[0xab5e32e100005e3231e100009b5e32e1c3895e3c2f2500a35e3c2fe100009d5e2fe50000975e3ce500c35e553ca100895e553ce1c3895e3c2d310000965e3cf100c35e2f2da100895e2f2de100c37b5e3ca100897b5e3ce10000005e32e1,0x89835e32e100007d5e32e100c35e3c32a100895e3c32e10000be5e32e100005e3432e10000a05e32e10000b45e32e10000c35e32e10000c35e32a10000895e32e10000c25e32e10000c05e32e10000bd5e32e10000bb5e32e100005e5732e1,0x8c835e3cc1c3be835e3c21be89835e3c61c3837d5e3ca189837d5e3cc1c3835e573ca189835e573cc100c083573ce1c3ab835e3ca100a9835e3ce1c3835e3c34a189835e3c34c1c3a0835e3ca1009c835e3ce100bea0835ee100c3835e32a1,0xc38f835e3c81c389835e3ca1c389835e3c61c389835e3c21ba89835e3ca100ba835e3ca100b3895e3ce100aa835e3ce1009d89835ee1009d835e3ce100009d835ee1008e835e3ce1008e835e3cc1c3c0835e3c21c089835e3c61008c835e3ce1,0xc389835e3c310000c35e32b10000895e32f1c389835e3c2500a3835e3ce100009d835ee5008d835e3ce1c3bf835e3c21bf89835e3c61c3a6835e3ca100a1835e3ce10000c35e32a50000895e32e50000bf5e32e10000a65e32e1c38f835e3ca1,0xc38d5e3c3500009d8c5ed500c38c5e3c3500c38c5e3c15c3895e573c1500c3c0573c3500c3a95e3c3500c3a15e3c350000a35e3cf1c3895e3c341500c39c5e3c350000009d5ef5c3895e523c250000a75e3ce500a35e523ce100009d5e52e5,0xc3a35e3c3500c3a35e3cb100c3a35e3c7100c3a35e3c3100b3a35e3ce100c39d895e350000ba9d5eb50000b09d5ee50000a39d5ef100c39d5e3c350000c39d5eb50000c39d5e750000c39d5e3500009d795ee500c38e5e3c3500c38e5e3c15,0x963c2fe500c3897b3c2500009d7b3ce50000c33c32a50000893c32e500c3a55e3cb10000c39f5eb5c3a58f5e3c9100c39f8f5e95c38f895e3c1500c3895e3c35c3b0895e3c2500c3aa5e3c35c3a3895e3c3100baa35e3cb100b0a35e3ce1,0xc39b3c32a50000983c32e50000bd9b3ce500c3a33c2f2500c39d3c2f2500c389553c25000000a83ce500009d553ce500c389553c210000a8553ce100009d553ce100c3553c32a10089553c32e100c39d3c2d350000c3963c35c3893c2f2d25,0x8c3c32c500c3be3c322500be893c326500008b3c32e500008b3c32c500c3bd3c322500bd893c326500c3a63c32a50000a13c32e500c33c3432a500893c3432c50000be3432e500c3a03c32a500009c3c32e500c33c3231a500893c3231c5,0xc38f3c32a500c38f3c328500c3893c32a500c3893c326500c3893c322500ba893c32a50000ba3c32a50000a33c32e500009d3c32e5000099893ce50000993c32e5000000993ce500008d3c32e500c3bf3c322500bf893c326500008c3c32e5,0x9d7e3ce500c38d833c2500c3835b3ca1009d8c833cc500c38c833c2500c38c833c05c389837d3c0500c3a1833c25c389833c3405c3be833c342500c39c833c2500009d833ce5c3bea0833c25c389833c322500c37d3c32a500897d3c32c5,0xc3893c323500c39f833ca5c39f8f833c8500c3835d3ca1c38f89833c0500c389833c2500c3b3893c250000893c38e500c3a3833c25c39d89833c2500ba9d833ca50000897e3ce50000b39d3ce500c39d833ca500c39d833c6500c39d833c25,0xc3b3a33c250000a33c38e500c3b09d3c2500c3a39d3c3500c39d8f3c1500c39d793c2500009d7f3ce500c39d4a3c3500009d813ce500c3a48c3c1500c39d8c3c150000c3a33c350000c3a23c350000c39e3c350000c39d3c3500c39d833c35,0x83615ee900c3af835ea900af89835ec900c3835e57a90089835e57c900c3ab835ea90000a9835ee900c383605ea1008983605ee10000c35e55a90000895e55e900c389785e390000c3885ea9000089885ee900c3b0a33c2500c3a38f3c15,0xc389835e2900ba89835ea90000ba835ea90000b3895ee900ac89835ee10000aa835ee900c383655e29008983655e690000b7835ea900008e835ee900008e835ec900c3c0835e2900c089835e6900c3837d5ea90089837d5ec900c383625ea9,0xa3855ee900c3895e522d000000a75eed0000a35e52e900c389835e3900c389835e2d0000a3835ee900008d835ee900c3bf835e2900bf89835e6900c3a6835ea90000a1835ee900c38f835ea900c38f835e8900c389835ea900c389835e69,0xc3a35e390000b3a35ee90000c3745e390000c38e5e3d0000c38e5e1d0000c38d5e3d0000c3615e3d0000006f5ef90000c3705eb9000000ad5ebd00c3af895e1d00c3895e571d0000c3a95e3d0000c3a15e3d000000a35ef900c389855e2d,0xc3ae5eb50000c3a55eb900c3ae8f5e9500c3a58f5e9900c38f895e1d0000c3895e3d00c3b0895e2d00c3ac895e350000c3aa5e3d00c3a3895e390000baa35eb90000b0a35ee90000aca35ef10000c3a35e3d0000c3a35eb90000c3a35e79,0x9c835ee90000c35e32a90000895e32e90000655e32e10000625e32e10000af5e32e100c3895e2f2d0000a35e2fe9000000975eedc389785e3c3100c3885e3ca10089885e3ce100c3895e2d39000000965ef90000c37b5ea90000897b5ee9,0x9d835ee9c383655e3c218983655e3c6100b7835e3ca100008c835ee900008c835ec900c3be835e2900be89835e69c383625e3ca10083615e3ce1c3af835e3ca1af89835e3cc100beaf835ee100c3835e34a90089835e34c900c3a0835ea9,0xc389783c350000c39d5e3d00c3745e3c310000c38c5e3d0000c38c5e1d00c3615e3c3500006f5e3cf100c3705e3cb10000ad5e3cb5c3af895e3c1500c3895e341d0000c39c5e3dc389855e3c2500a3855e3ce100009d855ee5c389835e3c29,0xc388723c2500c389883c2500009d883ce500c3883c34a50089883c34c5c38983783c2500c383723c25c389783c2f25000097783ce50000c3963c3d0000c3733c350000ad3c2db5c3af893c2d150000af963cd500c3897b3c2d00c37b653c25,0xc388653c2500c388623ca5c38985783c25c38f89783c15c3b089783c2500c3a3783c3500c39d783c3500c38d783c350000c3743c3500c38c783c3500c38c783c1500c3786d3c3500c3a1783c35c389783c341500c39c783c35c38988783c25,0x89835ee900c39d473c35c38983473c21009d83473ce1c3a083473ca100c3473c32a10089473c32e1c389473c2f2500c355473ca1008955473ce100c3835e3ca10089835e3ce100c378613c350000ad783cb5c3af89783c1500c389883c2d,0x9d55ed00c365553c2500c389553c290000a8553ce90000009d55e900c365553c21000086553ce100c388553ca1008988553ce10000ad473cb5c3af89473c15c38983473c29c38365473c21c3af83473ca1af8983473cc10000c3835ea9,0x993ced00c3653c32250089653c32650000b73c32a50000c3be322d0000be89326d00c3623c32a50000613c32e50000be6232e500c3af3c32a500af893c32c500c3a33c2f2d0000c39d2f2d00c3743c2f2500c389553c2d000000a83ced,0xc383613c2d00c383613c25c3be83623c250000ad833cadc3af89833c0d0000ad833ca5c3af89833c0500af9d833cc500af8c833cc5c3beaf833c2500c3a1833c2dc389833c340d00c39c833c2dc38983603c2500c3893c322d0000009d32ed,0xc38f89833c0d00c389833c2d00c3b3893c2dc3ac89833c2500c3a3833c2d00c39d833c2dc38f83653c0500ba83653c2500c387653c2500c383743c2500c38d833c2d00c383663c2500c38c833c2d00c38c833c0d00c383653c25c389837d3c0d,0xc3afa33c1500c3af9d3c1500c3af8d3c150000bead3c3500c3af8c3c150000c3a33c3d00c3a33c341d00c3a3853c2d00c385743c2500c385613c2500c3a3853c2500c39d853c25c389853c340500c3ae833ca5c3ae8f833c85008f83683c85,0xc3ae893c1500c3b0a33c2d00c3aca33c3500c3a38f3c1d00c3b3a33c2d0000c3633c3500c384743c2500c38f743c150000ba743c3500c387743c250000c36f3c3d0000c36f3c3500c3be703c350000ad893c1d00c3afa33c1d0000ad893c15,0xc394223d0000c38d223d0000c38a223d0000c361223d000000ad22bd00c3af89221d0000c3a1223d0000c393223d00c38985222d00c38983222d00c38922202d0000009222ed00c3895e2239000000945ef900c3aea53c9500008f763c95,0x7814ed00c389781e2d0000009178ed0000c37851a90000897851e900c383781b2d0000c383272d0000c36d223d00c38988222d0000c3ae22b500c3ae8f229500c38f89221d0000c389223d00c3b089222d00c3ac8922350000c3a3223d,0xc3780b3d00c388781b2d0000007815ed0000c388272d00c389781c2d0000009078ed0000c3721c2d0000c3881b2d0000000015ed0000c388412d0000c38844ad0000c3891c2d0000000090ed0000c3651c2d0000c3621cad00c385781b2d,0xc3780a3d00c3b0781b2d00c3ac781b3500c38f781b1d0000781b1a3d0000c3781b3d00c3781b112d00c3781b0e350000c378503d0000c378193d000000c3263d0000c3782c3d0000c378463d0000007805bd0000ad89781e00c3af781b1d,0x4705bd0000ad89471e00c3af471b1d00c383471b2900c3834741290000ad8347aac3af8983470a00af83471bc90000c37804b500c38f78049500c3ae78189500007818179d00c3ae89781600c38978181d00c38978032d00c389780635,0xc387412d00c38f83410d00008341402d0000ba83412d0000c383412d0000c341332d0000c3835f2d0000c383192d0000c3833f2d00c3837d1b0d0000c383462d0000008305ad0000ad89830e00c3af831b0d0000c3830b2d00c383601b2d,0xc38983180d0000c389012d00c38983062d0000c3830a2d0000c3b31b2d00c3ac831b2d00c38f831b0d0000831b1a2d0000c3831b2d0000c31b132d00c3831b0e2d000000130eed0000c383502d00c38365180d0000c3651d2d0000c383262d,0xc3741e2d0000c3611e2d0000c389512d000000a351e90000c365512d0000007451e90000c36251ad0000c38304ad00c38f83048d00c3ae83188d00008318178d0000c318128d00c383180d8d00008368188d00008f833d8d00c3ae89830e,0x89051d000000ada31e0000c3af0a1d000000ad1b1d0000c3af191d000000c30a3d0000c3850a2d000000c3142d000000004eed0000c385502d0000000048ed0000c385262d0000c3855f2d0000c385462d0000c3a31e2d000000c3912d,0xc3110e2d0000004d0eed0000c37a1b2d0000c36a1b3d0000c3741f2d0000c384262d0000c374181d0000c3741d2d0000c387262d0000c38f261d000000ba263d0000c326212d0000c356412d0000c37c412d000000c32a3d00000000453d,0xc389041d0000c3a3032d0000c3a3063d0000c3b00a2d0000c3ac0a3d0000c3aea31e0000c3a3181d0000c3a3012d000000c3433d0000c3b30a2d0000c38f0a1d0000c30a082d000000690aed0000c3ae1b1d0000c36b1b2d0000c34d1b2d,0xc3a5049d0000c3ae099d0000004f189d00000076189d0000008f249d]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 243 56 #[0x895e5732c1000000c05732e10000c3ab5e32a1000000a95e32e10000c35e3231a10000895e3231c10000c39b5e32a1000000985e32e1000000bd9b5ee100c3895e553c21000000a85e3ce10000009d5e55e100c3895e2f2d2100c3897b5e3c21000000c35e32a1000000895e32e1,0xc3895e32210000ba895e32a1000000ba5e32a1000000aa5e32e100000099895ee1000000995e32e100000000995ee10000008e5e32e10000008e5e32c10000c3c05e32210000c0895e32610000008b5e32e10000008b5e32c10000c3bd5e32210000bd895e32610000c35e5732a1,0x897d5e32c100c3895e3c32210000009d5e32e1000000995e3ce10000008c5e32e10000008c5e32c10000c3be5e32210000be895e32610000c35e3432a10000895e3432c10000c3a05e32a10000009c5e32e10000c38f5e32a10000c38f5e32810000c3895e32a10000c3895e3261,0xc39d89835e210000ba9d835ea1000000897e5ee100c39d835e3c210000c39d835ea100c38e835e3c2100c38e835e3c0100c38c835e3c2100c38c835e3c01c389837d5e3c01c389835e573c0100c3a9835e3c21c389835e3c340100c39c835e3c2100c389835e32210000c37d5e32a1,0xc38d835e3c2100c3a1835e3c210000c3895e3225000000a35e32e10000008d5e32e10000c3bf5e32210000bf895e32610000c3a65e32a1000000a15e32e10000c39f835ea100c39f8f835e81c38f89835e3c0100c389835e3c2100c3b3895e3c21000000895e38e100c3aa835e3c21,0xc3a8553c210000c39d553c2100c389553c322100000099553ce10000c3963c2f250000c39d7b3c250000c3893c322500c3a38f5e3c1100c3b3a35e3c21000000a35e38e10000c3a39d5e310000c39d8f5e150000009d7f5ee10000c39d8c5e150000c3895e323100c3a3835e3c21,0x893c0fe40000c3993c32250000003c320fe4000000c3993ca5000000003c0fe40000c38d3c32250000c38c3c32250000c38c3c32050000c38b3c32250000c38b3c32050000c3a13c322500c3893c3432050000c39c3c322500c3893c3231050000c3983c32250000c39d553c25,0xc39d813c250000c3893c38250000c3897e3c250000c3b39d3c2500c39d8f833c050000c39d7e3c2500c39d8c833c050000c39d833c2500c3897d3c3205000000c39a3ca50000c39a8f3c8500c38f893c32050000c3a33c32250000c39d3c32250000c399893c25000000ba993ca5,0xc3ac89835e210000c3aa835e290000c38e835e290000c38e835e0900c389837d5e090000c383615e29000000ad835ea900c3af89835e0900c389835e57090000c3a9835e2900c38983605e210000c3895e552900000000a85ee90000c389885e290000c3a33c38250000c39d7f3c25,0xaf895e32c100c389885e3c210000c3897b5e290000c3aea55e910000c3ae895e150000c3a38f5e190000c3b3a35e29000000ad895e1d0000c3a3835e290000c38d835e290000c3a1835e290000c3ae835ea100c3ae8f835e8100c38f89835e090000c389835e290000c3b3895e29,0xc39d835e290000c38c835e290000c38c835e0900c383615e3c210000ad835e3ca1c3af89835e3c0100c389835e34090000c39c835e290000c3895e322900000000995ee90000c3655e3221000089655e3261000000b75e32a10000c3625e32a1000000615e32e10000c3af5e32a1,0x553c07e8000000c39d55290000c386553c2100c38988553c210000ad89473c150000ad83473ca1c3af8983473c0100c39d83473c2100c389473c322100c38955473c210000ad89783c150000c39d883c2500c389883c34050000ad893c2d150000c3af963c150000ad895e3c15,0xada33c15000000ad9d3c1500c3ae89833c050000ad89833c0d0000ad89833c0500c3af9d833c050000bead833c2500c3af8c833c05000000c39d322d000000003c0fec0000c3613c3225000000ad3c32a500c3af893c3205000000003c07ec000000c39d552d0000c3a8553c29,0xad471b1d000000834705a90000ad8983470a00c3af83471b09000000784f18990000c3897804150000c3ae781b150000000078453d0000008978051d000000ad781b1d0000c3897851290000c3ae892215000000ad89221d000000002210ec0000c3aea33c15000000ada33c1d,0x360aec000000c34d0e2d00000000a3051d00000000ad0a1d0000000085452d000000834f1889000000c36c188d000000c3120d8d0000c38983040d0000c3ae831b0d000000001a132d000000c3130e2d0000000083452d0000008983050d000000ad831b0d0000008947051d,0xc3a3041d000000c3ae0a1d000000c3690a2d]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 56 48 #[0xc399895e210000ba995ea10000895e0fe000c3995e322100005e320fe00000c3995ea10000005e0fe000c38e5e322100c38e5e320100c38b5e322100c38b5e3201c3895e57320100c3a95e3221c3895e32310100c3985e322100c3895e3221,0xc3a35e322100c38d5e322100c3a15e322100c3895e382100c3897e5e21c3897d5e320100c39d5e322100005e3c0fe000c38c5e322100c38c5e3201c3895e34320100c39c5e32210000c39a5ea100c39a8f5e81c38f895e320100c3aa5e3221,0xad89835e3c010000005e0fe800c3615e32210000ad5e32a1c3af895e320100c3aea35e11c3ae89835e0100ad89835e090000005e07e800c3893c0f240000ba3c0fa400c33c320f240000c33c0fa400c399553c210000553c0fe000c3a35e3821,0xc3360a2c00898347050900ad83471b0900ad9d833c0500ad893c320500c3553c0728ad8983473c010000ad963c15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 := widePageBank dict 4 6 40 #[0xad895e3201c3553c0f20c3895e0f2000ba5e0fa0c35e320f2000c35e0fa0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at9 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound9 : ∀ i t, at9 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g8_0 : wideChunk book at8 at9 0 0 6 0x78de03bc6f01c003e3780e001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe8 : SafeN at8 0 6 := (wideChunkSafe sound9 g8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ j t, at8 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 6
  · exact safe8 j (Nat.zero_le _) hj t get
  · simp [at8,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 8 0x1002eefc074ec7c08d097c08800c00bbbf01dddf80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_8 : wideChunk book at7 at8 0 8 8 0x7e01bbbf005e077f005e056003e047e017c027bc6f7e5eeebde37840001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_16 : wideChunk book at7 at8 0 16 8 0x18014008004004007bbf01d002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_24 : wideChunk book at7 at8 0 24 8 0x1001001eefc07777e038006005dd780e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_32 : wideChunk book at7 at8 0 32 8 0x1dd780efc0378de00bc0efc027814f009ddf804f03b3dedf816001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_40 : wideChunk book at7 at8 0 40 8 0xeefc002f821eebde3781df1bc075f00f7de37816001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_48 : wideChunk book at7 at8 0 48 8 0x3c6f01c002003ddf80eeefc02f8021f1bddd781d001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 56 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound8 g7_0) (wideChunkSafe sound8 g7_8)) (appendSafe (wideChunkSafe sound8 g7_16) (wideChunkSafe sound8 g7_24))) (appendSafe (appendSafe (wideChunkSafe sound8 g7_32) (wideChunkSafe sound8 g7_40)) (wideChunkSafe sound8 g7_48)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 56
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x3baf763e077cbf797e003c16797e0405bcbf0202de97bd2f001e0b3b1f001e076001e44067c9dd7817 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0x13c8a01f81ea401ff00df900abc8055e402beec7c0a7c9dd7818 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 8 0x11007f02b111008f00fea0c2200dbddd78168802fbbaf049111006f00be4ec7c1fc00a7a900f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_24 : wideChunk book at6 at7 0 24 8 0x8f804f005e043c07f80cf7dfe18fc07781388880743c806ff80ef01be09b3c805f81baf777efbfddd79403f799e027c3347808 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_32 : wideChunk book at6 at7 0 32 8 0x15f201b5f201b4f0134f201b1f001e04fc13c4047c8809782caf0115ddf812 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_40 : wideChunk book at6 at7 0 40 8 0x35e4036be067de5f827cf900df2fc80c7821bf809880b78158880bf816f2059002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_48 : wideChunk book at6 at7 0 48 8 0x15dd782a2a816f06bd8f801af0435e978004f04bf806a2057c0b763e0053c10ebdd8f818d7809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_56 : wideChunk book at6 at7 0 56 8 0x1bf777e063b1f2025bf2775e0728819f02d0028f01141515403f826ec7c00bf821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_64 : wideChunk book at6 at7 0 64 8 0x1df201b002801763e0047c10f63e0003c10f3dddf818e793baf03940087816 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_72 : wideChunk book at6 at7 0 72 8 0xf7809ef809ffbd2f031ff013ef013101ef2203b002ef809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_80 : wideChunk book at6 at7 0 80 8 0x41e02a0f015ddf9012ec7c07797e4005bbaf01dd8f80eff809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_88 : wideChunk book at6 at7 0 88 8 0x20000bcbf04511040211797e0c208bc00781f8bc1dd7821f059d8fbd2f0043d8f80eec7c0078021001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_96 : wideChunk book at6 at7 0 96 8 0x763e01bc010d775eaa017c1501af7c006d102be206a9e0036802f102dd8f801f0043e5f80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_104 : wideChunk book at6 at7 0 104 8 0x4de097c06f828a033c117824f0612780bf043e0a2bc11f8178fde37c26f78deef3c0c7809f0c9ef001b7f001b5540b782a026 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_112 : wideChunk book at6 at7 0 112 8 0x35e00367e0265e027b1f023e0087fe0036819f102dfe09bc0bf63e03bc12f82c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_120 : wideChunk book at6 at7 0 120 8 0x1d8f80eec7c0e78021ec7c0df81dec7c1ddf821ec7c075775e04abbaf025d8f80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_128 : wideChunk book at6 at7 0 128 8 0x14003800800f97e03bcbf004fe0840060f001de5f80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_136 : wideChunk book at6 at7 0 136 8 0x68000b001aaa2a82207c0040068f001d4788012 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_144 : wideChunk book at6 at7 0 144 8 0x800800d3e02a9f0154f800e001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_152 : wideChunk book at6 at7 0 152 8 0x15f93c6f03bd8f8000f04200200357829f0335780a001f2fc0147821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_160 : wideChunk book at6 at7 0 160 8 0x2bf05bef2fc14797ef1bc17782ca0b7c9540f44402a200d6f80ab7c9dd781db3c815f81d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_168 : wideChunk book at6 at7 0 168 8 0x2bbbf763e0097bbf00255ddfaa8aa0882eb7dd8f819bfdd8f802cf0597f83bbf0057e0c28807001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_176 : wideChunk book at6 at7 0 176 8 0x763e003c010f63e204bb1f0025ddfbb1f03a00387800ec3c05797ef2fc017f830 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_184 : wideChunk book at6 at7 0 184 8 0xcbde67827f0510000005d8f82a800a03fb1f01d763e20c7c013e3e02b1f015d8f80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_192 : wideChunk book at6 at7 0 192 8 0xa001facf78def33c17783beefc16f8021cfc167801dcfdddf82bf0059d67bccf04fe0b2000151002763ef2fc19783e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_200 : wideChunk book at6 at7 0 200 8 0x2f2fc0844401a793cbf05f4f80ae9bc3818f828f069a7833f05fe0a34f0777e077b1f01dddf80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_208 : wideChunk book at6 at7 0 208 8 0x900589e378150010018805eb3c0755e02a004ec7de5f82b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_216 : wideChunk book at6 at7 0 216 8 0x835f11031b780adbc1aff031fe061af80a8403000c05f01fddf80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_224 : wideChunk book at6 at7 0 224 8 0x7004a02f811a66aeefd411000c4aeefc8810ca4244a0dbc14c4a4a0d7dd379034eefc41b788829 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_232 : wideChunk book at6 at7 0 232 8 0xdfe01f819801844895ddf9029804895ddf88003193bbf02948895ddf822001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_240 : wideChunk book at6 at7 0 240 3 0x30806801bf815 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 243 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8)) (appendSafe (wideChunkSafe sound7 g6_16) (wideChunkSafe sound7 g6_24))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_32) (wideChunkSafe sound7 g6_40)) (appendSafe (wideChunkSafe sound7 g6_48) (wideChunkSafe sound7 g6_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_64) (wideChunkSafe sound7 g6_72)) (appendSafe (wideChunkSafe sound7 g6_80) (wideChunkSafe sound7 g6_88))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_96) (wideChunkSafe sound7 g6_104)) (appendSafe (wideChunkSafe sound7 g6_112) (wideChunkSafe sound7 g6_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_128) (wideChunkSafe sound7 g6_136)) (appendSafe (wideChunkSafe sound7 g6_144) (wideChunkSafe sound7 g6_152))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_160) (wideChunkSafe sound7 g6_168)) (appendSafe (wideChunkSafe sound7 g6_176) (wideChunkSafe sound7 g6_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_192) (wideChunkSafe sound7 g6_200)) (appendSafe (wideChunkSafe sound7 g6_208) (wideChunkSafe sound7 g6_216))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_224) (wideChunkSafe sound7 g6_232)) (wideChunkSafe sound7 g6_240)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 243
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x1bc1400002f804f001e123dbf751e00fc01783bea3c9e67821a00fd5555400f835fd5e67bccf001e0de802f55555003e0d6f52759e003c1644007c007929292929293333060 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x6f80cf22266605f7e02bd494999819cf808f200fe44cacccc12a2ea3dd47ba8f007e01bc28751e2a017c12f51e2a013c12f51e0017c1e67834a0001bc015154015400f851 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x99caf9292911020f225252520c11f822f25252043e07fc9480b7a9012f021e037c05f809f1730f820f03fe44057c08faa901ef03be03fc057a81cf5037e06bc0cf8da89494888811444063c0bf911016f02be4aa03bc36c44053c09f92911012f023ea4a01fc3ac44a4a44a08a1e03fc077a93293333284f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0xc7d417fa93acf0698782ff5252666565083548177aa92829f504fe097c2ddde0a3d4137a82df059e13a22057e0abc9488814f828f550c53f826f525266650732f824f222566606b129292901e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 8 0x34f5001be0874f50019e0873f5104fe0873f5104de0872f775ea0097c1865eaeb3c0127830eb3d9dd79025aa40c7d495418792a845 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : wideChunk book at5 at6 0 40 8 0xaa0dfdd6782a2a82af09155541c7837f55775e0a8aa0a7c33d0051e05b6f0061e0776f5763e00bfc186be6a0043c12ebeaaf4bc007f834d4077815 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 8 0x3ff07de0f7dd67837f3d54416f825efdd8fbe4f759eeb3d5cafabb1f7a5e013c4575e0063c0ed5073e0a8aa05fc1cd555075e0e7d4c151540b7858aa0057c0d71eeb3c015f82c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_56 : wideChunk book at5 at6 0 56 8 0x154227aa9045f05455045e152077e0087c126ec7c010782489e0dbc1af833f085e103c1ff83cf7c9e001bd018f82ef03fe31e1f903ef003de0c6aaa82a2a81df0650bc8020fbacf06303d5400e7826 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_64 : wideChunk book at5 at6 0 64 8 0x500093e06a7780048f0453bd48023f826aa4137d5494257aa848f550b137c24faa84cf799e1022097e4a4a44412bc24faa85791e11fc8895959981f44f087e411bc011f840 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_72 : wideChunk book at5 at6 0 72 8 0x1dd78051f04354828fa92aa92aaa842a3eaa4eb3c1350f751e0137c16d0f200099e09ba8f5102d3fc8025f822aa013fc1454015154257851 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_80 : wideChunk book at5 at6 0 80 8 0x1d4790016ba8f31067e09fa8f00065e097a8f0759e087a8f751eea3c03783bea3c002f8025ea3c002f821ea3c0027821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_88 : wideChunk book at5 at6 0 88 8 0xea3c027f821a5e0eb3c0f751e00e3c10e000014bc0d00cc1bf991854dd47ba8f006be0cf005a780aea3c00277825 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 8 0xabeeb3c0081360220f3dd47bdbf077df80aec7c0754f00a5eea3c1edf83a8f751eeebdd47be4f11fd4782853f04bd780ac00000d00cc1cf991845 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_104 : wideChunk book at5 at6 0 104 8 0xa1e203e000c00363c02bf8083a8f751eea3dd47866afe015bc011781e157c1ff82cea3c01f7821f03c1d6780029 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_112 : wideChunk book at5 at6 0 112 8 0x45f01763c2a78044f05bd47ba8f0087e0c217803c0f781e0c700081e06617803c0f0abe0c7a8f2002de0790001a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_120 : wideChunk book at5 at6 0 120 8 0x2dfbacf799e00b60016bc02cf802f0756bc15d67822a167d5555400f82a041b3eaeb3c0078031800346f0170006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_128 : wideChunk book at5 at6 0 128 8 0x400010090170000bfe2217bc2ef806f0f77fc0000001014000402f852885ef00100104050211009e16e8805df5510541055003e146ef828885cf001e0e616bdedf81f8805bf1751e0afdbf0b7e00fc42cf83f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_136 : wideChunk book at5 at6 0 136 8 0x61f775e027c016e1f5759e023c018f59eeebc03f82c888880be4f12751e02812e4442e244ea3c307905ef0a5007c9e0008183c2cf8806f0b3f2780280805f06383c140002782a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_144 : wideChunk book at5 at6 0 144 8 0xcbea011fc01364f3504fea20ab27aa8826f1055a900ac7e097c00f63f5049e008b17a80bf1504d8bd40578822 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_152 : wideChunk book at5 at6 0 152 8 0x550d1eaa0abc1501cd5550d3e1a3d4d5414f82a058aa0a3c00d67f759e053c016d50cdeeb3d5409f82a048aaaa19fc337aabbaf55025e0a819e811f002d97c247801e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_160 : wideChunk book at5 at6 0 160 8 0xe5ea0b7c41171f0e1e06fc37f838ddea06bc2e786df079b3dd8fbe4f759e0a2f33c167819f78be1afc47eaf0097e008aaa86af55555095e0a8126849f002da7c15f801e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_168 : wideChunk book at5 at6 0 168 8 0x74f0b3e1dbc11f803caaa1d3d5543afaa822f0540b1b3c10f801edd8f820f0049d3c327862f0e7e1cbc38f86ef7c9e137c17781ff00bbe82e2cf870f03de00b6aaaaaa81df05406dcfc02678022 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_176 : wideChunk book at5 at6 0 176 8 0x222a203a193c419f88439a809f1e0218fc197831f1e0aeb3c1178f05775e08bbf8bacf063e00c7bf8030f0045dfd417f8022 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_184 : wideChunk book at5 at6 0 184 8 0x1ebd5d6781e80006af09fe0aea807f3eaeb3c0f4003c7869f071e0db40000040000043cf9868f01306fe1c60cf877f106de0c6197c27781f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_192 : wideChunk book at5 at6 0 192 8 0x873f0a1e07fefa87cf07fe0b7c780283ef04df7d5d6783df05bf3dd67803acf06341df812ec7c077bf30f3e1a1ebc20cfa8872f751e0f3df2788c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_200 : wideChunk book at5 at6 0 200 8 0xbacf100a3e00ae846f025422f812a0aa03e001efc3a7844f06d000f1e167c21f836fde201f3c217831fde0a0eb3c20f8039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_208 : wideChunk book at5 at6 0 208 8 0x1ffc15d67822800080819888200008879f20a5e11e02ea3c0c400010103701013110410110f1e4ea3c21ddd7810 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_216 : wideChunk book at5 at6 0 216 8 0x207c00042bf82b81f000ade009e20281f3c48410049e0784ff9e00157c114444410404443df9054f09f1104011101e4ea3c1fc07828053f04fffdedf801e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_224 : wideChunk book at5 at6 0 224 8 0x42fa91018a00213cc0151401555425427828100083f06705e00429882f33525541107505ea4400720002f03c104042c7818 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_232 : wideChunk book at5 at6 0 232 8 0x115eaa006227d44478802788f5100310fe6a00621fd5400c437a8001886f50029442faa881e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_240 : wideChunk book at5 at6 0 240 8 0x155545504411c6f8010aa233d545504419555511be233d54d0d54550442ed52001f17e00422fd400a457a8014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_248 : wideChunk book at5 at6 0 248 8 0x49788bf111e21fc48788af11fe23bc42f882f1109e8222ca47c8800c5155551541105721e4020623fc840a477aa8001cc45799991c90a835a8a8011 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_256 : wideChunk book at5 at6 0 256 8 0x55112de0682a2aa2a82213a89000f95f0100312bea400624bc48f9094f0065a892f352127eaa2a822132200158006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_264 : wideChunk book at5 at6 0 264 8 0x3a8f200035d47ba8f109e0b3a8f0107e0097a8f1107e084006112fe420765fc80400e4b790014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_272 : wideChunk book at5 at6 0 272 8 0xa001e63c00044f82798f20781e0223c1b6ea3c043f82486f019d4780095f04bd4790016ea3c8417821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_280 : wideChunk book at5 at6 0 280 8 0x9af1133e02f03c5d47ba8f751e221be67c0040c622666022209a37c06600006072066233c888c26f51e025bc10c5783bcf03fde7a8016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_288 : wideChunk book at5 at6 0 288 8 0xc40047781d90f01781ef03c19751e4005bc0f200035e0788016811097f10410006001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_296 : wideChunk book at5 at6 0 296 8 0x4df894f03700069bf139e24fc1540273c0acdf8009af0125e0dba8f0123e08643c01e07823f03c47f81d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_304 : wideChunk book at5 at6 0 304 8 0x3a8f0107e0097baf13de0086989ef355255455003e1267bd49d678000f06dd4789df03bd479012a277cd555444174efa91018 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_312 : wideChunk book at5 at6 0 312 8 0x151ea0052a90a7f5314be4aa28bc507aaaa86ba7f149ea27fc50f90a6f0a15452f8a4f55525147e287d9495435d178a1f25266566607f41e4ae5fc84ff93395f26662660d31751eea3c427832ea3c441f821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_320 : wideChunk book at5 at6 0 320 8 0x159ea028bc11d67aa80a1f759e0daafd4557bbaf00141e116abd41ddf809ff06dddfb3baf204b53ea2052a7d440a547a8014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_328 : wideChunk book at5 at6 0 328 8 0xaff55777eeb3c01b62b3cc0d0cc52faaa844954052781daa0a8aa28fc15577bbbf003f5456fbbbf551541108355545778adf5535775eaa2a8221a29000b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_336 : wideChunk book at5 at6 0 336 8 0x2c3c1d47800abf06d61e00f03de0780aaf08b751e622a7c13d4780c83a8f751e027bc1b751e42006ba8f00759e096abc54f8acf15fe27bc453f805f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_344 : wideChunk book at5 at6 0 344 8 0x3baf002583c0f0751e02bfddd784ac00ccc040f781e00002bbc16e00f03c00c0e40cc56f911185cacf0779eea3c17779ea005a8007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_352 : wideChunk book at5 at6 0 352 8 0x751e004ac7c8381d4782b80180db2f10003165e2c7c00fd8f80c81d3787009df0618081812 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_360 : wideChunk book at5 at6 0 360 8 0x365759e666060b6cfc0005a78059f13de126d3c1d67bacf05d67e0a052cfc008775e0fafc10e00603af6fdd4780827 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_368 : wideChunk book at5 at6 0 368 8 0x81809eebc00960000eb3c00f4cc848c24f59eeebc0e800cc59f814eebc009759eeebdf5f82c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_376 : wideChunk book at5 at6 0 376 8 0xd95d67999881831eb3c075dd78014eebc009763e0380070169ef6fddd7833001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_384 : wideChunk book at5 at6 0 384 8 0x5005416dea00a8a00a8aaaa16adbc1401d6780833a10fd541515400f83d87ea4eb3c0007835eb3ddd781db5f0775e0009ed7c1d8f8023e759ef9bf80417839 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_392 : wideChunk book at5 at6 0 392 8 0x91f5220039001171e2ea3c17c005c78b7f1087e0eae3c15d67823a00ea8b7f555555003eaa8126dfd5d67800f006517b7e4eebc5b7803a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_400 : wideChunk book at5 at6 0 400 8 0x179e0a0000eb3c19ddf8080baf005777e2ec7c45cf8036b9f20845e1c247c1d60202605aebc05cf81fb9f0021448f9aaa8aa08836 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_408 : wideChunk book at5 at6 0 408 8 0xc1f25100041a0016406260a200200028424e00282303c4045f78b6f179fc213c5060788828013acf107e2ffc2adf78000000200028000bacf0b70000441000040005ef8a21985ebdf0004000100004005050a940d005e781a02a81202aaa85a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_416 : wideChunk book at5 at6 0 416 8 0x300589ea30fd45078036c3f5777e27fc01942ea3c55edf83a8f108711117111117b7e02307c45f78628888880e980d831a0ea3c460f80b6f1e1109e15fa8f0502759e20fc61784b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_424 : wideChunk book at5 at6 0 424 8 0x1d4782bbbf2759e29bc637856d462f9aa99e998a5f0340a155405278022aaaa28fc150155555ee535355102540874003e2f980a2f004f8beaeb3c50f8032 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_432 : wideChunk book at5 at6 0 432 8 0xc8f000777e09f27c064783baf065020e012be092462cff84054f833e9bc0838054783185f01987fc317c63fba8f16fe029fc431e3fa8014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_440 : wideChunk book at5 at6 0 440 8 0x5759fc0e9bc45783880c5f030f1e2b3c1d600b33c1d3780870baf113e13733c81d37870b9f111e1272fc064f80000c4f157e1372fc0004006578c3f155e1472bc1ddf81f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_448 : wideChunk book at5 at6 0 448 8 0x6020604b0301500870096f04b800809a01ec8f21074de1c02bbc21600420323c9d37981e99f098699198adf1078081812e9bc3808045f831 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_456 : wideChunk book at5 at6 0 456 8 0x466f903a6f0e0125e10a074de1c0247c1870103e6f0121e0cb11fe046041c025fc126032bc85a78c7f171e2bfc2ae00606020609a8081013 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_464 : wideChunk book at5 at6 0 464 8 0x189090999a88183293acf11759e020ce0478000ba8f05d1104114012169e24ea3c27c45023c4809059f91044cdf000129e09f37c0049f8239d80081808182d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_472 : wideChunk book at5 at6 0 472 8 0x33fc0000040005e0784388cef011141110195e4f03c2d400001000010570410111111193e4ea3c25d000400004404464793c0f0af0103a8f03b1811ea20ea3c17c03881d47824 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_480 : wideChunk book at5 at6 0 480 8 0x40804e0602a759e4000ef3c1840041de78200018088080a08d0f10174de0028333c49c05df8b5fe131e2bf43c84009d8fbc0f07d000440100067f888cef00197e2e02cbc58788e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_488 : wideChunk book at5 at6 0 488 8 0x282222222347c4466f909bf0b5000103c0f04bbc0f023001a3e404026bc1bf00810099f04f002000103b03013800180081826 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_496 : wideChunk book at5 at6 0 496 8 0x1100b1123e052751e02067a8f011a5e097005802809cf029800080081026 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_504 : wideChunk book at5 at6 0 504 8 0x4601a02026201620174fc0040c69f888148018805 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_512 : wideChunk book at5 at6 0 512 8 0x8882f029a9e03353c066a788814880588050019d47811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_520 : wideChunk book at5 at6 0 520 8 0x1500b301abe0630001546af99a90826d5f51203113c6f02b1291a9110228805 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_528 : wideChunk book at5 at6 0 528 8 0x82401e07908280929045d8d95de799c990983d90058889e079095971110418d888bbcf111120110899bc0f333333373307be078812809e37819 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_536 : wideChunk book at5 at6 0 536 8 0x4201a78de047bcf5025b1b2999c91182eef3cc386af829de6781019cdde799999a11999841889488849649f379041 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_544 : wideChunk book at5 at6 0 544 8 0x89e3781584034020264a42000bbbcf278de08763dde793c6f05dafe22406235fc6b7f0d3f16bfc1175bc89e37823 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_552 : wideChunk book at5 at6 0 552 8 0x2100d13c6f02b01fc5e37822babf1b3e44f1bc1b500713c6f02b5de7bbbf043ddf80e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_560 : wideChunk book at5 at6 0 560 8 0x1b5e000536bc000a4002c0a436fc0ef35e36bc6cff0d4fe08712013000bdd780e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_568 : wideChunk book at5 at6 0 568 8 0x383c446f78882bf4bc06ef80e0f1bffc2effb82f6ff88dcf1104f11290dcf22125845e41222252235202055bbefc7c6f7bb5fe175fc14377df0fb99f1b9fc2e7f8286e78010 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_576 : wideChunk book at5 at6 0 576 8 0x1012811a90101103689494849d37903189471f9112bbcf5274de0415e21c5ea424a444a37bc24448446ef90e2f21c3e5c333c65f970748870f929112928dcf74de415e25222252220551006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_584 : wideChunk book at5 at6 0 584 8 0x44a4464a44040ba9129191a910103398d541540f50100010371291a9101026aa6aa606aa09e25123520204d1110109291102e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_592 : wideChunk book at5 at6 0 592 8 0x225222125274de40e6a98e5f553351c9eef3d542a4393c80af278310188944888895d379039c00c00080f555532220004f01011a911102a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_600 : wideChunk book at5 at6 0 600 8 0x14894948408978841dc44a4245c000aa074dfc207602220225222206512911291093e6f207b01fc889d3782aa44aeafc88737909293a6f20b9554cd54c72fa9283a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_608 : wideChunk book at5 at6 0 608 8 0x239fc043841240060005b5050595355551d5e1075533555551d1e3a7d40265001d1e007b0005025281091009a990103aab9af1cfe39bf866ff049 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_616 : wideChunk book at5 at6 0 616 8 0x315151314210337dfe116200ef3c051e0783789e07812093f2f01abe12e2fcbc484106f03c0c0d0cdf7f83caafbfc854813781e0f1bc10f3f80870820 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_624 : wideChunk book at5 at6 0 624 8 0x42e40a024a40aa22324206612004057010133139210006dcc4407c4875f8893bcf129120097221111422210227e5e122000080000102002081184f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_632 : wideChunk book at5 at6 0 632 8 0x8b8d8910edf147117221c5e4e5fc47078d7f2151141110117a5e43b7c8767970d0f19fe5c1e221d9e024244aeefc4002645c44889dcbf88b910e1f272fe237fc6b793a6f15191571710012122100630090091290800328048048856484001d48000010003801000108ab858 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_640 : wideChunk book at5 at6 0 640 8 0x808808c94888819502152301325210007f00000234484948c4555c19d153535505525067129192910102a804805de792908003d888b909397f1111d7e4438fc8546c79092889 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_648 : wideChunk book at5 at6 0 648 8 0x4040444eefc48777a914850eef62103112911091293a6f207b093c6f03309090889091383280404c085484001b500010000204f1111128911913836 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_656 : wideChunk book at5 at6 0 656 8 0x1127112122010006b0111129011111036a042ae43c7c04894840027512512521e1e22aae10bc3c84477f8278b88889405f11211cde4367c44035448445de789489003ca2a6a6a2ef3d4777aa92851 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_664 : wideChunk book at5 at6 0 664 8 0x111110141e5e02239fc86d780062910888911091583584034024042a40242000ea22101d0735e3cbc78ff0d1fe09325222521022521207b1112891111711583a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_672 : wideChunk book at5 at6 0 672 5 0x8000980c0560a8aaa4a3abcdd8f8dbf250b70500202b2810110009928080042 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 677 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_32) (wideChunkSafe sound6 g5_40)) (appendSafe (wideChunkSafe sound6 g5_48) (wideChunkSafe sound6 g5_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_64) (wideChunkSafe sound6 g5_72)) (appendSafe (wideChunkSafe sound6 g5_80) (wideChunkSafe sound6 g5_88))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_104)) (appendSafe (wideChunkSafe sound6 g5_112) (wideChunkSafe sound6 g5_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_128) (wideChunkSafe sound6 g5_136)) (appendSafe (wideChunkSafe sound6 g5_144) (wideChunkSafe sound6 g5_152))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_160) (wideChunkSafe sound6 g5_168)) (appendSafe (wideChunkSafe sound6 g5_176) (wideChunkSafe sound6 g5_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_192) (wideChunkSafe sound6 g5_200)) (appendSafe (wideChunkSafe sound6 g5_208) (wideChunkSafe sound6 g5_216))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_224) (wideChunkSafe sound6 g5_232)) (appendSafe (wideChunkSafe sound6 g5_240) (wideChunkSafe sound6 g5_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_256) (wideChunkSafe sound6 g5_264)) (appendSafe (wideChunkSafe sound6 g5_272) (wideChunkSafe sound6 g5_280))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_288) (wideChunkSafe sound6 g5_296)) (appendSafe (wideChunkSafe sound6 g5_304) (wideChunkSafe sound6 g5_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_320) (wideChunkSafe sound6 g5_328)) (appendSafe (wideChunkSafe sound6 g5_336) (wideChunkSafe sound6 g5_344))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_352) (wideChunkSafe sound6 g5_360)) (appendSafe (wideChunkSafe sound6 g5_368) (wideChunkSafe sound6 g5_376))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_384) (wideChunkSafe sound6 g5_392)) (appendSafe (wideChunkSafe sound6 g5_400) (wideChunkSafe sound6 g5_408))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_416) (wideChunkSafe sound6 g5_424)) (appendSafe (wideChunkSafe sound6 g5_432) (wideChunkSafe sound6 g5_440)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_448) (wideChunkSafe sound6 g5_456)) (appendSafe (wideChunkSafe sound6 g5_464) (wideChunkSafe sound6 g5_472))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_480) (wideChunkSafe sound6 g5_488)) (appendSafe (wideChunkSafe sound6 g5_496) (wideChunkSafe sound6 g5_504))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_512) (wideChunkSafe sound6 g5_520)) (appendSafe (wideChunkSafe sound6 g5_528) (wideChunkSafe sound6 g5_536))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_544) (wideChunkSafe sound6 g5_552)) (appendSafe (wideChunkSafe sound6 g5_560) (wideChunkSafe sound6 g5_568)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_576) (wideChunkSafe sound6 g5_584)) (appendSafe (wideChunkSafe sound6 g5_592) (wideChunkSafe sound6 g5_600))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_608) (wideChunkSafe sound6 g5_616)) (appendSafe (wideChunkSafe sound6 g5_624) (wideChunkSafe sound6 g5_632))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_640) (wideChunkSafe sound6 g5_648)) (appendSafe (wideChunkSafe sound6 g5_656) (wideChunkSafe sound6 g5_664))) (wideChunkSafe sound6 g5_672))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 677
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0xc7817f02de057c0a7b9bf027ee6fc097b9bf023ee6fdd0fb9bf743e043c07f80ef01be45f11019e226e6662266013ccc04786bcf13111017e02bc04f803f00fe19ea808f00fea68a86a6a6a68a86a6b494955546e6fdcdf800f185806f333333009e6600bc27ef3578be017c01f801f09754027803f535353535353535aa3a3a33737ee6fc0078aeaa00bc00fa9a9a9a9a9a9a9ad2d5551b9bf33737ee6fc00798c5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x2aa9a9a9aa982a2a811f09d6782bf353552aa0a4aa03df47461b2af053e0a3cd68d6aa82928ea8087d187b9fc137aaad1b9bf5aaaa0a4aa01fe1ce5f049e6a6b55434f5406be8c3047e08bd410faad51b9bf53aaaaa0a4aa033e23aa820f03fea6e6fd5caf9a9a9a9b9bf5743e6a6b407bd5d0fd5551b9bf3737e3e6a81df039ea6a6e6fd40df9a9a9a9b9bf5743e6b55406be80cfd50d3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0xaa113c21fa9a9b9bf5085e6a6a6a6e6fd5d0f9ad51b9bfa083f546e6fcdcdf8f9aa6a6a6a6a0a8aa063c255a737ea6a6a6aaa0f7d54d4d4d4d4151540bf89481e0ffd4d4d4d41f783cf53535065e6a0bbc167a82af04fe097c11f9e808f767e66083c0ef816f3279f783df079eaa0c7c16f99a83bf075e0afc14f824f3073eae87cc1c79837f06de0d7c003fa01ff039e057ca9d535353555505455029e13aaa834f067eaa6e6fd554197831f3533051e0a8aa04fc58555061e0bfd54dcdfa9aaa82ef05be66a6087c151540df8b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x53f030000a5e147c287807f0b79a84ff3533350343309de066661a27f9a9abc1f009be0f6a84ef09bea6e6fd5caf9a9a9a9b9bf5743e6a6a6e6fd5d0fd5551b9bf3737e6e6fcdcdf91fc00d4267801e9a9848f300308de07a066113c8c4d4cf008fe60a00612fc2578043f0cf5424fa9a81bb2f513555091e11fcc0cc0151542178a68de117d554d40f684ea82a8292a820f87d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x163c0d4002bf80045f08b5fc1e6f8022ade4622097c1556f217bbe62093c1cd5f079be62060008fc22d5f03000a9e0008bc20d4f079be0087c18e0014fc00d0ccc00cc047999860 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x662066177c2e79881a19883cdf03403305de64626b10005be076df85af300055e0d6df981bddf7bbe00a7c245af30051e08acf8180027f05567c0c0000137832b1e0f37c00400237841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0xcc30780000001a019833f3230c19981861f0c1e616bc00d00cc19799187acc0018f81dbfe0a0015fc024f83dcc00c2ff801a11803cdf034033091e64620f00008fe076ef8000054f0061e0f730b9e00000017bc0d00cc17f99186f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0xe7e66000e3c1572f0e3e0e7c003878067f0a7bfd40080025f8836dde1b7c367806bf5743e068260f77deef851f017e28f57869f000d1e019fc1bf853cde66206220dbc057bc5f0a997c327863f00bde18bc0d1e2f903ddf0a1ef07c257835f17387c000001a782e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x1dbc3af80028007af0f3e0103c31e8661dbc00d0cd4003c7877f03403307fe64624a8006ef0cbe00fbc1e600000dbe193c01ef844ede00016fd002b7874f000e7e81cbc37f86cf0d5e19bc31f8053f4009fe133c1e780cf200de4afaf80280071f0d3e00efc286006866600000680660ebcc8c30f4f050073e0001c3c347850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x105e261f7de2f83281f00000000090011100ffe2017c3744c006e42203cccc84dc84cc02799b91987cf0f701e26f17c83ff803f10f7e1634000004003f7800006886800008006987cf013005e2a7f780000000680800480087df00f7e007c42550f9e1efd4d4d4d4d4d4d4d4eaaaa8cdcdfb9bf001e67ae6fdd9f8d8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0x115e000000800001a000002000227c024010444787bf100fe3022222022202222e034205424e02ecbc3c4767e928e8821fd251d9fba3b3f9474109e023c4cc410fe08800820808008088ecfc00402405c02404378b8885f107e01fc72c848000482080000048208024883b2faa172739e27a2e2e222444e282222444e2822e87c91ea89c5d978a3aa213c41fa9a9a9baa1a9a9a9baa555553d21b9bf737e003c6144084044417880881f1101e2021fbc8037888 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0x91f121e6a6b55555403bc69cce9cdf8798ff11dea237d568e8eaaaaa806f852079b8889090889397f12111119e4422fc851e07f880f019e4222bdc43f8dd888cf111111131201113e2402fc0503b4422fc4484485c4c488057888f210be1ea240ff00000010000000100000113e2e2002e0f17c04f8b3800000020000000200000820013aecfc5c4cc496800048208008af000d0904d767e21a0012082061f3ccdcc0478cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x154d4d4d5555540a782a04eaa28fd4d4d5545178a1f5533555085e0a821eaa8a0f13fea6aaa27bc4efa99894f55037e0a8266aa89cf137ea6a6aaa26bc4cf9a988df55025e0a8286aa9a9a9aa9aa811f05409d31e25fd554e8e956aaa820f85206a96f12be253cd68d6aaaaa80d799d39bf1a7a312927e24bd554eaaaaa80cf85205e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0xb4f00a167e0a087c1f66a202cbcd4cc40f458fa880199820f103d11765e062c3c4d45e0f81ff00ab63e2c3cd4d6a828ce80e80f6a80f7852082aa6a6a6a6aaa063c150255a737ea6a6a6aaa2b3d554d4d4d4d5540bf82a098aff15dea6a6a6a2b7c55fa9a8a2f3513de6a26bcc4c7896f127e247c47f99844f03be05bccf4427bb3f2995be2b3c55faa8a1f13be267ccd45578a9f12be243cc54798a7f314de297c527843f039e057c041fa142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x173e0000000001a1073c587882bf0db71e000000200002263c23785ab8f000000d00000900100112fe117c3b440445bf88b6f101d10112de20097c407442c45bf89808888a880e895f1049e21ba22dbcc44a7a82fb5f000167e01a00000224fc11f869b5f000000d0000001169e0224bc117879 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 8 0x6800800008a1f08fe10a22022062062022f7c225ef8000000a8000000a8000080681b9bf313737e27aefc00000000000040000045a78a0f061e217745d78000000800000008000008bcf313fe0260bfc546806800001e8068bbf175e01a001a00002dbc59f989ef01305de33b40c0044ef82df06d73e000000002c7c004016785a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_128 : wideChunk book at4 at5 0 128 8 0x657800000080048008c5f155e0efc38e800000688686800000800000818a9f013075e25b27c000000024064788008c3f073e1c71fc000000000244000454784bf0d58de0317c0627a8c3f506fe1630bc60f8c0f00300179e1a02ffcdcdf80041cf5114fe12bc1b7835f1b57de0000000020012002028fc24f86ed00d0000d010017de00021a001a020628bc04c2478a5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_136 : wideChunk book at4 at5 0 136 8 0x19a880cff3533103435103330313703d3309de20682933fc0c4d45e0f8804df009d97e00032bc00000004000240046778aff081e2534434065f8000068868048008cdf315de0260ffc4e440c440f4407440c40c40466786480080048008c2f15be0fbc2b72de00000000200200307c56783df0e797e000002002e7c00045bf8000c9f0018fe231bc6078b2f157e02133c1e78f2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 8 0x2000000802000002088d1f00001700016be2e02157c54697800000000008080848d2f000004000d00101091000044040fc468f800800820082000088b4f20a9e1ea02222347c0450404100004459f93cdf0fd00004000006878cff0001009fe1a343c0c0005e0f833 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_152 : wideChunk book at4 at5 0 152 8 0x34fc0000010000004004042a69f800200001000100848800240206e2022420280202a20220136222444e222e2306bc8adc851dca7888b7f272fe442415bc84624444045c84050404484040742ec844444048414c888085c888445b7a8809854 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_160 : wideChunk book at4 at5 0 160 8 0x88d5f0010010400011179e417bc3540404000001004040904171400004111a3e002efc5c042ef8c08e53d11251d11246b7b8d5f972de2ebddd1fa605cf15100000040100000104100000400345c04c41c00040050c06c0040500c80c830c0000010040004001a9e20800002e0002e3c5c042c78acd4f000000000091001010afe17f53c00100004000405e6f853 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_168 : wideChunk book at4 at5 0 168 8 0x88088888909088208088c1f20c9e1be82236fc44484b0446afa394f111b5e2363c504484adc486878c0f2117e220bc337863f23511b5e0020020806022367c831786ad8f0301afef17c01d4004400504440000500c80c82ec0040000010040004170004001a9e208002fbc5c042ff8b4800000000002f7c44c4256b78000000800080840 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_176 : wideChunk book at4 at5 0 176 8 0x40000040436f830800383c0001cb7808020000dff104000d01835e00031fc44678086ff0d9e3bf7fc0000006f780080086bf0b51104010400012b1111bbe4373c48637906af12311a3e002822220022208020800022317c834f89688ddf001000140187e252208000241a3c416e7800c3f50000cfe10a202802822224224220802080002230bc832f893 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_184 : wideChunk book at4 at5 0 184 8 0x8060000000333c48c423410400400171004001c1e2236fc0065f8b80876f13f0000004000005c0010006a7888d1f00195e2e021d7c55c000100000193e2e0002e000387c446ef8874f12f93e2002000387c0046e780872f0d3a9e0008000000000000122002021c7c3df0f800000004800800800870f0c70010000000040000024400404377872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_192 : wideChunk book at4 at5 0 192 8 0x8000200800800082080800122e000202a20e0000000200004880008087af0c510140111110401040001119de41e7c3bc1040400400041040091700011150df0000010000000024400004043c786ea08880a008888820000888cdf20efe1de0000008020000068868000080068b8098838008800a1880000a019019059 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_200 : wideChunk book at4 at5 0 200 8 0x3bbd4dda7a8edf65a737eb54b54e73eaaaa8692a8507678ebf843e6b46b555545534644741dbabc74faaad1b9bf5aa765f55555434954216a8e8f1cfea6a6a6a6a6a6a6b4a75546e6fccecc4e551cde397d4d4e550d4d4d4e550d6aaa692a8dcdfb9bf3737e6e6fc6ce393d98ccc71f9999a08850e4f35551c5e00bea8e3f1c5ea6e57d4d4d4d4df07a9a9ad3a1f5aaaa3737ee6fdd9f9dd8e3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_208 : wideChunk book at4 at5 0 208 8 0x40fc817a9a9a9a901f1ffea6a63e7d4d47a78f2f51e1e3bbc7678eaf31d1e638fcec737bb3f33bb27701f201e3ffd547c78f3f3351fde3f7c78f8edf1d7e63f3d5d0f8eff1f7eae87cc7d78e7f1c5e2397d044a7d5353535555551541108f98f9f1f1e2a246a63dfc77fd19999b9bf23921351435547b78f5f553737eaa7aaa3d3c79f9aa9c21f551541116b554d4d4d54d545504423f978f1f353552aaaa1a43aa3110cfe1e3bfd4d6aaaaa8ce9cdf954909d076 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_216 : wideChunk book at4 at5 0 216 8 0x19a90bf3563353313433133110c30bf35355004b909a90af6213b35320fe426417ccc8dcbf89119598a68578906f3255213213e4214ea908f53503d513739eaaa41fc8379a898aa8aa088a382f904f555350a765ea27755435543482221ea9a9a9a9aaa8aa08843b4e6fd4d4d4d5548079a9a9a9a9aaa8aa0888d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_224 : wideChunk book at4 at5 0 224 8 0x227e0600003a7c1a44bc1e6f89000105f08712f03500223e00413c23c47c1e6f8024c00887b3001e98019b97f331c7e44461ee21e060aa0043fc871784bc00877b001c998019999998e6f0d10ef03050021be433c72f852 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_232 : wideChunk book at4 at5 0 232 8 0x233e00603c3c408bf8438cf98180eff10231e10e2ff43474e6fea80c4d0442a45bcc8af81000eef07f15f0320795e03b7c1fc53de479800ecf06f14f3037bbe03afc1dc4fc0c400757830 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_240 : wideChunk book at4 at5 0 240 8 0x239e000003dbc186646fc000000c0e40cc7af9111868ccc0c8e791bf33672bef23c0c0e40cc7a7911189999a800f3f0491af0500223e0423c1fc5caf889008980e901004ccc80c8d78b395f20342079be607206641fc888c4d40c9400837828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_248 : wideChunk book at4 at5 0 248 8 0x93f998800faf06126f24be3f3c04927923f10ab22f512022213e20e243e483c8ff891ef5743e0a268f2bc5eef90ff219e222b700119f006606d0661f3ea44c2068cc477c4446046003e3c0818e600000060720663dfc888c2ce6477c88544cdcdf998189a08864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_256 : wideChunk book at4 at5 0 256 8 0x1800d0c95fb001a1a92df00259e607206640bc888c51d500243e0407c18e0000241e0403c1acafc008af8114f90253e467c94780127f424de48bc8ff910f021df2042fc8578fff2221c9e49a55e00aa00497c07f7847c800d0cc0000c0e40cc7ef911186994f8280fcf0200249e11e51ea04048fc7df83b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_264 : wideChunk book at4 at5 0 264 8 0x4e7c4c54449c7937f1cbe14b26dec66664d7ccccd0cc284dbcd55e0f934f0077549af934f5372bea6a6a6a6f83d4d4d69d0fad5551b9bf737eecfcdcdfb9bf001e423267ec66666664c7c88cc284cfcd54997930f06f5498f930f535353535353535a5aaaa3737e6e6fcdcdf99dd8c295f92af000525fe004bbc081f865 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_272 : wideChunk book at4 at5 0 272 8 0xcca7794df2555353299e51be8ccdcdf81a1993cf3555161554a5f94af553737eaa66aaa527ca479aa9943f551541117347f28dea6b5554674e6fc292a89df9d55086a2fa9bb4f5289e50fd69cdfad52d53b2faaaaa0a4aa275e2ee85e507cd4d6aaaa8a9e8c8aa832503c9ffab2ad51b9bf5aa3aaaaaaa1a4aa10f549f793df53279eae57cd4d4d4dcdfaba1f3535a277f44ebeaaa8dcdfb9bf3737ee6fc8be224e7d844dccc44cccccccc73786c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_280 : wideChunk book at4 at5 0 280 8 0x557c4c44a1782caaf88bddf31283e0eea9e0600600503c1c553c0c00009ff834c40a9fb081e998819e99935f33230e153f0315102a5e547c09a7856cd4d4a879b14ef53353293e51fca2f942f281e6664d7cceccc9f7999e8e5a8794df291e6513ca0fa946f5329fe4d3c49ef809d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_288 : wideChunk book at4 at5 0 288 8 0xccc00cae795bf33600343379be006072066527c888c5560a00523c10d6bc40c0a3f80158f0875af303028de00567c2a7852ac78551d39bfaa0341309957f32ade0f37c000a2f84eab781803caf795e0513c27795e0f37d4a1f834 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_296 : wideChunk book at4 at5 0 296 8 0xf37d544de57bddf2a5e4e3c02f57bccc00de578151f029fef07c32e012b5e00c0c82cc53bd804d198aef9993088a60600537c081766000000068066533cc8c28e6577c81540cdcdf9981a0985cae7bcaf00000297e0ff32b7e0000f2bc00c0e40cca579111877 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_304 : wideChunk book at4 at5 0 304 8 0x593c4b1f888800038b1f80962f00518010961f062c1e0642760042607a667c261a64664c7c57d87c04c094149d5f8392f0261e19ac1e0022001a00001a0600206187002bfe0c806600007a664246186bfe06a00f07c01a55bc4aaf95af179be57bca9f8950f273e04dbc99f8a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_312 : wideChunk book at4 at5 0 312 8 0x2d5e06a00f07c1f5f843b4f8000800680000698008185dc44b478b389998899919e9999d869b478988bc5f2cfe0210ec7ea2e9bcb378f161f12bfe4cfc3659bd40080b1790392f0265e16a2022022c202583c48404b2f93067b2f8000800000068080081859 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_320 : wideChunk book at4 at5 0 320 8 0x5c7c0c01e0f8030d8c0b87b1b16ff0335783e066fafc848c415c3de0f9abacf0783efafc2ae65bfde0fb0ab001eabacf033031030efa00e5bc000c00b7780396f000d30d090002d9e07a1f3c4c9af8cab7780000000068016bf00090032dbe01efc9a7899b6796bf530a10aa0aaaa0a13a737e1cf002d5e0c5a7c0cc0000f4cdf5f909187b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_328 : wideChunk book at4 at5 0 328 8 0x6001ae9e0f07cc125d3cdd679bc1f06773f00020004b73f03500004b72f1312d9e2060d2e5e2265afc145c7c1d6798002c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_336 : wideChunk book at4 at5 0 336 8 0x40000011000400010004002d3e2e2005dfc450584ede3c01400012ddfc000040000000340440c2ce60065e3c18bbf811801801e999091878c00055dbc0001e0f8030ccbaf8000003c1f003d3321230c998819976f2ebe66c597cc41d67801e999091892 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_344 : wideChunk book at4 at5 0 344 8 0x15ff050074de00c302403330000003d3321230ad7bf05000783e0c2f5e0a0040096f3e6605b7de2fbc1f08d80400ba783316ff6665163560c3181bc1f03b98018000001e99909184a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_352 : wideChunk book at4 at5 0 352 8 0x2fdeaeb3c2802a86a8284282c6205f7d85b00cc4040f4cccc848c36df7c4d441e0f8034be795ff00050074de011f201997cf06403350074de007a6642461f6803a6f003d8001dd78022be78000172f2f7e05d3d00bd7ba6f2f3efd3c00b8796ef2d5e5a3c8489b78f1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_360 : wideChunk book at4 at5 0 360 8 0xcc00000000f4cc848c2360fcbf79820c1f9bacf3783e0cf05e6607c1d6788180047c0f8183b1f0059b1818980f6362ffe066276a5fbc384cf8c34c8cc71f8aec07bc1f130725eaeb3d4e007b92f01c5e20f32ffef07d945800f55d6781981881877 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_368 : wideChunk book at4 at5 0 368 8 0x623c4c45e2f893c1f30de015aa987f30dea6a72a8e6fdd9f9a9a9a9caa39bf767e6b547348e6fdd2fd51b9bf3737e6e6fdcdf933c003af801a198001a019985f3230d9d7c0c14002bf854f0309e152a985f309ea6a6a6a6a6a6a6b4b55547ae6fdd9f99b9bf737e003cc6c607f84c1fba6f301e5f7f88072786cc020060fc198bffb3328b19ab0658cde0f819 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_376 : wideChunk book at4 at5 0 376 8 0x1fa7800004880083c5f10afe1731de22060002633c42a784f809800018bf0061a00001a600637c000034434000344c5f998af03b30be2c31be00000001a00020012002633cc4f8984f11d8bf00a00aa3737e01554a3554192a98af313ea6ae6fcd4d4d4d5cdf9a9a9d39bfaaaa3737ee6fc0079b9bf737eecfc846226e623cc44dccc44dcccccc3f9999e880 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_384 : wideChunk book at4 at5 0 384 8 0x198198994f06327e064276064bcc9ef7981e99f099990f16b94f013323e4a0a5033c1c9798ff0db93f00011000d0000000d30010130db92f03d0323f415a1540634755541b300255ec00686006072066643c888c3a4abc0c1540088f818ff09754c8798ff535353535353535a5aaaa3737e6e6fcedcdfbb3f33bb1ab000104001fa7800218ef0031be0008623c4883af8a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_392 : wideChunk book at4 at5 0 392 8 0x2000202000880020200088480b8a0483b2f144aa13d10010908010908148091093a1faa20912739f5444e22ecbc5fd5331e65fd4d1cafbb3f54353535347c1ee53d50d4d691d0fba5f54aaaa3737ee6fcdcdf9b9bf26732be2a0f37c5d378194f1e02255e1c3cdf502763e40f0bc88f84f80000800064fc0011801cb78006100913085cb788195f10325e00ff2be202ec7c4c8f803f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_400 : wideChunk book at4 at5 0 400 8 0x44d17888890888898900e980d864c008548d0f8319ef03213b52372fe0042a4667a6661fc4eccf8cc9ccc7378f1d0f809182829a0f21533fe061bc5c9788e5f1219ef000012000d000000000d00900b203131132000765e01200841434133622828424e282677c4530cd78a10d938a5bb3f1414212714330fe6663cf8c737903899df110140110141111b00100014212700141172339e24e0266fcc37997f725e397c8944335e0801202e280008088ecfc004410100040240ccf8a2198c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_408 : wideChunk book at4 at5 0 408 8 0x555725ee4bd54cd554d5f9aaf55334feaa204a826b53e6a3d4d3f9ad5551d55553b2faa277e1482474dea6ed3d4d2fad39bf5a3737eb554b5555544ebc2905842242224e4ae5fc449c8d279091a3f127e1e623cb478927139f343e4677c76e93c84c4d078abc5f0271e216a268fc4444445c444c445e2f8099ff1337e2262fc3c004000400450d078938000a09383c1f2cfef0bc9bf8bfb88891108b8889090889a2f277147729ecc4267bdccd78b5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_416 : wideChunk book at4 at5 0 416 8 0xda78989196bf725e20507c2b6cfc1d37980103def317e503c30ecfc04c009d5f810392f027fe18b00365e0066006261a020663a3c346cbcc1414073f834cd4d4d8f9b1aef53353357e66a7cd37f3def33315e667a6664fbccec6f6c7cd6f9aaf334bee4bcd47a99b0f35fe627c09ef88a8ccd779adf353353359ea6a3e8cd54cf4cc9e781a0a1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_424 : wideChunk book at4 at5 0 424 8 0x1bcf3377e0e9bcc80438c978eef0d3bbf01320757e0e4bcc8f8edf0c3baf0000d000373e06dbc00034004000d37945f133b9f000000d0000100371e697ca27872dbfd1b6f5000287e0ff6be020042041c0417c246d7c04d40084081c978104f0b7b4f1791e6245b3f840a17985a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_432 : wideChunk book at4 at5 0 432 8 0x181a901aaf0291e0e381e02021c004203cbc24703c04c1d5f8392f0201e3e16b7fee9bc14bf79f008f0f0a5bff305759e6e4bc1d5f8eff0bbbef0037be022001a6a7c0040a3f86edf780068080069a8f003169e51bc376f7c00d3f824 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_440 : wideChunk book at4 at5 0 440 8 0x38be04a00420e4bc084784fe2780000680880068000006980680809e885cc00c84e2f831c4f0213b00321303d33e130d323320fe2ce604a40e4bc083783be1f81b7f21002757e0e4bc0a5f869cce178010801081b7f2757e607a66e4bc4c34c8cca578b1e0f8008800680000698008185dccc0c4ce1f9c2f336383e66f7cdb7bc8f74de607a666afc4c34c8cca4f8e9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_448 : wideChunk book at4 at5 0 448 8 0x44ec000034c0040c1ef2be0200000000026006020617b93e00000260006fbc0004000e3fb1aef60038de77a2c53bc60723c034000400034440d6f80814df0e7c1f001100000d30010309ba1a00000200000002000002066b3c04ca6788ee3f80088006800180081851e378000008000000069881859 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_456 : wideChunk book at4 at5 0 456 8 0x1cdf0150725e04044fffc07e7862e67828001928fbf079cbf50021020725e0427c27f2bccc0dc7916df361e633ca7f86880000800698008183dc06a6006ffd49998bffb337330193f6633b5661f3e29e305232783ee4bc047c784fcc008400840084c0f4cf84c34c8cc7bf881 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_464 : wideChunk book at4 at5 0 464 8 0x139fe73bc04008540e9793a6f0e0207e1f31d0f03213b39fe0c727c0c84ed40e8f93a6f303d33e130d3233205e377a1e022000707c004ec000034c0040c3c4204a0a4e9bc38080f848b00108103abf0725e0403c2b73fc0084e07801bbf373e46d3f84e6f81bff37de733ce5f93a6f395ee9bcd978180f2ddfc6c7f84ca7818df2d5e442bca878fff337cef0102505274de1c03fbc2be04723c0c84ecc00840084c0f4cf84c34c8cc7ef8a0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_472 : wideChunk book at4 at5 0 472 8 0x1a40040020820068000016806a394f00d72dee53c034000084034b5c4c5c40000d20100105f10111d3f222202422022d9e4440261d223a7e44404424502bc48090b5f910738103a6f10e000210217e13f080000b008302f80000688800006980081851 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_480 : wideChunk book at4 at5 0 480 8 0x88b80a009080a103c1f11783e001af33afef07c40940040840f4cd4440c3a4404444eb78089017ef110783e001ba275bc00509d678883acf010b50000008000008e9f80202001d5f213a9e005bbc91c4a9f8baeaf8000000000498040af00012a5e1ce2753c0040041004500048b6f89151f0f50034000340801001cb7810680001000696b89896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_488 : wideChunk book at4 at5 0 488 8 0x3b5e200004004040f37c264001000410000402000010a72212212723b3e424e25824474fcda792b97f112e5e248a557c63f67c46057a883ddf07f001010141110174de002824e000286cfc49c00b8f9154f1731010101412e011113ade2763c405f37980f12702fbe4443c5ff63d440c01c979010ff097c11121211113ade24242cc5ffcadc98ebf8eeb309e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_496 : wideChunk book at4 at5 0 496 8 0x40000040003bbe00000020000219a276fc0500040500000044044dbf93caf10513b9e0222282276fc40000048444db793cdf12300101014011014001000143127003230fb0001014010140011001432031120db0c00000240c4488c1fc0040440500ed7880a000a0938000a1b5f127002e7e444bc5ef6bd400800808088f844 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_504 : wideChunk book at4 at5 0 504 8 0x222278bc05044405d3788808800a00880a000a1bcf127032de60bf88b78e789e2f0110127101413c3e202e9bc0050ddf8938195f303fc457c67787c84009d8fbcaf07f010110f07800002089dcf04000400110000410400375e2e0593cabf8de88783c0000044000091c01000eff889def00373e2e058fcab78c9eff800000008000bcaf09913bde202222822206e3c9e57862eef800002000080000849 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_512 : wideChunk book at4 at5 0 512 8 0x797c08dd67901900118f09f074de046f07c80c8008bf8568000002200002e0008006fbc5c400f278b96f1a3e256bc5b793c00000000400340440acf8608022000080200000ee2022082208024000286f7c80f1f8087780078fc000400340440ac7859f1f8011 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_520 : wideChunk book at4 at5 0 520 8 0x2000200000004818891184f8800808009ddf11270101403b5e20280028717c49c00bc7911af1a180000818004200080002201800713c9caf880177f1441672be323001000400104000800042844400404405044edf9089380a00a08880ba6f0014387e24e005dbc8ae78e8e0888a0a10938a088a09dbf2127174de28298e53c98e1793b95f747e28ce5bd8bafb395f62b7e4ce0000008800200008002001c1f171002efe2882c27602200028256002275bc4dff89580183f3cbe02e9bd48cf8bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_528 : wideChunk book at4 at5 0 528 8 0x38fe0007a7c044400cd8265dfc0000400000000340440c2efa7c0000400000003400440c2ec00400013000000d011030a7caf800800000000098000081862f47800020048098002004808001e6f0038de268bd84d058aef8c9f3f80008000880081045f37800000800000188184d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_536 : wideChunk book at4 at5 0 536 8 0x7abc00100010001040010080000436c4444047044504444ef789380889d4f395e2468fc0c77979f74de57bc70e80881818c206a46200a42c0cc75fd89b9807188c5181cb7b13311df17940889e0f90001036c11c004040001172de00800727c5c400f478a20b0a1800000800220000002000800723c5c400f3f8a20a8a5800000220008000200071fc5c400f4f8ee8b091 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_544 : wideChunk book at4 at5 0 544 8 0x39be0040047bbc0f6f93a6f02024de1d7b5e202a004004040497c287bbd4080080080927844f6f8080000129923f089100215002002020243e13210002020241e0c67b3c018844f5f809eaf02114003c3e77fcc8ecff0801d8f3abe72fc8d27f0bcdf07e9e5ebc8917bcdf23fe567d7e0e4bc00840808f784b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_552 : wideChunk book at4 at5 0 552 8 0x7c3c00040010000c00000340440c36c004040500c406c00400050c49c00c8c3ec004440500c40000050c80c44832c30000009031122307f401101410113dfe24e0202827b3c405d37800a1cff127002f9e44afc6fc0040005049c040504ed7880ba6f001439de24e0057fc89578c48008000a1cdf12700014127001413dde202f9bc0bdf9129f181101040104001112c13dbe22733c894787e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_560 : wideChunk book at4 at5 0 560 8 0x1000000d0110306300101101401101410014512700010052510b4011110140113dfe22220800208002222274bc897f8aa808a80100101012ef0894011014110140110140014512700110052511b401110140113dfe2220208002227c7c44e8f912df14b01101500203e3e40404b3c2bc000040400c114c729e0080080022800800743c5c400f878a2330d0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_568 : wideChunk book at4 at5 0 568 8 0xc40fbfb31881a081989b890081986dfbf81aa888829c84fb7b1909d909991b8900819990f0f1f6f135521131fe0e3213ebec6426e642aa6667a666761b7ebe26a447d3c041c67cfd8cccccc88cc1efcfcd54f97828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_576 : wideChunk book at4 at5 0 576 8 0x7f3c0c440eff3ccc440efefccfd7818800838fd7818881dfcf880800825fcf89a880825fc7898881dfc7818088825 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_584 : wideChunk book at4 at5 0 584 8 0x8c8c440b662020206626e240206613bfde02a20209733203fde0ce40686226626e24020661e751101dfdf051110439981fdf363113313712010330c3a8880e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_592 : wideChunk book at4 at5 0 592 8 0x1027881faf10405e7f3d00fa00f113ffee9bcfbf9f6f13ebee240204abcf9f8f680fc154444136462068620206626e240206617a02f05121104d00fa9081a803c54040888f835fff9811f2f051840fe7883330b5b3010333633066 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_600 : wideChunk book at4 at5 0 600 8 0x208f0131004504799898822d8c503fb31989da9899b9008198e3f0f103f89aa9888e2f073027a03f010540de2221231881a204f631034540be226626e24020662260aa2220670808813 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_608 : wideChunk book at4 at5 0 608 8 0x8b9af733e82bf8fb796afe0b1057931190bc5f06b1132112735e4e67cb8904fb169f2e0eb1209f2001212572be24264ae2442441e208f74de81ff88727843c20823c4199859d998cd0804198355332110037998808081989b8900819852 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_616 : wideChunk book at4 at5 0 616 8 0x11214f22795e444444e5fc889e07aa9289213f2725e4442d33425ef2bc88d48dcbf9bc0f233335333b3311d08fbc0f2a52a2aaaaa5aaa805f541c2f0fdccfa10f41de7dfcbeff05f843c58907f903c5f08188a0ef16c1633115314223333419e1d20ef1312541be082fc2255419e82fd4d4d4d4d4d4d4d696a8e8dcbf99b989c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_624 : wideChunk book at4 at5 0 624 8 0x66867de17909911b97f3779e4666a66684666625a22222ef3c449e1f9399f2431e4853cc0796ef2e13d1218f002795e442044ae57c48884950bf89400f322153b2bbcf336787ef2bdccfb212f62ffec85bdb849e685bde17b0018b13395f15779e266e5fcc848c4cf79ef0fdeafb99f423e5fbd0aff06c857d5de78d10d055555402fa212a0e1397f232525272fe4853c8d097929397f5272fe847c94949cbfab97f33e72feae5fdcbf91a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_632 : wideChunk book at4 at5 0 632 8 0x2e6bd0ffb99fe3f3e5cff82a43fe2c462009bccf787ee67d0f7a1bf40fe5c3f83643def0bd90ef91bc5f08fb2bccf3316787ef0bdccfb219f6439ec5bfdb84be6873de17b0098b13395f153133722123107991a1bf36433e4c66f0bc8ccd088cf8cd06789286fde179bbcf25435e0e4bd05f869 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_640 : wideChunk book at4 at5 0 640 8 0x893d9de7993c5f07130785e62083bcf735ee67f8fe7983f447fc18623f6779e64f17c1c4d0af9901c887c005d07a22f76bfc7efcc17f06d887c05cd7b99f441fc7ebcc0ff069883c0089e3782d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_648 : wideChunk book at4 at5 0 648 8 0x308b508f0b3216f6666672becaccc1c7c2f20251378811880268912f9000808008190ab890880069b9af79fe89bf8ff7978fe0a90101131012735e4e67cb8912fb177f2e10309100ef33dcd7b99fe411e893cba7f061 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_656 : wideChunk book at4 at5 0 656 8 0x453e4ca2ef3de1783c8a3c1e17bc2f006913f8311903c5f06be17a8016c22d422c2cc873d99999c899831785e204ae22222424ee5fc4444849c44708904f9397f15627151916de5780e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_664 : wideChunk book at4 at5 0 664 8 0x757ec8bbc4916f97103a6f0af1578b11903a6f06b1778991903c5f06b16f898bc5f50063d5f8891903a6f06b162278de0822cf11757e8afc45107b08921ef431e843d057a29f74deae9bc489d37a28f823e89fc8848abd5945e17830 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_672 : wideChunk book at4 at5 0 672 8 0x467e02e6bd197a2cfe409e5f3f834dcd7b99f455fc80fcafff054839af463ee67d177a02f2f7fc18e31f1312550055cd7a30f733e8b7f900ff0528c3c0d41e0f82d80b9af45fee67f900797afe0b917f891881026 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_680 : wideChunk book at4 at5 0 680 8 0x1123bf200022122572be244264ae5fc4808845c75e28e7df0fbf1f76beed7f8c97f0748e7c5fefbe1f733e8e3dc97991f725e1ee33f000735ee83d1bfbb5fe40dfc1b68cbc4c408c81d3783f8cfc001cd7ba0f46de8d7f902ff06dc0bf465e260208d7c8c81d37861e00008d3c0100000002400540020f7879 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_688 : wideChunk book at4 at5 0 688 8 0x290aba9a3df215751525479e42ae644e9bd54949c50521575321575625477e42ae6caa0aa4a3221a3ef000475e0e83d1ffbb5fe32dfdc1d63ef07a5e08e7c1cd7b99f47bfc657fb84047be2028e3c4418c451cf8890893e1f2733e48f3cb8ca798df2e127123cf005221022572be248e3c884895cbf8c0cf1221531111912be1f5733ebcc64fd51dfaf076 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_696 : wideChunk book at4 at5 0 696 8 0x222290fc84448451d793a0f2489e4ed7cb8de79baf2e15d1487e2224228e7c9cd79399f2485e5c6efcdcf970a289217900010814a911292a38f757e41de224222224e6bc920f9399f2e36be2e3cb84444907c1488495caf89110912b89109107c8b9af733e903f8d97f704d903d88c8c8134504bc089ddf811128891054 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_704 : wideChunk book at4 at5 0 704 8 0x22220242224e6bca0df9248f2e38be2fbcb846444242644042ae6bd5ccfaf31c4f548febc22a9082880110912b97f21220ad11211112735e491bcb8b8e078b9f2e0f31246f000021052512112757e419222779e442ae6bd5ccfaf1bff37dea917d784644917c9495caf89112bbcf2572fe24eafc08848c424a442564044a857c95cbf891011078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_712 : wideChunk book at4 at5 0 712 8 0x40e5bc009488894d4895caf911a910107c927791129a92b92f49be44a4a4bc4cc85bd525792a3bf6672bf8aa927c73404933d448944080045e17a910106caa2aa64a92fd4994dda792a82aa86daa92bd5454894dda79292981aaa86d8924f90891092b95f112132572fe24041fe2491e0420424424244ae2442441a6248fe400044224ae57c4884c95cbf89090111097 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_720 : wideChunk book at4 at5 0 720 8 0x2223215735eae67d528fb1c7f549febc1f6aa51f522552572fea4aa6a4456001c6222226424e6bc9ccf971250f638de5c1f624a1e4004424244264ae2442441a6a9b92f5252652549fea7c4ac0e57d4954424492fc88089495caf90992b97f1220220ff124ff2200212572be244264ae5fc8808841c4ae4bc888940d489484c95cbf891011080 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_728 : wideChunk book at4 at5 0 728 8 0x1552b7aa9aa9aa9bb4f2553354a9e4ef3d55447cabe02eafc92a7900408929f91092b95f11222222572fe2eafc4843440424204264ae5fc4880882cd223232215735ea94bd798e4faa4ef5e0ff211112735e4e67cb88e47aa4cf2e0e364c4000145e57a91b95f5012110d311910ab9af5733ebcc707d525faf072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_736 : wideChunk book at4 at5 0 736 8 0x44aeafc8895caf91125bf54b5ea444bc24e9bc48850c495fc094894895caf9110912b97f1274de24425a24b7e00a44204ae5fc48895cbf91093fff12212d2d79119113abf5507b12babf20222525225222122572fe24e9bc48849c0004a052444a4a44ae57c88884949d5f908892cf91129292babf4b1e491bc949217a92b95fb481e4863d52b792a3cf415e957dd3792aa53f26153553254afeaaa44aa6ed3c95d5f92aa882 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_744 : wideChunk book at4 at5 0 744 8 0x4222983c484449cd7925ff24b3e5c73fc65f970988889088939af2733e495fcb8e778caf2e1091112112735e497bc9ccf925bf39be327cb845c497bc89488889cbf912aa90939392f00107113735e977dccfa5afe399fc1825df013250757ee4bc424444448444449cd7925cf2733e5c72fc63f97090892e79109091110912b891091065 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_752 : wideChunk book at4 at5 0 752 8 0x4404244044a24264ae87c4c808834c53079888ab9af741e9a3ddaff1d2fe0f70129129125ff052212b20520221225e1274de24428222983cc455cd7ba0f4cfe99bf8e8ff07ba44b02fc892ff82910959104aa66f02225e1274de2442be62f0009594cbe00094bc002542402553278048263f21516d28a891089918aba0f54c5ebcc743d530faf08e8930f901129281109590992f099011079 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_760 : wideChunk book at4 at5 0 760 8 0x4444445377888888013c2f0144d3e1ca29bbc445c4009de780a3c0f0bd397f232525224dbe469afc949cbfa9397f4d3e4a4a4a68a6833c67c49b7c89e57911111397f2781eaa048a249b3c105f8a8cd35fbcaf2252372fef03c80d40d14cd35788d9a7de07929150528522d5411f0c90891128938911108928a912a913a6f20fb089112889110b28ab12a91101066 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_768 : wideChunk book at4 at5 0 768 8 0xb888909088b90908a6ef1224e3e428e9c3d50778a22aa6df1811271f112111112511422210224d9e1d22270f00000010000000100000420400410241be277822242422229bbc48485986509937f8b96fc729ecc9afc5c445c45c4444445c001e1780a3caf0df9a6ff785e224a2222a26a628420669abc41dc46c4456c4845c470486c4548854c51155cbf898888888d8890001039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_776 : wideChunk book at4 at5 0 776 8 0xcd3a7bc2f001010010331371211000e9c11111212c743e2222425c2cc85bcb1cafbe7f662cc614e7e3120284024020020f0bc49c4402e4e7e000001200000e5fcc442cc44408004488081af79ef33c5e1f8b99f14dde275bc5397bcafe11f14e5e2424e0224ef3c49c488031c404444405004490af8938890064 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_784 : wideChunk book at4 at5 0 784 8 0x110111101401120121270110200cb10010111112787e49e7c9ccf9271f3b1e757cb84dc49e7c0404080408855c484c0032dc44444849dcbf8888b9093ba9218f2772fe9e3c5508793e6f1514ede38a2f29e3c444484844444848445c8485507f90e92a77f15d3b780004800888a75f02100b342000011795e440f0bc4029e0404066602cf0fde17b99f64dfec9d3d8ebfb709c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_792 : wideChunk book at4 at5 0 792 8 0x449f7c804884895ddf880054bba7cf11111212772fe22a24ee5fc45c892179397f147be883c9d378a8c8ed8a7bf1010140012122100a10000004045cd78bcff14f7e3c2777cb83fc0404404405004404c49c00004c34dc44444849dcbf8888b9093888b91241f272fe2a87fc9c546462c49ebc0404080408855c48440032c4040444449cd7927af2733e5c76bc6a79708c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_800 : wideChunk book at4 at5 0 800 8 0x4040445e67880939af2733e5c4a07cf2f9e4f2e1371281f010102010779e42ae2422001c2e22222424ee5fd4078888b9093b97f114e5e44917c9cbf8aa23f274df2a323d61025210242010785e42ae2422001b6222022202802242424e02044186ee9ffc4446c485c851c446c485c85c45c892279397f147fe88bc85447040011004090114fde0082290fd1f7a21f74ffee9f3df8f179e0fee1af14fde02022022f4bc9cd79399f24fbe5c787ceff970aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_808 : wideChunk book at4 at5 0 808 8 0x55507ea0002a22a6ed3c948d54155cbfaa93a894a0a6420a42ca644aa0bd540994243744a0bc80008495caf8909912b97f12202210f20000013a24000012020009cfc3404924f8b95f45615371111121271141114f7e4484ee22e44923c9cbf8aa26f27151919bc111115127743e22222a24e22384491fc9caf8ab213baac8be80e10090080080910880051a100000888a9080108049 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_816 : wideChunk book at4 at5 0 816 8 0x55509ea224242242a44622aae18ae22222424ee5fc4444849c44708927f93b97f562c951916d08912b92f1122112249fec44bc22c4a4c0444e26223624384ee5fc45c470889c4470892779397f15627951917511129293a9113a1f5549beaed3c948e95cbfea9195a98b2800000004e5fc400000084010012678b80012488c8a5b888889093b97f11112127111c22497e4e5fc5589e54645b4e5fc889495cbfbb4f522252572fe4a46cae5ff54b0cad4d41f8cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_824 : wideChunk book at4 at5 0 824 8 0x444444c849cd79399f2511e4a1fd8f379708889447911111111111298921191386d8888848888488943fb112f0ab13091387d8943f910110909110992b91091069804088894c1485408040c855c4844003d40e5bc00488894d4855c804c9484003aca1bc8894d6495c889496495c9593a7a9250f5509e4ae57d99c96646cc04a17c080080005e17928080064 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_832 : wideChunk book at4 at5 0 832 8 0x1010101311012735e4e67c945f928af63d3e5c2522517e422442222426a2284244e1a6808290083292a8af513b251205222000fd1225f22010010010321571211000db128af20010100103021571211000db2111031131012735e4a27cb89437b1e8f2e11b11121012735e4e67cb8942fa9e7f2e0f344008849e179288900904e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_840 : wideChunk book at4 at5 0 840 8 0x44a3fc0848408849e178939cf51de4a444e22a82990a82910aa9912a8df574de4a33d4244444a37c014884095caf891109112b97f12757e24427a8cf162312078be0e640000027448000245ec40013b78d809253f174de0a89fc5c442020020642ae24220013a000212395f004004004a5e2e00052200a27c85c44526c4448484446c48484d88649545f8cb98e888 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_848 : wideChunk book at4 at5 0 848 8 0x112225111224b7e244a444a444bc24e9bc488b04bc46c485c9dcbfbabf11711525e444ee22e44967c9cbf8aa2cf274de2a323aa22272fea4ae5fdda7abb4f22272feaa963d5da79291a2bf5275232531c5711111212772fe2222e424ee22e4495fc9cbf8aa2af274de2a3234272fe444a4ae5fdda7a911397f52572fee5fd48d14faa8ff252523e656a6a43c7e4548f800888880960088bbcf127012739e06024aaa90f003157510153769e4a6a2ef3d547792ab97f5527517501290811290939255f2551fe2424e8a3c41d378928a6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_856 : wideChunk book at4 at5 0 856 8 0x44444244444a5bd4888848897848848b040c4a5bc884848895c88848848830c0204444a40a42a044020442ae2422001fa0122225252157220122521000c5295f2225259257222524fbeb24ae4a49e7d492e7aa94f25825e8bfd5c966479d5529e24242a242a44a4fc4555c34c45c444849dcbf8888b9125bf2772fe22e424f6a8bbc9f378a8c8d088889407f11171117521274de2224296bc916f8880a5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_864 : wideChunk book at4 at5 0 864 8 0x893d792810a810081008110ab89088007d894e7808081010ab8900810880069a6fc88888445419484404054d78888939af252be4a67cb8f678e0f2e1471111121112735e4a63c94b79399f3d7e37fcb84bc4a63c8888889484908889c979158708045cd78b99f1e13d5e2a5fd7833454bf890093808900909380881006c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_872 : wideChunk book at4 at5 0 872 8 0x2236242e4ee5fc45c6c4894cf8a208b9125ff272fe2a8cbc85144685c444848445c84846c4894f78a3aa31f21451912f010011270101453be02e9bc52ef8938230f002213b101111001112735e4a7bc94e79399f3dde387cb84fc4a7bc448444449445088848ac32c441cd7a9df537ee67f8f6ff060a77c414080841740204020444a73d54df82909110ab89088008c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_880 : wideChunk book at4 at5 0 880 8 0x889caf929397f52472fea48e5fdd9f91397f554cbeaed3c948d1a7a92b97f23253545e45e92252572fe0052444048498fd440920f7880a89780808080084080080080098bc5c000a440150f9397f111171102111111131012741e4a87cb89507b1f0f2e12b12a0f201025021024010321571211000fb71111b1421c21471171142221411c224c3e4e5fc5989e546461c044044c40500404c49c00004c32c0000000d535e0983d19f8b9af153fe2a4bc784f7ff70b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_888 : wideChunk book at4 at5 0 888 8 0x100812810812100080110ab890880072d890b908b88d890b90b88910a22990a28c889a0880a08a9ff014110141014549e02299fc49c11b780110b98818039af741ea93d51ff1f1fe0d140855c094084090951f8008110ab89088008ab00092972fe12016001241201201252e00422225e2e0228224028023822202120024299bc91af88809f812291128938291101048810912909107d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_896 : wideChunk book at4 at5 0 896 3 0x220102210010321571211000b5711121211711b121721711212145321451911b0111011153fe02822028028220229a3c49c11bf80110ae = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 899 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_128) (wideChunkSafe sound5 g4_136)) (appendSafe (wideChunkSafe sound5 g4_144) (wideChunkSafe sound5 g4_152))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_160) (wideChunkSafe sound5 g4_168)) (appendSafe (wideChunkSafe sound5 g4_176) (wideChunkSafe sound5 g4_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_192) (wideChunkSafe sound5 g4_200)) (appendSafe (wideChunkSafe sound5 g4_208) (wideChunkSafe sound5 g4_216))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_224) (wideChunkSafe sound5 g4_232)) (appendSafe (wideChunkSafe sound5 g4_240) (wideChunkSafe sound5 g4_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_256) (wideChunkSafe sound5 g4_264)) (appendSafe (wideChunkSafe sound5 g4_272) (wideChunkSafe sound5 g4_280))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_288) (wideChunkSafe sound5 g4_296)) (appendSafe (wideChunkSafe sound5 g4_304) (wideChunkSafe sound5 g4_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_320) (wideChunkSafe sound5 g4_328)) (appendSafe (wideChunkSafe sound5 g4_336) (wideChunkSafe sound5 g4_344))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_352) (wideChunkSafe sound5 g4_360)) (appendSafe (wideChunkSafe sound5 g4_368) (wideChunkSafe sound5 g4_376))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_384) (wideChunkSafe sound5 g4_392)) (appendSafe (wideChunkSafe sound5 g4_400) (wideChunkSafe sound5 g4_408))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_416) (wideChunkSafe sound5 g4_424)) (appendSafe (wideChunkSafe sound5 g4_432) (wideChunkSafe sound5 g4_440)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_448) (wideChunkSafe sound5 g4_456)) (appendSafe (wideChunkSafe sound5 g4_464) (wideChunkSafe sound5 g4_472))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_480) (wideChunkSafe sound5 g4_488)) (appendSafe (wideChunkSafe sound5 g4_496) (wideChunkSafe sound5 g4_504))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_512) (wideChunkSafe sound5 g4_520)) (appendSafe (wideChunkSafe sound5 g4_528) (wideChunkSafe sound5 g4_536))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_544) (wideChunkSafe sound5 g4_552)) (appendSafe (wideChunkSafe sound5 g4_560) (wideChunkSafe sound5 g4_568)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_576) (wideChunkSafe sound5 g4_584)) (appendSafe (wideChunkSafe sound5 g4_592) (wideChunkSafe sound5 g4_600))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_608) (wideChunkSafe sound5 g4_616)) (appendSafe (wideChunkSafe sound5 g4_624) (wideChunkSafe sound5 g4_632))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_640) (wideChunkSafe sound5 g4_648)) (appendSafe (wideChunkSafe sound5 g4_656) (wideChunkSafe sound5 g4_664))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_672) (wideChunkSafe sound5 g4_680)) (appendSafe (wideChunkSafe sound5 g4_688) (wideChunkSafe sound5 g4_696)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_704) (wideChunkSafe sound5 g4_712)) (appendSafe (wideChunkSafe sound5 g4_720) (wideChunkSafe sound5 g4_728))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_736) (wideChunkSafe sound5 g4_744)) (appendSafe (wideChunkSafe sound5 g4_752) (wideChunkSafe sound5 g4_760)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_768) (wideChunkSafe sound5 g4_776)) (appendSafe (wideChunkSafe sound5 g4_784) (wideChunkSafe sound5 g4_792))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_800) (wideChunkSafe sound5 g4_808)) (appendSafe (wideChunkSafe sound5 g4_816) (wideChunkSafe sound5 g4_824)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_832) (wideChunkSafe sound5 g4_840)) (appendSafe (wideChunkSafe sound5 g4_848) (wideChunkSafe sound5 g4_856))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_864) (wideChunkSafe sound5 g4_872)) (appendSafe (wideChunkSafe sound5 g4_880) (wideChunkSafe sound5 g4_888))))) (wideChunkSafe sound5 g4_896))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 899
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x12f824f126312631287888187288017f0ccb0cc2623f045e600087ccc02219c9f98b3a2f08486727f030811010811002be2207666083c0ff9b21a31b1b1b1b21a31b1b1c24234344433393f727e013d9c9fb3393f727e45b303de077cd8d9c9f9b9bf636363636727e6ee7d8d8e0d9c9f9bb9f8888672dee4fdca7b3393f727e073d9b5c9fb393f6727ece4fcd26606fc0d79b1b393f3d6727e6067d8d8d8d9cb79eb393f3773ec7070e7fe1cffb393f8031f10ce5bdc9fbbef672dece4fdc9f817f6672bee4fce4dbc0af814f027e04bdc9fb9bf727e047dc9f810f727e03fdc9fbb9f727eee7dc9fbb9f01deee7c06f80cf017e02bdc9fbbef009f013dc9fb93f013e023c03fb93f40f9806f00be6ce6ec6c6c6c6ce6ec6c6c70f0ed110d0ce4fdc9f801f66727ee4fc02790ecc01f802f3636363636363636363638888686727ecce4fdc9f801f666727ee4fc007911 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x40000004114000004044729e00220008080020080800e4fc5c4241cff8b8ba2f1620f99838f06fe66ce4fcccc1b7835f364600057e0068066047cc8c65e60d3cd8c19cff81a136199833f065e0c806cc000009bc0d00cc0cf9918e8ccc18f830f336727e62ce8bc0d0d9c9f99982ff05de2c806c0020087c0d00cc087991915ccc018c1900d18d8cd800000d00cc07f99188db7c167802bf630863884880841668801bf0cd0cb028eaf053e60066010ce4fce2120210220067c44093a3c13f980026f33008630672de1084ceb7e021021a02102200c7c140dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x26f88888888c3393f11832208810873ff102273099e12fcd8d8d8d9cbf9bb1b1b1b1b397f37688868672ff0ece4fdc9f801f66727ee4fdd1fb397f6727ee4fc247973dd095e127f5cb7eb96fd727fae5bf5cb7eb96fdcd73ffae5bdcffba2f73fee5bdcb7bbef727e123dcb7e393f001e5bf30000636306403463630003403302de6462278727e6c60c8068c6c666113c00d0cd8d8c1900d18d8c000d00cc0af9918eb8fe11bcd8d90d18d8c22f843f363643406dee53d8c19fb182ff6305be80abd18147825f047ec8083dca7b23301ef037e053d8037b3395f007e71e2f844f087e66000d7d019782ef663085e107c000167a0024f6081e6ee7c19001ffa303ef07be0f3d81df83af073e007fd000ef81af027e017c80179dbcd8c1900d18d8cccc0000000d00cc09799188d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x1dd1fbdbb97f772feee177deddd1fb97f7747ee5fddd1fdbb97f772fee133c037b97fc0b1ee8fc2af9428bb85df17711721721717117177747e224242224e5fc4846c42e79397f20b7e4e5fc51c2d784bf00be4215fdc2a79718d88888d8b909088888d8b90908bd9090b310b9ffb7dbe4e5fd5d6f9397f1970b3e42e272fe4e5fc889555cbf93a911112aab97f275222773eaee5fd49cbfc42b97f2745ea415bdcbf852f572feae5fcb46e858f0affae5bf5cb7bedfd767ee4ff5cb7eb96fd72def9ff5d9fe6b9ff73fee7fdf6fb9ff7a1e15bdcffb93f091ee4fdc9fba3f727e013ce0f67eecfc2af854f767eefbdd9fbd3f767ee53dd9fbe7f767ee8fdd9f853f7a1e14bde87851f009e4eb822222c24e282143c4444708709c531ca78888904df271411c6099e24e2e5bf0257b395f007e4c62143c444440504447040840446c44827f8938084ef1097e202127c80178eb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x1a1a01a000000200e5bc341cb7868ba2f0d0d72de000020000020618fc04c07f8fed0d00d00000030073fe1a1ae5bddf7868396f0d0727e00e5bc000f70000220ddcf809bb9f249e3c03bf8000396f0d00100000072de1a00201b200e7fc41cffc06cf0072de0e5bc5d17839ff1801de513b78075f0d000000100d0d00000010072de1a2e8bc1cff839ff00d91745e1018bc0600c791f8874f10e7e2222241cbcb074444444a0b0744445d17c39ff745f0187e09d178b96f28017e582e5bdd17bbef2b9c7c038786800000086ff0d0d00000018073fee5bddf7868396f073fe0e7fc0021cffba2f80c1e11002bca7e61bbc36f9b393f3737ec6c6d87ac6ce4fcddcfb1b1b61ec06cf3773ed1110e8be1cffb396f727ecce4fdc9f809f6c672dee4fddf79a8d7e1abc34f868f0cfee4fc337b93f0cbee4fc327b93f0c7ee4fddcfb93f773ee4fddcfb93f0c5e187c30785ff0bdee4fdc9f817f011e01fdc9fb93f77de147e027a09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x37400000040000000401cb7868396f0d072de1a381a00002061afc04c0b78efd73feefbc341cb7868396f0d1727e1a1ba0227c0000344341cb7868396f0d072de1a381a00002061abc04c0af9658df119fae5bf5cb7e88bfd115e223f5cb7eb96fd101e1fbf43d7878fd72de1dbc3a7871f0dde1a7dcb7e01bf029e5be2bc44f888f0dd00000ffe201e7c1cb780396f0d10fe21bc00004003bf8000873f0072de0217f5f6f8396f0109e3820fc41786df0d1e0206bc09f9d3d0d072de1a0e5bc345c9f8680686e800008000000080000081867f013025e3cf434040f868396f0d1727e1a01ba203c03ff80396f00d91727e000000020001a020619bc04c0cf937887ef111111727e7b822222246583ae4fddf7888890960b9ff6727ec582e5bc99c9f960b9ff727e1f7ca56868687cf0f7e1a1ae5bddf7868396f0d00dd0f5e01e7c01cb78001ee000000080000072f0dfe6197c04c087960 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x2442e442e42444263c89caf9292b808108872f510131550101000000441104bf820200000095f11125e088e53c101cb782000012380071f17009be08fc97c412fe0080000253c45010111ca7800000080202020204820b8893f0000170000e1e2e0208bc96cb780200001000095f00129e0000200008001a002022aa2224fc01045004102004449788a0088800820000886ff2043e32796f00404072de1a00200247c010101cb78680396f1072de08080e5bc340041847f8206b96f1c072de2c07bcae48f800000000000396f0000004000100400d0072de01a002243c4778000801df1ff988ff11de6ce4fcdcdfb1b1b39a31b393f3773ec6c6ce68ce4fcddcfb44443c23393f6727ece4fd9cb7b93f67727ee8fd9cb7b93f77decce4fdc9f81cf6c672dee4fdca7a22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x80808000002008828bc1010000005078809ef04041139e08000923077c0003b78b80828f24110517802000020809df04044729e00000020080808088ecfc24050f8b8200000b800075f170104fe50287c01001000040005078020000080000800080826f1553fe00800800080000027bc004ef8000800010001008aa889cf1111112227141111112227141111224271411745eaee7c89c5099d6f960b96f221711111222714177137e2222226bc884c7938a3b94f111183be48e221d3c9cbf9138a1025f27172de5022ee26fc44444cf91395f2147117111122271117117fde456e428ee53c4439f9397f2212049e424d6222e2224424e0282226bc444cf8890938080808908080e8bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x111ca7b94f14be888928e8888928e88922a3dc53fcb96f0f7eee8fd301878ee8e53d11ca7a22396f472bee53d11ca78a6f14be88e53d1cb7a394f4472de27bc4c7892f972de1ebddd1fb96fc05fe5ce02020200020200022394f0000100000272be2008004e2001e7c5c041778eb8080800080020088e53c1010001001041024105c1011000400345c04c7145c4445c44889c504445c44889c505c4448909c5045c9f9397f242772fee8fc51989c5cff924900000090410090000072de12092e53c41cb7800248800396f09049149e3602c2e428fc8d44149e888928e8888928e8892e7fdd25cb7bbef77bfe98e4fc62c451f88888a0a1190d88888a0a1190b9ff1114142827114745ee53c5099c9f93adf1672dece4fd9cafb14c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x1200000201200009220e5bc000024104001cb784824b94f1b016172157e3a222afc444450508c9c4444450508c844450508485051d17b94f1426727e4eb7c59cb7b393f672bec4f620aaf00404040000100400404000010040004170040447a1e120287c5c100040f8b80834f24d1ca7a2394f44472dee53d1cafa20aaf44472be8e53d11cb78a0f135e257e5cb7880f7747ee5bf019f9468008002080800088e53c000040000044cf80020480b88007ff1701065e39ee22222442e22222e57c91c4444849c50443f79397f2271426271153e386a7c000010102404c00001010004c00101001040101001cffb9ff0fbe2e8bd85cafb393f1727ec4d620a6f040404040000100404040400001004040904171404040904171127e001f3c5c0418f927 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x20bef444947444947137e8882f3e45df8b6f7169e2bbe448f888f70bbe8143c21f907882f7c1100001041010000004000005c010111d9f8480baf171167e0021fc5c0421791188e53d111251ca7ba394f4729e88928e88928e92e5bc437bba3f4c083e39e20bcf000440041040004004044767e00200000217c5c0005c02405cf8b88b2f1081e446efc0010000000000005d780000085f1001000173e01a22c7c041f78dbb8f16fe2dbc101000001cb780802020000000802020200b5fd7dbe3808001a02ffbc000427885cf0107be0f3cb1445a7800a088888008888b3f104010400012b111165e42c7c4ac41f903bf1df1161e2bfc5778a0a0888909608a0a0888909088a7f4729e2822b7d1ca78a0acf72de28224256e24243c417905bf109fe0ebc1cf99e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x6cf8d8f1afe35bc6afb93f737e353dcdfb93f1a7ee4fc697b93f773ee4fddcfb93f773e347ddcf8d0f19fe33bc66fb93f199ee4fc647b93f789e32fe027b93f727ef13de27a28cc6578c9f36363636363636363636383888866727ee4fc647b3393f6727ecce4fdc9fb94f6cc26110000104101105f7820220bdf04000041040404090417040404418fe12031bc5c462f8008df170108fe53224a394f74729e82fbd11251ca7ba394f44189f230fdc617cb96f119eee8fd3023790b90000472de2012000008e5bdca784824b94f1072de000012082000e5bc2412460f8d80b0b90c0f27171111172be48e57c5c44445caf912395f729e4e28ee53c4444849c504445f9397f227146627117fe5020000008022020204820b8200000b8020223b3f090171e2e22c3c004578b80845f20d01000010410111d2f8202202020204820b8200000b8002000b7f1115fe00227c5c0422791e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0xecf367c1e63afe800e1c9f9c0031c43adf638800848808908819ff111039fabc74f83c8f63086388898808d0668819deaad0b0cc2b7a3c73f980198043393f388745f11130112110337e22205a7378e5f3001c9e66010c630e8bcc99caf842414484340448440daf22281cf98e3f1c5e6c6c6ce4fcf58d8d8d8da4f58e0e221cffc2343393f727ef4fd99c9fb93f191ece57dcafb395f6727e5b331c3e383cd8db4e58d8d8d8db4e58d8e223625a1a19c9fb93f66727ece4fd9c9fb3393f727e32fc9e6637fc6f79b1b393f3737ec6c6c6c6ce4fcddcfb1b1c1b393f3773f1110ce4fd9c9fb6393f729ecce4fd9c9fb5b93f6727ed9865b31bbe373cd8d8d9c9f9db393f31b7ec6c6c6ce57ced9c9f9bb9f8388875bf0e8bd9c9fc0daf6727ece4fd9cafb93f7a7ed8ce57dcafb393f72bef13d9c9f9f3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x423c83f9b1b1b49a31906f209e6c6c3efcda4d07afb94f631e3ec63bfc7678eaf91d1e8c39bd9871fb48e1f7cfec8cc37fc6ef8d7f672bee57d9cafb0caf3df06f20be413ccc7d7800f4f41e1ecc640fc817800ebf01d3f20c407cddcf8eef201e6ee7c1a407ffa30fef1fbe3f3c71780e0f901bde373c6b79110c9f3cb9b1b183481a31999800000181c8198d5f222312b987df8faf3205d06361f3e003bbe0019999c9f8368330d4f52261670346661f1e413331efe3dbccd9c9f99b0f2f331ebe3d3ccda401e478181c8198d3f22231d598f3f363161e5e64ceb7c0d0cc78f8f0f326903600201c9e607206636fc888c7de6600c6c60d2068c66c0000607206634bc888c4af7f8eef30063008808d08668727e11a110343d48a059c211a2076f8d8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x11df239e7400670010ce4fce2019cff84243393f88808908089088225f11103d33237e46bcd8d9c9f9eb1b1b1b1b21eb1b1c1c3a2f8468886727ee4fddf7b3393f727e433d9c9fb93f672bee4fcb466467c8c79b1b117f3737ec6ce4fcc8b7b1b1b393f3773ec6ce4fcddcfc1c115f8229f11044fe0897b393f6727ee4fc867b393f727ef13d99c9fb93f223ece4fd9c9fb93f77de8cb3221e43fcd8dacdd8d8d8d8dacdd8d8e222e1da1a19c9fb93f6727ece4fd9c9fb93f66727ee4fc65f947cc87790df36363636363636363636383888866727ee4fc867b393f66727ecce4fdc9fb94f6727ee4fca36642fc8579b1b1b1b1b1b1b1b1b1b1c444343393f6727ece4fd999c9fb93f213ece57dcafb393f727e51b30000636363069034630030390331b3e44462478727e6c6c60d2068c666417d800d0d8d8d8c1a40d18c00c0e40cc6c791118f3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x664cbc98f9b1b21a31b1b1b1b21a31b1b1c21a3444323396f727eefbd99c9fb393f6672bf8ce57d9c9f94ccc622c64c3da896f988b6331b127f24be48bc448ff91df666237e2d82cc467d98887b33396f66621decc42fcaf4c3c9678926f6243e247bcc92798892ff625de46bc48c790ff021be42bc74e625be4b3c0d04cd8d895f80924f800666727e0c82cc45fd81a44d19989579993104ccc94f928f336727e66c0ce7fc0d0d9c9f999927f24de660d2000483c00c0e40cc8b7911192592f924f3016301084188668727e108310457e01a4611a2091fc4140d99179b3e0f3243e00483ce1c9f980431c439ff63881084888084088229f1103ce3fe47bc458c458e20461e2062c62089fb32aac44330ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x1ba50fca17eb96f793fae5bf5c9feb96fd72df0a3f5cb7ee6b9ff7dbfae5bdcff941f73fee4fddf7848fc727e433cb7e6503c9ff9b1b13ef3d63636363672de7ac6c7070e7fcf5a2219cb7b396f727eefbd9c9fb93f7d7ecce57f19cafb393f2ff993df279e6ce6ec6c6c6c6ce6ec6c6c70e6ed110d0ce4fdc9fb397f6727ee4fddf7b393f6727ecce4fdc9fbc4f2d398588849df8d139f1652672be42d824dfd5ef790b0b633371133135f61c666265ecc42fc8fcefc48589b7a989ababf2275e2e4bc9a78931f215e29a24e7c48840447040444044705840499f889080938f2616537f16c126de22318222c30386c444e0690d0410910210e7fe2065e64d7c9a79b1b133f3d636727e76c6c6ce5bcf58d9caf9dc1c39ff873fed10eb7e1d17b393f672dee4fddf7b3393f6727ee4fdc97b63393f72deefbd9c9fb395f6727ee4fc84fa34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x6655bcd8c18aaf81a13393f3332a9e54fc1b00d980000c00f4cc848c6ee6654bca8f99b393f336271ec666543ca7f881b00083abf003d3321231c799803183201a31b19b0000001e999091882a778094df301632824880887f1ecd0e4fe2145a1a16057533ca5f9801980318439ff0342675bf010810d0010e7fe2084a066d2bca4f893189318c394440c4141f88665262732458668727e31a91e51fcc01d5f9980443393f38873fed02110010e7fe222220646651bca2f9b39bf36289e7ac6c6c6cfdfcd9cb79eb1b1c3b9f387f1e7ad110ce4fdc9fbebf672bf8ce57d9c9f964 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x6659bcb2f9b1b61a31b1b1b1b21a31b1c1c3a2f3468886c672dee4fddf7b393f6727ece4fdc9fb395fc672bece4fcb8e60000c6c60c8068c6c600007a6642461fb8727e6c60c8068c6c666587c1900cd8d8c1900d18d8c0000f4cc848c70593cb1f9b1b21a31b1962f2c1e6c6c856bcabf9a31954f632a1ec653bd0d18a6794af291ec8ce5bca37943f66281ec4f7d99cafe3395f621de71ac5e587cb07998159f402a7e53fd98caff95ef0000293ec577cddcf814df403d62b9eceafcadfbabf0028be50bc9ff93cf21221be6873630640346363333000000003d33212310598ad7959f232465016362b1e00537cc198a27b33393f66516663561b310abf8200200060b8800002022394f0011000404001004044729e004fbc5c4240aaf8b8a0b12a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x19978f2efe6c6d66ee4fdd1fb1b1b1b1b59bb93f747ec6c6d0d70ee4fdeffc4343393f6727ecce4fdc9f976f6727ee4fd9c9fb93f77de6c332ebe5d3cd8d90d18d8d8d8d90d18d8d8e1211a22191c9fb94f6466727ee4fcb9fb393f6672bee4fca261163632e5e34e73c5a8b8f9b31b3a6f112dde5b3f9ef78b316af6662cdeccdcccce57d99cb7b330caf29772f12e1ef23d8b5fb92f3132dbe6ceafcb4f965f725e40327c63e62e3e5c3c054c058d8b7f8016df80662d1eccce4fd994598cd5868dbbc04b6f980b180c4044167f668727f10a2d110b029ad9e6cf83ccb5f803c8f38727e6010c62ce8bc0d219c9f9c40c2044400439ff888888225996af2d3e6ce6fcd8b479eb1b393f3b6367efe6ce5bcf58d9caf9dc3b9f382cff0e7fda21c97c3a2f6727ee4fdc97b393f72deefbd9c9fb395f6727ee4fc6479fe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x18af000041200072de0008000008000e5bc00c2f80023000396f00900c2012261fb89f0672de0623c061d1784396f0018745ec006c304108d110613c0212222207be661fcc379b1b185f3d63727ece4fced8d8d9cb79eb1b93f672be77070e7fe0c27b4393f875bf1033d9c9fb396f727eefbd9c9fb93f725ed8ce4fdc9f981f3e79983f305e6c6c6d268c6c6c6c6d268c6c7111308d0cce4fda5c9fbe7f6466727ee4fcc0fb395f72bece57d9c9f96ae5bc000002411cb7b94f600301e00000e5bc2411cb7b94f1072de00001208e5bdca7897df0072dee5bcbe78482396f729ec5e3c0719cafb395f2ebe76f01e000000800000e5bc0010001040034000bff804802097ef002f7e00085dfc488ba7917bef8000c3a2f00018745f0ce4fc201cb7c104842104218c417af0084888881e9ba5f3cbdfeb96fd72dfaefbdc9feb96fd72dfae5bf5df7e6b9ffd72dee7fddf7ba2f2f5ee4fcbcfb96f727ef13cb9f97a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 8 0x9caf91393a92b97f27522339e44ee87ccc793a9395f572fe4ee57dd1fa9395f272752572fe4ea4c5e3d89ef96395f729edcc443d58cb7b95f325e74e2339e4424e24424e44444e57c4484449c95cbf889391397f5337e4ae5fc48cd7a89199f2efe4f3c491c9790ff32be4647cc445dccc78b8889397f27211117177747e2244422e2e22424236265fc9dc51dca7b310994f7321e4ca2e222e2e224442222e2e224442224e5fc9c846c5d1793b8a3bd0f8821327ee63fc846665bccaf9b194f3d63675be76ce4fcdcbfb1b396f3d63672be76ced3cdcbfc193f873ff10ceb7e1d17c392f875bece4fd9c9fb93f77dece4fdc9f976f6c727ef13d9c9fb93f725ece4fd9c9fb95f747ece4fdc9f8cbf5677664bcc8fde190fb767ee4fedcafbc4fb767f978e53edd9fb95fb72bee8fedd9fba2f31fee8bde8798ef745eeb7dc97ba2f7a1ee4fcbb7b93f31bee4fdc97b93f197e8533010b63118cf0a315e0c42d8a4ce57c0c4f90b62bdef60672decc61fc85b19b8999cb7ab395f666307e53719e024c2623c54c0cc5f90ababf030de2e4bc08c178ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_176 : wideChunk book at3 at4 0 176 8 0xd97800001b1f0d001361e00000e5bc3400601cff8000ba2f8745e0e5bc1cb7b9ff77df067be01cb7839ff8745ee7fc608af98dd7f9b3e0f335de144f23ce1c9f9841441c3393f38875bf10e7fe2061d17c0439ff88725e310613e222067f959d6f86b96f81de1a06b3c000004d5f86b9ff77de1a000000300e7fc341cffb96f77de1b0e7fdd17800039ff873fe0e7fe0cef844114f359aaf353e60042660042c610e7fc0f499d6f8c3a2f800873fe6450eb7c6021cffc4392f18073ff051036bca7ea3cd3f8d2bc8f6318586318745f1110eb7e220a0fc4392f88681745f110e7fd62089fb34393f267a6f34be6144eafccc20a219c9f9c439ff68880873ff10eb7e021cffc4402f1882f5f111044bc97e6693cd1f9b1b396f3d63636363672de7ac6c706ce5be1cffb4443393f6c6727ee5bddf7b396f6c72decce4fdc9f8ccf2ff99a2f343e6c683cdcdfb1b393f333fec6c6ce4fcddcfb1b393f3773ec7067be0cefb44392f8805f10ce4fdc9f979f6727ece4fdc9fbbef6727ece4fdc9f911f66727ee4fde27a32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_184 : wideChunk book at3 at4 0 184 8 0xe3f9c6f38be0713c01d0f8000b9bf3b0000072de1a70fce1780098001b1f073fe00200e5bc1cb79c1f77dec683d81cb781c0f3bd1622fe6df4341cff868396f0d0d72deefbc34f5c9f80680000069e86800000080000551b9bf013737e497337fe6c60c6fbc0f499c9f89d999bdf379ec007a644ce4fc4008400c84c0f4cdc97898699198dbf27d999bbf375e66ce4fccd8dcfb1999b8f36fec607a6ce57c0084d879abf791eeafcc0f4cccff89869919916f2b3998010b18339ff03d632675be2766c00420042607a66e4bc4c34c8cc6978eed0d00d00000030073fe1a0e5bc3435cb7bbef0d3dc000000d3d0d0000883773e026ee7c8d6dbcdafb18010b180109a8439ff08218745f010e7fe21c97883396f0873fecc50eb7c59d17c039ff82881a3e57b69e146cfcd5e478431ac44439ff58773f111059fd9a1c9fc4392f88073ff0d110e8bd62068792f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_192 : wideChunk book at3 at4 0 192 8 0x1daf0161021363032757e20e4bc0008406f788eecf8002000088000000396f0000000040072dec200e5bc01cb7800b000830f1cc008400858d8c19cb781eb193395f13b0021303d33725e261a6466367c7570e4fcd8c18ec781eb193393f13b333a7e0c71bc0c84ed8d8c19cb781eb193395f13b0021303d33725e261a6466363cbcf5fceb79b1b1d5f3d636e3b3a9e74bcd8d8e3f9caf38be7ac66f7db8ecdc7ba6f36de66d3cd979aff35bec6abcd47f1a6f7bdec693d9cb796af287edc68bf9b18c3fb96f2f9ec503d9cafb0ddf233e35fd42f53ce9f9d2f330393e713c0de7909b7f791ecc6747ce8780109b5f0035de6b3c8d3fb92f1639fe6ee7c0d9f9b1f39de6ee7d8e6f93395f757e733dd5f9a3f02d3e50bdc979a1f725e261bc0bdf93ff21b9e463c6b7aa8cd8c18e5f81eb193393f13b333002100210021303d33725e261a6466357c7766395e727c8c9cb7aaba1f303636391ea6006cfe149998b47b33393f66725ecc0617d998ced5986a7944 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_200 : wideChunk book at3 at4 0 200 8 0x11cc3d1e279fc444849cbf8e88888a0a6394f21211113c9e284242cc5a3cadc9cb7b1e6f1dd6626313cbe22222793c50848444445050848444849d6f8a44167f2b7272df0fe3c5122083c729e888e5bf5cafea1e3f4474be8e5bf4f07b95fd3bde88e5bd0ee7a396f72de50fdcafb94f747f846fca8c43c7e0880800077fc80eef82002022394f000010000023b7e008088ecfc1cb781e2f272be2787c00a17923891af2df03410101cb7821395f0d00dd3c1e077fc0003649caf80000000800001000696b8990a81a1a8e53c1035cb7b94f072de1a01ba77bc0eef8000016b8000000800001080696b8991988ee791dbf2225252572be484444a4a4ae484eb7c949d6f923adf88283eae5fdcbfab95f2488578727e52f08b180109daf11630a3b3e0c42d822c60042c380ce5bd9b845019cb783396f362672be2d8c0e5bd89986ff95b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_208 : wideChunk book at3 at4 0 208 8 0x1f0f1100203dfe204004004040393c39fbbc000010100044000010100044001011cffb94f001745e280808e7fdca78039ff275be20e5bc1cff8a20c3a2f2d7091090911edf12722212791e425824e4424e244773cd4792b97f1211295e248a47fc988bc47b7c49c8884b048848848849c8f6790938960911dbf34fe4ae5fc44a4f892291ef21f110110113d7e2202822202e9bc470445184405049c0050d37893817df291ef7bc8ef91289ebf1014111014111c001011110141142112701757e002824e00028697c49c00a3f911cf249c1111c1d212c1d13d5e22e73c471ce79e8f1d21c2c1dc7cde222797c5084b85198b5796395f747ece5bd8b37b395f61c7e62227abc44444f3f80880c1ff1111c0010101412725e0223622793c46c8f4f89600c00f2d3e24e0597c8717953 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_216 : wideChunk book at3 at4 0 216 8 0x1114113ede0208100227d7c46c0450440500000048444d5f9120f1a30010909014831096109395f00122100272dec4247d3c95cbf883104891f3f56227113e5e48227d3c44445050849c5044445050849c50445050a09c505051d17bd0f26727e4eeb7deff8a3396f6727ece57d9c9f97389f3f1111141421214111114142121411141428727e4e22828e8bde8793393f275be2ce5bd9c9f93bb395f62b9f2f000000b09041300000073fe1208260008012083000e7fc25cffbe7f0416727e2eece57d99cafb393f2a3110010113e3e2202807bfc405d3788809eef01412e01400141212e00014355e24e00533c873793289f1f101401101791e2238002022223602803a47c3c49c050005049c00050d4f8938014bf21cbe4de0020000000080000000001000100873 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_224 : wideChunk book at3 at4 0 224 8 0x8008220080fc00010004004000100400004344104410441005004450178880a090010000a1b0f20401e0230a01f00000404001401e0000080800300008081202e8be0101cb7b9ff77de00e7fc5d17c0e420c123f28513ffe2202202382227fbc05044405d3788b089388a0880a000a1aff1270313e5b3f876791e89fef1101411101411c10110127101413fbe202eafc0050d778938188f2d7ee4bc75f915887f3c10100000044111ca7820221fbf000003efe227d7c10101cb782123800021202001adf17026fe48bcab443f7e08080001a228088e53c0010000044000091c01000fd7889f9f00359e2e04dbc90f9208008007e3c0008000fbf80200068008020000000800008b5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_232 : wideChunk book at3 at4 0 232 8 0x70470444705084b0507105fa0af11c11c739e827d87044501789f5f212791e2e9bc505cb7e1def26371e4ee57dd1f8b96f672dec543d9cafb127f3a71111141111c0010111412c01111b12700013bbe6dfc49c00a7f9126f1c3111001011c1110140110140140142112701411001000143127003231bb0111101014111411e22202e9bc4504ac0044f2f888e1b4f12b002dde481bc051477f9128a08f011001111c10001412b00113c9e22386cfc4ac00b6f9207f01757ea3bbc7f40de22144f23c4420a044221cffa943adf8168727e110fe3e0a1d6fc00b9ff86727e4ce57e05201cffc1440edf2cf0000101000441000011102f8200203f11405e00002e2808088e53c00d978b8848201f144124be4d22205f00000011000004044729e002200002e008088e53c00d8f8b8848204f172de24fc492792b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_240 : wideChunk book at3 at4 0 240 8 0x41fe00000801208260000001208260000812082000e7fc25cffbe7f0416727e2eece57d99cafb393f287141de2220020222002020027e3c449c0445d1780a00a11f0f127014001437fe24e0055bc879f932cc41be0833c00010131ca7800ba1f1400000404c729e0042000808002208098e53c00df79395f1072de0557c51058797981e08e0888e0a360960a0a0ef1111c739e837c50b0531ca7888a03f13efec7bfcb85ef78a0b96fc3c1e4c6f7c9dcafba3f172dece5bd8aa7b395f61e3e77e202833c0405044700040007449c9780808d909380009dff379e24e0054fc87879038a0bf111100101111001011014113ede4224e028220282284224e02eafc0050ddf89380152f2253e4fe39882bc44445050849c5044445050849c5044504fb790938babf1414c729e4c6ebc9dcafba3f14672dec547d9cafb128f30d1104f82000000b8a000002022394f0011000404001004044729e006e7c5c4240aaf8a20b122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_248 : wideChunk book at3 at4 0 248 8 0x4435e88938f8888817d251d1110c7c9d9f38bee663dce7ca17f425f8e53dca7939f25be46a00022219f000044729e0022000088002e00080088e53c005c5001000e278b880211f1441259e4c62209f0400000171400000011000404001004044729e0070fc5c42410b78a20b0ff88e53d1ca7a224a3a22224a3a224a3a4b96f385eee8fd3095f8c988863c10000005c74000010111ca780088002020008001c1f17109042be3ba2c3fe17f0000130000042de00000000707c0010af808880499b0bb853d09fa12f0423e00008081202e6fcc00001010004c00101024040101cb7a10f77de00703c4cbfb0e1a0b12af2d100109014809109395f00212100272dec42584ae5fc4188244b15889c4507f8f6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_256 : wideChunk book at3 at4 0 256 8 0x1143de22222022222023822382228c22227e7c49c0444f0f9ccf12335e05fbcadfbabf25de4920200002020008a0000020200088002020008a02022394f00397e2e2120877c51058865ce78888a0e10958b96f1114141411e2425632282e73dce79e8f11739e5472bcadd0ff0bb2fa315f45c7ca90e78b96fc729f5d43efcd4c45c04470400050444ac04045c47049c0044f3f89c9f12b002e1e86fc05147d79008e0e0888a0a10938a08888a0a10938a088a0a10938a0a0a6394f26391e4ee57dd1f8a3396f62dfece57d87cf961cc873d0df8881ab96f523737e62206462200a422cce4fc198f37b13392f601c66727e4ce57cc5181cb7b1330f8f2d9000000441010101024305c531ca7800202000802022394f0038fe2e2120853c5105887c473de000002e2080808080880812182e380008000200080071bc5c40109f8a20b108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_264 : wideChunk book at3 at4 0 264 8 0x2202802202822e73c4444440500508449c050005049c040505117880babf00143a7e24e00587c882f943a2bf11114142127141114143fde7efc849cf6ff0a08a29f14411e817c51479227f443e4e2e9bd0f7ba6f14143d5e78fc8ed79d2f27339fc28633cc07972f2c1e4eff8987904f4611455e2202802202820020002824e02236028236489bc49c05d37800a1d1f127002bfe440fc93c70444451d0cf8a10e138a6394f1c11114142127141114142127141414c729e4c743c9dcafba3f14672dec57bd9cafb102f3171453e22028022028222360020002873fc49c0005049c005045c912f89380bfff02bbe4407c93c514780a008888800888d808200820008896088b9224f12b139de4403c72c4fe20289bce7f801001225f0449e64eafc0807f78a488fd117a21f1100621110021111441e6ee7c050ff81e93395f114003fbe7ebcc8f67b92f1003d3e78bce6f919bf725e262fc0bff95cf21fbe4bfc7e79e1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_272 : wideChunk book at3 at4 0 272 8 0x668efd1d79b1b1b397f3763636363672fe6ec710d0ce5fe1da19da7bb4f66727ee4fd9c9fb93f77dece4fdc9fb393f727ef13ccae68e7d1c79b1b1b1b1b1b1b1b1b1b1c4443433393f6727ecce4fd9c9fb395f72bece4fdc9f9288080000808002280800008088e53c005c50001010004010111ca7801d8f17109046fe288cc49e2028022028228afc445157880a00880a0880a00a1089380a088a36f0141146be48d3c49c05d37800a1d7f127002c9e4423cc64451ce7a30f1421c2714c729e28afc44451ce7a1af1421c2714c729e228cfc5051979231f27174de28298e53c98eb793b95f747e28ce5bd8b1fb395f620fe7ca2230f00000171404000044413e080182298e53c001010004010111ca7801d5f17109045fe288cc4e60016212029016c212c21272be004242004e5bd884917792b97f1062091245beac44e228b3c944004044440500508449c050005049c0446c05046c911f89380ba6f00143a9e24e0058bc883792c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_280 : wideChunk book at3 at4 0 280 8 0x19a4af336727e6c6c666927d247b199b388089989b89008198c2ccc418d8d8c59c0d0d84040cc4dc48040cc4548fe91bcc418c42204219a1c9fc0c5c401034443a2f8816722f9b3e0f3489f42070e4fce0418e19c9f98b381a4440842440c38c444440f290fd2179889988b18439ff3267084886208488187180108818120fa40f311331186727e706d0d110cf1030e24511102b3347fe8fbcd8d8d8db0d18d8d8d8d9cd20e21a1b2119c9fb393f6c727ee8fdb19cafb96f66c72dece4fdc9f95bcd1efa3cf3636363675be76c6c6c6c6ce57cee0e21a19cafc3a2f6727ece4fd9cafb93f747ed8ce57dcb7b36396f6727ee4fcc0f9a1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_288 : wideChunk book at3 at4 0 288 8 0xcd2efa5cf36737e6c6c6ce4fced8d9fbf9b1b1b395f3b8773e710d0ce4fe1d17b393f727ee8fd9cafb96f66c72dece4fdc9f8c8f3419880831b1b1b18b381a081989b8900819886e1c9f9b1b1b18b381a19a58f63103463636363167034103313712010331d12dfa5af363636367344b3e95fcd8d92879b1a4cf6734493ee53d8d23fa45f6487ece907d1991ffb323df67477ee8fdb19cafb96f66c72dec60fd1cf9de967d2c7a57f3349fe92fc41247a331a56f4abe20913c4192a79bb9f48de94fcddcfb252f16714a3eeafd1f7a3cf1475ee2402060bd1c79b5cd8d8d8c59c0d0ccc404040cc4dc48040cc45664a1e93fcc8418d927788246f8106666727ec2d6cc040cccd8cc34b349be6c60d864ce06866933d25f99b101a081889989b89008198cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_296 : wideChunk book at3 at4 0 296 8 0x334d5e9a7cdb0dd8d8d8d8d9cdd8d8d8e1d179bc4343433b4f6727f8e53d9cafb95f6727ee4fd99c9fb93f4d1e597114cfe2c997c58c4444eccc459cd7b3a0f76bee67db991efb140f6e1bd33f89a88a8ba9f735ee67d337b92f479e4ffdc978a28a65f1110111b11111b3232112831e4e6bc9ccf9392f24c9ec4fbc9c978e9cc6c698fda93179d331b3a6f4bfe6cf7bd9992efb333731133395f66195e3be63f4c3ef23d8d2f799b3abf4b9ee4bc864f88fcc98bd30faab09b9b1b260f104bde620ccce4fd9859d99998cd0804198734bfe97bcc418c416204de19a1c9fc40c3c43344421008440bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_304 : wideChunk book at3 at4 0 304 8 0x334f3e9e3cd93bf9b97f636363727ec6ce57cdcbfb1b1b1b93f87f5e6e5fe21a1a1c9fb393f727ee53d9cafb95f6727ee4fdc97b393f727e9a3ce66c4704c48453b788e09a74f121b1714e5e242566e57de1fb95f7abeed7dccfb95f4e1e5abca1fb95fe28f14ede222f0bc44446c444445dde7a90893daf2787e4e67c93af926ff2d3e50bc9c97912cd3a7bc2f6116213b5779e2646ceffd9e1fbcaf733ec9bbd8b47b273f6725e3de72f5779e3443435454f57ded7c3c3f8733f09b7e0b3fc271f8725e36797f72fe9c3d37fb97f4ddee5fdda7b97f769ee5fde9fb95f72feed3dcbfbb4f72feed3dcbfbd3f4dbeeb7dda7badf769eeb7de9fbb4f7a7ee4fdc9fb92f7a7eed3de9fbd3f4558026cf60672de0c60002766622cf0fd9eafbb5f733ec9abd91ffb166f6e1db36781a80a8bdaf787ee67d35fa69f47de597dc978a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_312 : wideChunk book at3 at4 0 312 8 0xa0fc4600f988b188c4440c4271f8868727ed10eb7e1621a05f505e6a07c000c05cd7ba0f76beed7f922f96cfe13740f8180ba9f735ee67d407b92f489e5afdc978969ffc040005cd7ba0f76bee67f921f94cfe1113ff81a808ba9f735e9fbdccfb92f485e52fdc9789ed8c53efb1b27bf163578be222cf0fd9eafbb5f733ec9e7d92efb146f6e1d13efbc5f35799e2af6bde1fb99f4f9e9e3d2e7945f725e2d334f7ef17d841844ed5e67899918b418f6787ef0bdccfb277f64f5ec513d9c978ff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_320 : wideChunk book at3 at4 0 320 8 0x8a8af1001100001011b31031277fe4e6bc9ccf9392f2519ec557c9c978e5cc40d45f8b28af0264013013b33116735ece83ddafb99f6e6499ec553db87740c145d4fb9af733ea27dc97a4bf2a7ee4bc46d11e0f17cdcd7ba0f79ffc97fd43794efe10f4479bccf33753ee6bdccfb92f4bdea1fca6fb92f14343788c188b180c0244308c43faf8868727ed10e450cd02d285f4e5e6e6bdd07b99fe48fe5bbd41ff083a17cdde79ba9f735ee67dc97a46f2dbea13dc9789d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_328 : wideChunk book at3 at4 0 328 8 0x33293f525e026080cc222d4e4bcc45a05993d7b333393f66672266661bd0000004000100004001001cb788a65f09011515e4cee6bddccfbf3a91f739e55ffb887c5dd48f8b88a088a11613b8888889093b97f73de282222424e2823844993c9dcbfba3f14562714571928f8000142f833274f666656a735eed7dccfd75250fa2e3f4a3feb867cc4de17b9af733ea43dc97a4ff2e1ea3bdc97894cc00000004eccc459dffb39af8733edcc93bd8b7fb70adcca3fd47788983088b5392f311725f02cc9cfd9999c9fb33395f6566661d145f802808ba9f735ef3fd46fb92f49be55bdc9789e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_336 : wideChunk book at3 at4 0 336 8 0x152f8288093a9f735ea93dccfa9df4a9e577dc9789ea8fc14081d4fb9af545ee67d4e7b92f4a7ee4bc4d543e0a2202ea7dcd7aa0f733ee4bd29795cf725e27a9ff1653dee4bd94ef8929cf2725e40eafc44537ea6bd4cf800a94f71521ea27e0404594c7b92f311501ec2249f3d3afa6bf4cdeca5fdc9fb3abf5757ec2844eafd4b7babf6652be6ab0000288f0664f7eccccc234e6bddafb99faea4c5f4a4fe8ad7d70d38c0c5e2fb9af733ea53dc97a61f525e567dc97899cc00c000004eccc45a037b39af8733edcc983d8ac7b70b1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_344 : wideChunk book at3 at4 0 344 8 0x157789d8aadfa1ab1aa13aaa7e3eff7e1f0fc40df881bf0e4be0c27c392f1db53faa6f000501559e2e6bdd07bb5f557fc96fcb27f0aac80c6a9fc19018d405557809d9988b39af6741eaa7d547b7325af62c7edc3be80a8b9af741ee67d4dff259f2c5fc1d70000ba9f725ee67d4d7b92f4b1e587dc9788ba9fc000140faa5f0511e82a17d51faa1f014fbe9dbd367a67f117c7ee6bddafb99f53fea67fb931fa57f2e5e583fb8bb54de0a02a2ea7dcd7b99f53dfc95bcafff088c09004cc000004eccc459d4fb39af8733edcc957d8af7b70bd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_352 : wideChunk book at3 at4 0 352 8 0x5556fe006a42aea2042aea6e6fc959f90aba8a92ab1f215753769e444eafc955cafaa93a93928a20b2a20b2ca4aac3c4165948b0415cb79b9af3733e7d462bcd5b79f1f0e9aaadbd400855d44855d4dcdf910aba9312aaff215753769e4caa0aae57d549d4648356be04ad3c01577839af741eed7ddaff189fee12f5a78103d2f055be0ea7dcd7b99f567ee4bcc47b92f725e2e36222624362acbc4449587890d8892aef21b31b72bef87dcafbf1f76bee67dcaff187f2f9ee57f89c4559788908888d88aadf111172521127fbe4f87c9ccf92b1f2725e61bcbdf9392f20f12b0f21112212b22123212b22577feaf87d5ccfab92f630beaabfd5c978ea = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_360 : wideChunk book at3 at4 0 360 8 0x8abff1111b11157de422225622422abbc9cd793a0f276be4ed7cb8d7f9adf2e1f9157de22422362222422ab7c9d4f939af2733e4af7c9c979aef359e4e4bc75c44455e788908890888888939af2741e4ed7c9ccf971aaf0ede5c34a2af3c484446c44445c848444449d4f939af2577e4e67c9c979a9f0ebe4e4bc7c642aebd884c8448cccac59cd7b3a0f76bee67db98d27b7370c0aebcc54945d4fb9af733eae7dc979a3f725ee4bc4f42048ad3c40909449f8788121092b2f1024115735eae67d55bfaf18cf301ebcbc40a2fc3c44445c5e97888893a9f2735e4ae3c9ccf9392f317e5ffc9c978df = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_368 : wideChunk book at3 at4 0 368 8 0x2258de422242564425642464256404562aeffd5cd7ab99f5725ec6fbd5647ab92f20db11b111212b1158fe2224b1bc44484ac4c6cacdcafb9af72bee83ddafb99f72bfc6f7c407b95fe27312111b11111511112753e4e6bc9ccf92c5f2725e6f3c3ff9392f1a31111589e224222422424224e6bc9d0793b5f2e2e36de1e3cb863c56278890888888d9088893a9f2735e4b0fc9c979392f36be1dfc9c978e4884949561789109272f212b2215735eae83d5ccfaf1b4f365eab03d787144b0bc84ac89de79095910aba9f5735eae67d5c979b3f363eab07d5c978e88960791112d292c01f2b22225852572be564eb7c961cffbadf52575beee7e2138fab95f773ef4fcb15d6fc43adf73feae57d5d6f9a1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_376 : wideChunk book at3 at4 0 376 8 0x424b6bc4ac884848444ade17910ab9af5733eab67d5c979c9f389eab37d5c978fc896c791091099095910abbff5735eae67d798e1faad2f5e1791b1b11121211111212111212131b2b372beeffdcafb9af75bee67dcaff1c8f385ee57f88dc4b5fc884484ac884c8855dffab9af5733eab5bd8e0faad1f5725e35a2b57c44444444444446cc8c49dff939af2733e4e4bc96a7b1c0f2725e396aad3f553553743ea4ab4bd4dc97929293292ad1f53725e4ac0e57d49547444b43d67facef259be44ecbc94f5cb7a92b93f739e4444a6a4ae57d667b92f2b2252525725e4e8bd9939fab95f597ef4fcb1557fb3395fc572beab2bcf0c563f888888888088b90908893a9f2735e506fc964f9392f37fe207c9c978f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_384 : wideChunk book at3 at4 0 384 8 0x175f88a88891ba9f735ebabdccfae4f725e73bdc978a68ae9f1111111111721111112753e4e6bc97479399f2725e737c4279392f1d912e7f22522572be4444b9bc95c9789112b95f2225cbeab93d48895c97893abf12221312e3f5c5eb87c8a648956cf9292c5f575bf652444a4a4ae57d707b92f2b2587e4a4af7d495cafdab9f24ebeae57d6ffbd3f2c5563e99bd6f7babf2c572beab77d01c42424224264256442aeffd5cd7ab99f5725ec72fd56e7ab92f197111109a91099095910ab9af5741eae67d798e3faad0f5e1730e089111299292911910abbff5725eae67d5c97b1c6f559feae4bc6bcb6fc8894d488949561792933274f525afeaac3d9496afbe3f735eed7dccff71caf38beb4fd677f7140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_392 : wideChunk book at3 at4 0 392 8 0x892f1f121b15dfe2224b6fc486c45c97a79098d959b95f735ee57dd07af3f5e5ee57f8eb788cf72bfc51e25e3e4244a24ab63c4884c84acc855f17aba0f5733ebcc757d5787af0e38888909088888b929088939af2741e4e67c971f971d4f115e5c32e242238222222424222242224ea7c9c979399f25c5e4e4bce9f889f2725e3b6bbfc44484845627890abef21115dbe4b0bd75f90ae9f575e29dbc9597a67f7c7ee6bddafb99f5cfeb87fb8e97888fee2fd15dde2242222222e4a42224ea7c9cd79399f25cde5c747c43f970d28d888892daf121b1b111212111212131b2b372beea7dcafb9af75bee67dcaff1d0f10dee57f8974576f88908888b8889110893a9f2735e4bb3c9ccf92e5f39fe217c9c978e8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_400 : wideChunk book at3 at4 0 400 8 0x457ff88888afef17212111111b17212117745e4243103284eb7e1fd78b9ff745ef43e217d7928e5fdcbfafdf5f9ee5fd7dfb97f769ee5fdda7b97f72bee5fdda7b97f769ee5fdda7b97f5f5eeb7dda7badf769eeb7dda7b93f729eed3dc9fa68f3a10011014011101112101211212735e4e67c97cf97171daf123e5c34225f3e002244a442022444ae87c449c4888844895caf88a291292b95f12c2757e2444360022002220602565225215735eae67d797a8ecfaaf8f5e17512f8f210765e244004222444ae87c44488845895caf88a2b1292b95f12c220222031090910910959099095990abbff57c5eae67d5c97b1d8f55efeae4bc6fc4844577f888aeef121112121111725ede42224e6bc9d0793b5f25ebe5c75fc46f97110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_408 : wideChunk book at3 at4 0 408 8 0x6800088bdaf1787e2e67c585f8b00f13bfe4e4bc4ee15e00009cbc5e2f8bc3f17abe2e67c57ff89e5f1611fdc2eb0af00040779e2f33c5ed78bc3f1733e2bfbc4f278b09f795ee4bc6a45847888888909401f1411111121271411114745e424e8bdd6fc4271f2745eeb7deffc413bc395f173fe53bba3f7cb769f6e5fddd83fbe304fb769f6c07dcbfbba3f5ffeeed3ddcbfbbb4f4d5f8e53dca7bb4f769ebf7cae45dd83f8bb8b03f121601e42e2e22e2eee8fc44848445c848457f78d93b4f260de4e5fc51d82faa69f144555f9e5aa398c13c581f88db909088888d8be3a3f21211115fde2e4242cc3284eb7d98178b96fc729eccbefc9e5c6c5c5c705c9cbf8d88ddb01f1601e2236b6e5fc84444484844548854c51155cbf90c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_416 : wideChunk book at3 at4 0 416 8 0x80000020000082008080c2bc0458b790a76f24d9eef0fddccfbb14f760fe7abcf1ff71158b16f00100000117011111127b5e4f0fc98af9399f260de7a7cf179392f1d9177629e22882e22c47c48585f93b8a088889093b97f73de282222e424eea49d7c9dcbfb13f1454d7e5003c5cb7ab95f1625e64396f000001000000615e020cc9d3d9859887b9cf787eed7dccfb9cf609ee73cf47b9cf61dfdc4b60020000000023c2f78be2f0fc5ccf8b11f1607e279fc586fc29f725e3873621ef17c00480000804eccc0c59dffb3c3f785ee67d9817b30ff63cdece4bc7e47318778b0df11111d4212c71111112127743ee7bc504444849c978a33273f2c72bee8fd98b319caf8b0cf2af003400000b401001cb780396f000002121b23c787f8f57ddafb99fc603f8783dcaff112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_424 : wideChunk book at3 at4 0 424 8 0x100000000000100c8c45cd78ba0f179fe3c2c6fc4f9fb70b68b1bf111111421271411111142127141114128727e4e2822e8bc99c9f93badf747e28d2c288cece4fca34000001004000409011631e000082000822af3c93ffbb9af7635eee67df8f8f8a2fee227177635e2282236244e4ee222222424ee5fdcf78a0888b90938a08b912bbf2772fee8fc5153f7938a2b8c9528b18f0010000011701111112753e4e6bc98cf9399f2725e7c3c50f9392f1d901111631e0228002022222224e6bc9d0793b5f2733e5c7bfc507970da9000000040000420211735e2e83c5ccf8f09eef162febc2de2c5fc444444849c50444444849c5044451d17a893badf1411745e44eb7c9dd6fba3f145875be4ee7fd5cafac963 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_432 : wideChunk book at3 at4 0 432 8 0x4444444449c0504591f8889093808008909093808110ac808088c87c000240410100010004400240410010455ffab5f505eee83dd917bbb5f7e3ffe7f3fb89d44643e0000020004000812022c83c010455f7ab4f503eee6bddccfbb1ef7e3fde7effb88cc59078808808808bd2f2753e4e6bc9ccf931ff2725e7f7cfd79392f1b717763de2e28222824324ee28eecfc44444849cbf888a893b97f1172257be4e5fc559fa80f2757e2a325231cf00000400001011753e2e6bc5e7f8b1df1725e27e3c9c978c78000008000c73c00084004045cd78ba0f176be2ed7c784fbf970cd800000200800012020800002200823646ee6bddd07bbcff7e3e9e293dcaff0f5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_440 : wideChunk book at3 at4 0 440 8 0x119114111651e24f62822222424e5fc5044465489dc4585f912c5f272fe2aa27c8515cafa92290000010000091000615e01224b0bd542f89327fb735f6e67ef9047a05fb64bfdc41e2c9fc004000044046de67881893a9f2735e4e67c9c979326f40fe813c9c978f78bbb25f111111212772fe222222424ee5fdcf78a0888b9093b97f11613e44b07c9dcbfba3f145509e4eafe55caf8c9759000000042211735e2e83c5ccf8f0a03f1647ebc27e00202804200220236f17c40c49cd793a0f2733e5c4c93d037a01f2e1bd1324f22225a525724222258525724225875beb24ae48b0febd49d6fabbb9f747e58aeb7e21cb16649fdc44444849c505c4446c48591f938a3b94f111147212772fe22c23c8960793b97f747e28aa0fc9e55caf8c958 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_448 : wideChunk book at3 at4 0 448 8 0x11397f72fecc3c9cbf9113ba92b97f72fea44444a4ae5fdda7bd6f27522252572fe4ea46cae5ff54b0dda795a9b2ff2eb55977a8882910a9b9bf221052216553769e444acb7d5409942465ccb2cf0900000909d1200000009d793e0824000012082000c33c275f3f82092caf172be8ac49a2eecafc4504444849c505044444849c50504458ef91393b88b912c9f2772fee8fc51546f938a2b8c9438e632af1653e222228e5bd449dce78a0888889093ba1f73de282222a24e2823844b23c9dcafba3f1456c277572beb25de00200000080200031cf11400409011631e00822b1fc945fbb9af779feecafdf90778aafee24dcb780000048396f500000090500072de00e5bc49637ab22928af739ee6bddafb99f739fce73d06fb9cf655fdc59396f004000000004002011735e2e67c59478b92f1419e2ca7d5c978d7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_456 : wideChunk book at3 at4 0 456 8 0x22eecc7c5c444451c849dcbf8888889093b97f73de2222424e2823844b4bc9dcbfba3f1456279572be325362eecdbc5c4444750849dc444444849dcbfb9ef14111121271411c225a3e4ee5fdd1fab164ab95f192851335f21132225737e224ae4bc44488448968fb112b92f1162572be4c0444e3d2e22222424ee5fdc978b8b8b8b8d8a61397f1c2772fe2222424e2823844b43c9dcbfba3f1456279572be32556e8e97c444450849dcbf8b8b8b8b8d8e1397f1c2772fee7bc5c4444849c44708967f9397f15627951928dd9a7bbbde397fc72fee4bd99fbbdbb97f772ffcf6e73d877b97f5f1eb3bdcbfb30f756dea3fdd0fb9ef73decbbed96797eb888a3b32f111121272fe282222e424e5fc5045c4510889c504586f912cdf272fe2aa3bc9e54649b4e5fc88889dcbfa92b97f769ea4ee5fd98f9111292b97f275222743eaab33d5cbfbb4f7ade4ea474ae5ff548dcdf95a9980 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_464 : wideChunk book at3 at4 0 464 8 0x400444440500508c484004046cc40c49cd793a0f2733e5c4cefd90a7970e88b95f011111101123210113101277fe4e4bc9ccf9392f2675ec84fc9c978edb42f1111412327111141212711167fe4cc43c856af9396f62c67c7ee6bddafb99fee67bece7d0e7a12fee2a911683e0022222422f17c4049cd79399f2681e4e4bc99c7a1bf423e4e4bc75c59ff888888888888991893bff2735e4e67c99f7933cf6421e4e4bc6cc4cf7c88888848884888848899e7b112b92f156261227167133bf675ece7c99c791129b96f5925724222253525724225259257245661fea4b53d5d9bfba3f2c572becce58b325c36222224256e57dc9788888d8b90958c88b9cf1b17b66de4ab4fcadcaff0c9d139cf973de4e5fd59af9f0e957 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_472 : wideChunk book at3 at4 0 472 8 0xa0888888a5bb3f21272be282222822884256e22c47c46c956cf9395f13521e52284ad03c9c50c49b4800000800000480800396f009125b1eac24a2bedcd7db99fbe739e827ed98ff7104900000100000090100072de24b5fd5849a3fdb9afb733f6d23dce7a18fb66dfdc40e376d23c6c46dc848444446c5edd1f9090888d8b90909b10c9397f568de32ee53cc7488400400424044b5fd8849a3f9031112b9af5733ebcad17e90bfab35f5e1c71515e200220020020236620624effc9cd79399f2e2689ec85bcb869c5a3f8800880000808d98881893bff2735e4e67c9a379343f642be4e4bc74d568bea6a020a4ad13c41480419495a1fa89d928902c9116000c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_480 : wideChunk book at3 at4 0 480 8 0x89cbfb97f6a7e44ee4e57c949cbfab97f72fea44e444a4ae5fdda7bd6f27522272fea4ae5fdcbfa91a97f569fe4ea4d4bcdda795a9b51f3711350f220292252571225757e242044a424e4b7bc95a7f89093a96f104757e24a402ab4ef11305522157153737e442a0a442aaa6ed3c8895a6fababf22699ea123d665a5f80000004e8900000004ebc9f04120000917b1000625e2f6e8fc10496ef8babf04552be4b6200000020236620624effc9cd79399f2725e4d2bd90ef9392f19517171111142127141111112127141111421271411c225b9e4ee5fdd1f8a2b13cab95f1923ba020e5bc02401cb78480900396f009125b7eac24d0bedcd7db49fbe739e86bed9a7f7116800000012200000002000800822b6bc8449a0fbb9af7733efce867ed997f70f5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_488 : wideChunk book at3 at4 0 488 8 0x45ddaa788a3888d890b93b97f1711111212772fee7bc4445c849dc45c8973793b97f747e28aa7bc9d378a2b95f192df1776b3e22233236242e4f62232222424ee5fdd1f8a0888b912e5f2772fee8fc45c849ed54ef93fff14572fe325922d63c45c44445c4484444b00445c445d4849d5f88890ae4f12b0539e203a603e626afe224e44a444a2244ae4bc44448972f8912b95f22252225725e24eafc488b0825c44444849dcbfbabf1714717171b17272fe2e4ee5fc4445c849dc45c8971f93b97f747e28aa6fc9d378a2b95f192df714111412192772fe28eecfc5c5c5c6c5c9cbf8b93b97f73de2e2222e424ee22e44b8bc9cbf8aa9af2757e2a325a3b56f777b772feee5fdd5fb55f77b763dee5fddcbfb9ef747f6ec53dcbfaf9f5c3ee5fda9fbab7f533ed43dd37bb4efb697e6362772fe444e57c949cbfab97f769ea4ee5fdaa79111397f52572fee5fd5cbf911397f555c1eae5fdda7bd6f27523531eaeafc9d48dcdf95a99c3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_496 : wideChunk book at3 at4 0 496 8 0x880a00a08889089080008b8088888939af2741e4d77c9ccf97223f171e5c3be202222224242020222224ea7c9c97935cf2733e4e4bd1178b7f2725e386822d93c44484b0450445b1f9361f11121641e56242c5bc8574f93f0f543ef8fdcd7b5ff6b7eed7dccff7221f16dfdc5e62d8fc444444444844449d4f939af26c5e4d7bc9ccfa20f16be4e4bc6e6c3e00080008000080000840422ea7c5cd78b99f1725e287fc5b07ab92f1d7135ff222212221222226bdea44442444ae4bc48848b057c4d77dae7b5bf2222525925724222252525724225263feb24ae48a4c57d49747abb5af747e58aae3d507ab962cc96cb888889093b97f757e2222e424ee5fdcf78b8bbb59f1b16b1e4e5fc9abf88b912e7f2772ffc28aa7fc9d378a2f0c971 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_504 : wideChunk book at3 at4 0 504 8 0x45ddb778bb8d890b908b88b8bbba3f11212111721211b1b272fe4dafc51dd9faaa4f21451924f000108400001cb7b6af05d7ea8fc5cd78b6df1733e2d63c785147f70de8b6df11014110141111c10011270111b014126d3e02eafc575789382a2f00221f91000115dbe0222222db3c9b5789088939af26d1e4e67c9abf97227f177e5c3d22c63c00504844004400045c04444449d4f939af26cfe4e67cb91378baf2e1e516d9e00200022e22200022224ea7c9cd7936bf26cde4e67d12f8b9f2725e3c36af1010111120753ee6bdb4fb65f733ee4bd127b92f15d1368f22502157022226cfe204020444d9bd5b2f82c9095910ab8908800e6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_512 : wideChunk book at3 at4 0 512 8 0x48000682068208396f009004004120072de01224bc7d9849ba7dba0fb6ebf7ce73d187db72fee26716e9e0022202804220020236620624f8bc9d079399f2e26e7ec8bfcb871dddb9788888a39093b97f171111b1421c27147729e2222424e2823844bc3c9dcbfba3f1466279572be3253a00000088200004808d80000800208d91bb9af7741eee67df91778c1f72bfc3d60018000002019188b9af1741e2e67c785b8f8a2df6e15d2020800800dc3c4401024045b2780208aeff254feee6bddb7fbb56f7e457e2fbfb885c0000010000041000409011631e00822bbbc9537bb9af7733eed53df91578bdfee20f000040000104576f8020804808b6cf254beee6bddb77bb99f76b3e8a7c5e7f70fe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_520 : wideChunk book at3 at4 0 520 8 0x200000002000370f0072de0008000084201a00bdbd5678b9af1741e2e03c5daf8f0a35fee24510140121110400117011111112735e4e83c9bff9399f2e469e31bcb86fdc51c446c485c9dcbf8bbb6ff14111b121727147729e2832362e5a2e4ee22e44bd7c9dcbfba3f145557e4e9bc515caf8c984901040400400901040041170011257735ef083ddbf7bb7af467e313dcbff0f1800080008000dc3c01cb780002108006b7cf05e9eaabc5cd78ba0f16fbe2de7c785197f7121a10880a00908808b808b7cf111112735e4e83c9bdf9378f2e463e30fcb875446c485c9dcbfc0bf1776dfe282236242e4e28ee53c505e5bd78d8b79f2d26f1e22e44bcfc9dcbfba3f145553e4e9bc515caf8c99c888dd7d351d9fb97f767eddfd111a4fa6a3b3f72fe8ecfd11d9fccaf2f7747f3aaa3dbb7bdd92d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_528 : wideChunk book at3 at4 0 528 3 0x440044004004046cc40c49dff93e2f2733e4e4bc9c17b237f2725e35a2e2e222228424e282e222228e424ee5fc504444849c50470897bf93b97f747e28cc4f2ae57c649a4000100400400901040400041170010257735ef083ddc0fbc2af46de31fdcbff100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 531 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168)) (appendSafe (wideChunkSafe sound4 g3_176) (wideChunkSafe sound4 g3_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_192) (wideChunkSafe sound4 g3_200)) (appendSafe (wideChunkSafe sound4 g3_208) (wideChunkSafe sound4 g3_216))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_224) (wideChunkSafe sound4 g3_232)) (appendSafe (wideChunkSafe sound4 g3_240) (wideChunkSafe sound4 g3_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_256) (wideChunkSafe sound4 g3_264)) (appendSafe (wideChunkSafe sound4 g3_272) (wideChunkSafe sound4 g3_280))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_288) (wideChunkSafe sound4 g3_296)) (appendSafe (wideChunkSafe sound4 g3_304) (wideChunkSafe sound4 g3_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_320) (wideChunkSafe sound4 g3_328)) (appendSafe (wideChunkSafe sound4 g3_336) (wideChunkSafe sound4 g3_344))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_352) (wideChunkSafe sound4 g3_360)) (appendSafe (wideChunkSafe sound4 g3_368) (wideChunkSafe sound4 g3_376))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_384) (wideChunkSafe sound4 g3_392)) (appendSafe (wideChunkSafe sound4 g3_400) (wideChunkSafe sound4 g3_408))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_416) (wideChunkSafe sound4 g3_424)) (appendSafe (wideChunkSafe sound4 g3_432) (wideChunkSafe sound4 g3_440)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_448) (wideChunkSafe sound4 g3_456)) (appendSafe (wideChunkSafe sound4 g3_464) (wideChunkSafe sound4 g3_472))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_480) (wideChunkSafe sound4 g3_488)) (appendSafe (wideChunkSafe sound4 g3_496) (wideChunkSafe sound4 g3_504))))))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_512) (wideChunkSafe sound4 g3_520)) (wideChunkSafe sound4 g3_528)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 531
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x1101ffa03ef4729e888920f7dc1e7a394f4729e88892edfddcefa3a5f474fee77c1dfa3a7f4476fee9fdd7fb9df7fde92edfc127bbbdf473be023ce9f7075ee0e7dddec1c7b97f06fee5fdcf7bb94f7777b73bee5fdd57b97f73deee53ddedcefbfef755ee9fddefdb9df047ee5fc0e7baaf72fee7bddd3fbaaf00fee5fddefb9df75fe8ea2036f406be8e53d111241a7b833f4729e8e53d11125dbfbb9df474fee97de3fa394f76feebfd1d3fa23b7f4755ee9fddefcbb7f045eeef7d00bf806f3c5cb7b96f065e0c7dcb7bb2f74bee5bdca7bb2f75fee5bddf7bb2f72dee63dcb7bb2f72deecbdd2fb96f729eecbdd7fb96f7b1eecbdcb7b9cf72deedfdd3fb96f74feecbdd7fb96f7b1eecbddbfb9df76fee63c187bb2f74beecbe077baff739eec3dd97baff739ee63c027b56bfc17782df059e0afdd7fbbef75fe0abc14f828f75fe09fdd7fbd8f75fef63dd87826f04bef63dd7f824f047e08bc10f820f75feec3c01f802f399d1fba3f03fe07bdd1fbb0f747efa7dd1fbd6f747ee7bdd1fbf3f747ef5bdd1fbd6f747e077ddef81cf77bef5bddef816f003ef5bdd8781bf7d9e06bcefe6019f031f8e73f1ce7e398fc743ee7bf1ca7b9cfc739f8e73f1d0fe3a1f73df8e53dcefe39cf73beeabc0bfba1f77bee77dd3fb9cf739eec3dcc7816f739ee87dcf7b9cf75feec3c0afb98f75de003d3ed3c09f812f023e043dcc7b93f731e03fc077b94f731e037dcc780cf731e02fdcc7bb6f731ee97ddb7b94f731eedbdcc7bb6f731eedbc057ba7f013ee9fdcc7808f00fe01bdcc7ba5f00bef1fdcc7ba5f731ee63c027803f005ee63c00fb98f731eebbc007b24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x11ca7a394f409be8e53d1d2fa394f72beebbd1ca7a2394f729e133d025fa22396f729ef27dcafc17f4444494744472de0f7c1c7834f972de0abddd1fb96fc01be803b84af7777b72bf05fdcafb94f73deeeef6e57dcbfb95f72fee7bddca7baef78feef6ee5fddcbfb9ef774ff6e63c14fb97f7d3ee87dcbfb9ef774bee63dcc7b97f73dee63c24fa338e53d1ca7a394f091e11fd1ca7a394f74bef1fd1ca7b96f75fe8e53d11ca7b94f08de8117d111cb7a395f729ee7bd111251d111cb783cf06fe0cfe5cb7828f7747ee5bf0067a2d8e53d1ca7a2394f44449474474be8e53e5d7fa394f777be8e53d1ca7ba5f449474449474972de09fddd1fa600bf2d91ca7a394f44729e8888e5bd1cafa23a7f4729e8e97d1ca7e3b0f4729e8ebfd111cb7b94f793f8ec3d111cb7bb7f73beedfe5cb7bd8f7747ee5bf1db79e28e53d1ca7a2394f444472de8e57d11d3fa394f4729ee97de3fa394f72deebfd1ca7a3b0f44472de8e57dca7b9ef4472dee77dd57b9df972de09bddd1fb96fc76de81e2044f4729e8e53d1111e87ca3a2394f4729e8888e9fe51d25d7fa3a7f7087e8e53d1d3fba5f9474972def63dddefa63b6f3153210be66675cb7ebaff9729f6e5be66675cb7ebc9f9729f6e5be65dbfba7f75ff6edff5d97baffd793f2e9fdd7f841fb03beecbdce7b98fb77bee63c2079ee = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x660fde1f7da9a83e7b393fa731ed94d4e63d83dfd3535398f676df4e73db29a9cc7b3b6fa6749e1ebdd27879f749ee77dd27b9dfa749ee93c3c7ba4f0eff4e63e9cc7b98f0edf4e73dcc7bb0fa739f54e63dcc7875fa731ee63c3a7d398fa731ee63dd7fd398fa731ee63c39fd398f731e1cbdcaf1f0e1e1bfc37786df731ee4fc367b93f731ee4bc35fb94f731e1abdcc7869f731eedbdcc7bb6f731ef27ddb7b94f731eedbdcc7bb6f0d1e19fc337bd7f0cbee9fdcc7864f731ee63c31fb98f793e18be13fb98f74bee63dcc7861f0c1e17fdcc7baef75dee63dd77b98f0bded8a394f729e888928e8888928e88e97d1ca7a3a5f4729f2f27d1ca7bb9ef4729e8928e92e5bc17fbba3f4c029e576394f74fef1fd1ca7a3a5f4729f2ebfd1ca7bbaef4729e8e53dca7a058f44494729ee8e53d1d2fa394f474be8e53e5e4fa394f773de8e53d1251d25cb782ef7747e9804fd105df0b9ee53dd2fb94f0b7ee53c2d7b94f0b3e15fdca7ba5f729e13fdca784cf095ee53c237ba5f089e10bc1ff83af06def27c19782df73de07fdd2f819f025e7ea2059f0b1e15fd1ca7b94f4494097ee8117d1d2fa23a5f4729e15bc2afa24a3a224a3839f4474be8153dca7c13f975fe14fc297bb9ef0a3e143e418f82cf703de8063c08fa238e53d1ca7a3a5f4729f2ebfd1ca7bbaef4729e88e53d1ca7b94f44947444449474449474972de0afddd1fa6010f2d93213fe6665cb7b94f793f6e5be66675cb7ebc9f9729eebfde3fdb96f99d9d75ff2e9fee75d97baffd793f2e97dd7fbc7fb761eecbdce7b98fb73dee63c2779f6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0xcc323c63fb539cf6ca731ece4fe8637b396fa6a731ed94d4e73db29cc7b3b6fa765ece5be9a9d0fb63a4f73bece77e9cc7b3b6f749eedfdd27bb7fa749ee93dd57ba4f73bf4e63dce7bb0fa765ee63dd7fd398f731ee4be9ce7b9cf74bf4ecbdcc7baffa765ee63dd7fd3e0f731f4e87dcc7baefa739ee63dd87d398f765eebfe9cc7d3a1fa731ee63c30fc59c5f189e30fc6178c1f731ee4fc6078bff727e2fbdcc78bdf731ee4bc5e7bc8f731e2efdcc7bb6f731eebfddb78baf731eedbdcc7baef76df08fc5cfbb6f171e2dfc5b78b5f731e2d3c59fb92f165eeafdcc78b1f731eebfc4c7887f731ee4bc587b92f731eec3dcc78a5f75fe283dcc7886f731eebbdcc7860f0ebe17fdf572bee57c57f8aef72bee87c56fb95f747ee63dcafb9bf75dee57dd1fb9bf72bee87dcafba1f73dee57dd1fb9bf72bee6fdeb7b95f747ee6fdcafbaaf159eeabddefb98f755ef3bdc97baaf77bee6fdd57b98f13fee63c42fba1f761eebbde3fb98f725ee63c3a7b9bf731e2afdd778aaf7079854f8a8f6a6a14fece5be9a9d57b6398f761f4e63d9cafd35353b2f672df4d4e87db1cc7bb0fa737ece57e99d27bb7f749e29be9d27d3aaf749ee77dcc7bb0f749ef3bdd27babfa731f4ecbdcc7baffaa731ee63c52fd3a1fa739ee63dd87d398f731ee4be9d0fd398f731eebfe9cdfb98f75df4e63e9cc7b98f149ef9396f72de28fc517b96f765ee5bdd97b96f765ef5fdcb7b94f75fef1fdcc7b96f765ee5bdd97b96f765ee5bdd97bc9f72dee53dd7fbc7f739ee5bddbfb96f765eedfdd97bd7f76fee9fdd7fbc7f73be287dd97bb2f75feebfc507bb2f793eecbdd2fbaff78fee63c4ffbb2f739eec3dcc7baef731eebbc4f7bbfcc277c4e7b53539cf6ca137ece4fe9a9cc7b3c8fa6a6a739ed94e63d9db7d35398f676df4ce93dcefb39df749e26bdd27899fa749ee93dc97ba4f757f4e73e9cc7b98f131f4e63e9cc7b98f12ff54e63e9cc7b98f725f4e63e9cc7b98f75df4e63dcc7baffa731f4e63dcc785ef6d92de257c4a7893f125ee63dc9f891f121ee4fdca7b98f11fee63c477b98f11bee63ddb7b98f74beedbdca7b98f76dee63ddb7b98f76de233dd3fbb6f74fee63c45f88af113ee63dd2fb98f75fe223c43fb98f731e21bdcc7885f731ee63dd77bb0f731eebbdcc7873f68b98427883f6a6a105ed94d4e63d9cafd3a1f6ca6a6a739ed94d4e6fd9cafd3a1f6ca6749ee77dd27881fa749ee93de77ba4f757f4eabdd27b9dfa731f4e73dcc7bb0faa731f4e63dcc7b92fa743f4e87e9cc7b98f101f4e63dce7bb0fa731f4e63dcc787ffa731ee63c397b56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x111c9e38e73e0a78e08e3f111141745e424e2f23c71cefbb0f1c111114173be424e2edfc5ce78b9df749ee63c5cef939df755eef7c445cefb9df74fe42e77c9cef8a39df74fe2828e77dd3f93a4f16de4eeabddef8a3a4f14dee93c4cfba4f725ee93c33fb228838bd1ca7ba5f821e8e53d070fa2248e0f71bfe8e53dd3fbc7f4729e88892edfddcefa3a5f474feedfdd7fa3a7f755ee9fddefa23b7f474feeabdd3fa3a7f976fe2d7dddefa081f0f3e93e21bde4444524e5bd595cc7962b97f272be4444524e5bd595d0f962b97f272be44524edfdd27b9df731eae5fc9d579493b2f731eebfd69cc7aba1f273bee63c6efab97f731ee4bc9d0fd3b2fa731eaeabf5ebf939df731e373e9cdfd398f572feeabddef9398f73be36fda8446d788d9f1c11111411b1e435fc9c5e478e0e08888a0b9df2749e4e2edfc5ce78b9df176fee77c6b78a39df74fe4e77dd57b92f1473bee9fc445dbf8a39df74fee93dcefb98f273beeabdc978a0a0a39df74fe4e93c5a793baaf77be28e93ddbfba4f117ee93dd57ba4f0c9ed8a21abe4353c8889c9d6fa92b97f2791eae87cb088889c9d57a92b97f273beae87cb0889dd57bbdf2755ea4eabc9cefbaaf77be4e4eabdd578c9f5749e2cfd5cbfbcef725e4e77d5d0f939df749ee77dd2788af273beeabdd3fba4f79dee93c3c7abaaf749ee63d9a4469f88d2f1c1111141745e424e2eafc70704444505cef90938bb7f173bee73dd878e0b9df73bee9fdd27b98f173be222e77c51cefba7f21273beeabddef8a0a39df74fe4e93c59793baaf77be28e93c50fba4f113ee93dd5fba4f0efeb9b3068f8d0fc739f8e73c67fe3c4f731f8e87dd87e41ff739f8e73f1ce7ba5fc7a3ee87f1d0fb9efc7b1ee77dcefb9df19dee77dd3fb98f73beeabdc97b9df74fee63dcc7898f743eec3dd77becf731eebfdcc7897f731eebbdcc7863f5c5ca7b94f19be333dca7ba5f729eebfc65fbaef195ee97dca7ba5f729ef27dec7b9ef7a3ee9fdd3fbaff74fe327dd3fbaff75fe21fdd77bc7f7d9eec3c3b79ee = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x383823dbc705ce78e0e39cf1ebe298e53cb1d0fbb0f14c729e23983d3c479f8888e0a6394f6c743e58e87dc978a08888a0a10938a0888e7f11c1ec35fc9c978babf14172df832fc985ef93b95f747e2e5bd9cb7b08ff672bec1abd6a7070707978f1f1c1c739eec3c7071ce78f0f6731e3823983bfc47778888e0a6394f212c743ee7bc44445050849c5044473788dff212791e2eafc505cb7e0caf26179e4ee57dd1f8b96f672dec23bd9cafb07bf52fc1c11c111114142127141739e3828e73dd3f8a6394f2731e384ee87ddef8a6394f1c739e222828424e28222828424e2828298e53c985df93b95f747e28ce5bd846fb395f60d3e8d2394f4729e88e53d1111cb7a395f4474fe8e53d1d2fa394f72deebfd1ca7b95f729ee7bd1111cb7a394f72bee53d1ca7a2396f73beeabdcefcb96f175eee8fdcb7e3b6f435c1c11c11111c14612c14173be382e73c705cb7b9cf75fe298e53cb1d0fbb0f14c729e2e63c4445cb78a6394f6c743e58e87dd778a088bb7f176fece93c9d578b9df14172df8f63c99db793b95f747e2e5bd9cb7b3b6f672becedbd6bc476f8e0e0888ba2f14142127141c1c111173be2828424e2828e73dd878a39df74fe4e63c5cef93baaf725e298e53c5cefb9cf1414212714141473bee9fc99db793baaf77be28ce5bd9db7b395f676de9fa23b3c4444505d1788ebf1c212b1791e2222282e77c5ce78e10958bb7f11173bee77dd3f9095baaf7a3e2edfc505cefb9df19de2e73c5ce7b9df761e4e93c5c795baaf725e2edfdd27bb7f749e26bc9d57ba4f1d5e2edfdcefba7f749ef3bdd27868f6251074fa22220e8f4729f239fdc737a22223a5f4729f2edfddcefa24bb7f777bee77dd3fa3a5f474bee9fde3fcbb7f16fee2b3dcefcbd7f76fe397dcefba7f74fee77c3d7a1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x71cefbb0f1c1739e3828e73c8af8a6394f2731e384ee87dd878a6394f1cc121fe22228e73c8078a10e138a6394f1739e382e73c7051ce7ba5f14c729e4e87c709dd0fb9ef14c729e222828424e2828298e53c9862793b95f747e28ce5bd84afb395f60e1ec8a29e44ff1ce7e39cf225f8e53c88fe3a1fec729e443c877e39cfc739e407c82f8fffc729e3e3f07a7ba1fec729e3bfdd37b9cf1dbe3b3c74f8e4f1c5e37bc6d78d5fe1a7ef7bdce7ba5f739ee97c68f8cdf743e323c61fba1f73de2bff9ce7ba5f153e28fc4ef894f109fc1fbc37fb738910f21fe43bc73044508278fef14211e7e4e283bbde478b9cf11739e38437c867888a0a10938a088a0a0e3f1c3e424e353dc978a0b9cf1217f8f47c5075f8e8f1215f8f47c9cc7909f211e4ee87dcf78babf20feeafc50506878ccf218fe30bc9c577b92f14151e28bc4e7893f107ee4bc3ef86ef751c1c1739e3828e73c8378a6394f2731e384ee87dd878a6394f11c1cc111414212714111114142127141114142127141414c729e4c307c9dcafba3f14672dec24bd9cafb06df4531739ee73c82f8904f1111c774be4256e5fdeff8b96f1111141c1739e38e73c81f90958b96f11141411d7e2e77c84ac64505ce7b9cf19fe2e73c5ce7b9cf761e54303cadd0fb92f1765f429fe84df93aafa205e2e5bf1ca7d392fa0d9eb922101f201e3ffd07f7a224e3bd3fc729e88888e97d1ca78fdf1f9f38f88883a3d1d3fca3a23a5f474be3efde3fc8c6f17fee2b7dce7cbd7f1f5e3e7f1ca7b94f105e1f3d0e4729e8e53d1d3fa394f474be8e53dcb7baff4729ee57dca7baef44729e8888e5bd1ca7b95f729e8e53d111251d111cb78d8f75bee8be5cb78bef7747ee5bf1c9fa04887c79111149396f6c743eae5fc9caf9111149396f565743e58e63dd87ab97f272be445252a4ae63c9cefab97f27292765ee63dd7fad398f5743e4e73dcc7bb0f572fee63df4f93a1fa765f4e63d5d57ebd7f2739ee63dd87d39bfa731eae5fdd0fb9ef2731ee77c7bfb4d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x13cf277e6026602c630e8bc0d0a1d6f98c2044300c3a2f8882741eea7dd27b9af749eee3dd27b99f749ee4bdd2791bf749e22fdd27b92f36b993af273e6ce6fcd89c79db1b1b1b3f7f36c3b63638773e70fe7cee21a1b31eafbdaf731ef0fdf77b99f731e4dfdcc7927f731e223dcc7b92f393764dbc9afde39efb269f6e57ef2f20a7db95fb72bf6e8bdeffd933f745ee57dd17b95f789ee4fdeafbdaf75def0fdf77b99f75de4cbc4c7887f75dee4bcf5e64c7c9879b1b396f34636363636434636383873fe6910d0ce5bdb1c9fbc4f6727ece4fdb31eafbdaf731ef0fdf77b99f731e4bfdcc7919f731e25fdcc7b92f3f7992ef25be6c6c4b3ced8d8d8d8db0ed8d8e0e1d179dc4343636393f789ece4fd9c9fb663a0f753ee63dcd7bb8f733ee63dc97b98f231ee63c437b98f725e7c3312bf255ed4d44a7d9c9fd3535398f6791f4d4d4e63d9db7d3535398f676df4ce93c947b3b6f749ee93e9d27d398f749eeafe9cc7d398f731e49fea9cc7d5398fa731ee63dc97d398fa743ee87e9cc7b98f75df4e63dcc785ef59d26f24be493c91f922f731ee4fc90fb93f731e483dcc7bbdf23fee53dcc791ef731eedbdcc7bb6f731eedbdcc7b9ef76dee53dcc7bb6f23be473dcc791bf731ee7bc8d7ba7f731ee63c8cfb98f731e463dcc7b9ef22fefb3dcc7bb0f731eebbdd7fb98f731eec3dd7fb98f149e45bdb9f3044445050849c5044445050849c505ce78e0b9cf1c14739ee97c531ca793a1f1c27743ee7bc531ca7888a0a10938a0a0a6394f2618be4ee57dd1f8a3396f612dece57d838fa30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x198a97951f232426006362a1e0050fcc1989c7b33393f66666611a80df4e6bddc7b99fa725f44a7e8a7fd091fa725e5d2214ef0400400091172de000008088e53c0040001010004010111ca780396f11259e120e5bc5c4a3f933c06f7735eee67ddc97b94df739e243dc97b92f3cd98a6794bf003100636295e00503e01989a7b333393f66566a77ff4e6bddc7b99fa725f4487e84dfd149fa725e5933291e6c62c51fc0d099cb7999946f28be2ce5bc0cd80004c04eccc459d07b3bff6735eee3dccfb392f6241ec23fd9c97983ccc018c1900d18d8cd8000004eccc459d4fb3b8f67c5ee93dccfb392f623dec237d9c9791da2780143f300632824880887f3ecd0e4fe2219a045d07ba9f749ee6bdd27bcff749ee4bdd27928f749e50bdd2788cf749ee4bccb507c00a07980318044044133f8668727f10ad0e83dd4fba4f735ee93dccfba4f725ee93c8efba4f135ee93c9ffba4f725e61a7de6cf83cc9ef8051c393f3008630673fe0690ce4fcc2102220061d17c4443a0f753ee93dcd7ba4f771ee93ddc7ba4f725ee93c8e7ba4f133ee93dc979e7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x154b37a91082ca92b95f1059521059652572be4a583c41659548b055c15cb79bbff3735e6e67cdc97d0a7f32cbe6e4bcdc9798eb2793395f22c7e210e7fca1caf908439ff625368810848882bfe210910e83dd4fba4f735ee93ddc7ba4f771ee93dc97ba4f14dee93dc97ba4f725e75eecb17961fbcb2c1f6e57ede27e5e5b95fb72bf6f13dd17dbadf2bfee57dd17bc4f727f8f13df8fbfdf75def87e06fb99f75dee4bc52f8a0f75dee4bcf0660000c6c60c8068c6c60002766622cea7d9cd7b392f771ee67d9c97b126f612dece4bc8cf0e4fcd8c1900d18d8cccadf832031b1b183201a31b180009d9988b3a0f6741ece4bddc7b99f6725ec497d84afb392f2f75ef2bbe6c6c868c6c6573cad79b1b2152f29de68c533cd8ca37b1944f434283e4fbd89e7b23613af26decc4c7d98977b663e3f735ee83dd07bb5f733fdc4afc92789df129fdc8c2b9e56fcad7998151f40297e517d98cacf958f000027bec55fcddcf8143f413b281e55bcddcfb155f01273e4d7c98792df11741eea7dc97b9af771ee67caa7953f725ee4bc957923f139e24fdc97b92f4fd9b183201a31b1999800000009d9988b3a0f677fece6be204fb392f6245ec24bd9c97912 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x6c6c46c4444c4845d178d8e0d95b95f789e36222276e57c86c462084c6cacdcafba9f72bf093dcafb9af771ee67dcafb92f76de2ebdcafb92f38f12e9e25cfc444706c84844444706c84846dc9d6f890ba2f81745e4e57c5d179395f1c2745f0e83dd4fbaaf735eeabddc7baaf725eeabdc978b9f04beeabdc979fe88b9791112d2971f2b52222258572be56a44eb7ca1d17badf5288267eae57cb1d6fbc4f575bf0ae57c9d17ba0f753ef3bdcd7bcef733ef3bdc978b8f16fef3bcb87bcef725e8ae25bfc6f1f9f8d896ef1112a211b745ef13c6c4444a0845d178d93a2f72bef13c6c461d17badf21745f02e8be0affc3a0f753eeabdcd7baaf771eeabddc7baaf725e2dbc5afbaaf725e92625b7c4b678d888890908d8d888890908e0d93adf1b1745e242e8bcade05d1793a2f8741eea7dd57b9af755eee3dd57b99f755ee4bc5a7824f755ee4bcf2665afcb579b1b1b395f3b63636363672be76c70710ce57e1d17b436395f6727ece4fd9c9fb95f789ed8e83dd4fb98f735eee3dccfb98f725ee63c58fb98f725ee63dc97a1c9caf91131292b92395f729e45a7c8894b37929395f572472bee53c894b27a92b92395f729ec4e57d4b1caf962f572472bee53db31cdfb9af737ee83ddafb99f737fc2a7c51fb9bfe737fc94e22d3e44a420484444e57c4090b1f8812111397f535122d1e2ae048424587c4090455d4fab9af5733ea59fd5c978a8f145eae4bd5c979af = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0xdba2f789e3638364647c6c9caf8d8dd898cf1112303e2436383638364e57c6c9caf8d88909098d959b95f741ee57dd07b95f725eee3dccfb95f725e313c177b95f725e85f21e63fef2cc77db95fb31be62fef2cc17980fb72bf65dbcba7d972f2dfee57cb6f96bfc26dee57cb1792ef7c7ee6bdd07ba0f76bee67fb861f82dfee3c5131be633cc5f8dd88917ff1212ebe382383662bcc4f8890908973f1212dde42382623edeff9171f30feee7c9caf8986f2d5e24d7c8b0f92df741eea7dc97b9af771ee67cc2f984f725ee4bc61782cf725ee4bd4bec6c706c8c1f8d9395f1b11b1bb1121211111212111212131b2b372bee83dcafbbff72bee6bdd6fc09f72bee4bc60f82bf72bee4bcd2c460bcc0f980f22ffe44e73c8ef14888894d5caf9597ef2fbea444a4a5c7c9d17a933134f572be585f3de27a960f6572be45efdd07bbff725ee6bddc7b99f725ee4bc6078bff2f5e5e7dc97b92f4d7b1b1745e36383656e57de278d88d88889de10d8888909088d51098d959b95f741ee57dd4fb95f735eee3dccfb95f725ee4fc5f7b95f725e6f363625e3c6c706c8bbf8d88dd976f12ebe238243656e222242422242562636566e57dd07b95f77fee57dcd7bb8f733ee57dc978bdf055ee57dc979d3d8d88d888890908e0d93adf1b272be36378224242224242636566e57dd4fb95f771ee57df17baaf733ee57dc978bbf04fee57dc979a5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x396f72de693c0d1f80006a080000000482396f729e2000000677c1041989a7b30ba2f6345ee73ddffb9cf787efbbdccfb9cf333ee73c67fb9cf343ee4bdc979f781a08080e5bc101cb782006e9a0f033fe00001a5ae00000020000042436478f57f1dffe3c3f7ddee67f0cc7e0cbf72bee4bcc767bc0000000cef8208000000048208000239ff1088267f102e8be1fcfbd5f7b5ee77de1fb9df733ee77ccbfb9df19dee77cce7b92f725e6dba3f747e66fccd7ba3f333ef13df4f998f7adee8fdcf7ba3f7e7ef47deb7bf5f7adee8fccbfbbdf7d3eef7dfafbbdf7d3e4bfdd87bc7f78fefa7df4f996f3ddc114141c1b2121132be228283836464fc48705050706c84859cb78e1395f1c2b72be58ce87dcd7ba1f741eed7dccfba1fe743fc323c197ba1fe39b132be220022422223800220280222028236238236464202422424ea7c9cd79399f2329e4e4bc9c978c7f063e4e4bcb9c464fc806408844008884b0008884188244b15895caf89612910abbff5735eae67d5c97ab92fa18dea64bd5c97968dd88889090888890908e0d8e0d9395f1b272be36224242636566e57dd4fb95f735ee57dc97bb8f733ee57dc978c5f05fee57dc979a1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 8 0xd7f800002020020800000202002080002020480c393f040473fef43c01cff8b393f672bece4fd9d9d07ba9f73bee6bdcefbcff73bee4bdcef9aef73be373dcc7b92f421010100000044110d6f8202000048089aaf04040353e080000848e008225b7c89e7bb9af7741eeed7ddccfbf0daf07ffdc61221adf0040009011404044729e00000020080808088ecfc24345c4d5f80002080020896cf2277eeea7ddcd7b9acf7733eee4bc6cf83ef725ee4bce84004000021000001000000001011741e2ea7c5cd78bb8f1733e2e4bc46c79392f20711357e00822800202226abc450044440004044444449d0793bff2735e4ee3c9ccf9392f1afe0f7c9c9794ed4f8000000482080000000482080000239ff090473fee53d4001cff848239ff729e24eb7d61d6fab95f2745ee83dd4fb9df735ee77dccfb9df725ee77c6b7b9df351ef3bdc97a318e53d111cb7eb95fd434fe88e97d1cb79a4fd72bfa683d10cf7a395f472bf84dbdcaf931f73def0fdcf7bd5f76bee67dcf799bf1a3e337fb8e14434fe088080068fc040cff82002022394f000010000041004044767e0677c345caf89a6f2126be44c3dded7bbc3f7733ee697dccd78d0f199ee4bdc979e8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_112 : wideChunk book at2 at3 0 112 8 0x900400377e000008020000000084422e83c5dff8b9af1733e2e4bc473f89b7f5725e43e26ebc44445050a88444445050a084445050a1d179388a0e3a2f789e50fe7c85d17939ff8727e4e8be1d07ba9f755ee6bdd57b99f755ee4bdd579b9f1d5e397dd57b92f435dcdc7bbbbdba2f72fe6dfdcbfc01f7729eeeef6e77dcbfbaaf72fee7bddca7bbdb9df74feef7dcbfb9df72feef7dfafdb9df339ee5fdd57970f72fee7bdfafbecf774bef3bc9ffbaaf77bef5fde77baefb7afea6221b6f04040000010044729e080886d7c00024040d8f82021395f0400049104004112dfe593c9f7bb9af7741eeed7dddafbf0e4f1c5fdc6d621b5f04040009010b044729e00080000200040008120226d3c01044b77963f27beeea7ddcd7bb99f7367eee4bc71f8e1f725ee4bcd2400400365e00000006c7c010002c00401000084004045d078bbff1735e2ee3c5dc78b92f11c1e4e4bca2dc44444889c505c4446c489caf938a3b94f11112471172be44e57c9c51cd87ab1389aff72fee6bdcbfba0f72fef3fdcbff0def085ee6ff9cbff1cc886c3d111251d1111251d11251dd17ca3d0f7c789ee57dc9fba0f753eef7dcd7bbdf79feef7dc978ddf083eebbdc97979 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_120 : wideChunk book at2 at3 0 120 8 0x5c44444885c4446c491c4444849c5045caf91395f27147729eac4e2e5bdcbfb9af72fee83dcbfb99f72ffc3e3c27fb9bfe72ffc66a21c2f0040404000010040040400001004000365e22808088f43c24105c4d5f80208978f2291eeea7ddcd7bbcff7389eee4bc7b784df725ee4bce672dee5bce0f81c0f00000472de1208e5bdca7a80000000482396f729e2000001208a000e5bc2411cb7b94f122efeace5bd5caf9147f739eeffdce7b9af771ee67dce7b92f739e3d7dce79c3f725ee4bd3ec729e88e53d111cb7a395f729e8870bd111cb79c1f444377e6c7dcaf9aaf972de683df0bb7b95f28dee7bdcd7b9ef741eed7dccfb9efe1e9e133fb8ecc004000381e00800088e53c0000400002c840100349c400cff88975f228beeea7ddcd7bb99f737feee4bc79f84bf725ee4bcc6c040400040010044729e0808000812020812082e08088002000823646ee6bddd07bbb5f779fefc3b7c227b95fe2cf200000120820120001a013a6fbc1040ddf80024880019ef09049729e245cbd4a0f8b91bafb735f6e83edccfdf0ecf1d3f66e3fb8cfcc9bef0000001000000009049729e20000122000677c24125ca789171f5281e2e46f7edd4fdb9afb733f6e4bc75f8e8fb379ee4bdc979b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_128 : wideChunk book at2 at3 0 128 8 0x9000493c1e00000092e53c400002401244002401100125ca789001a3f009122ffea52fc48ea7db9afb733f677fedc97904f1fdf6727dc97b92f3993277bc240001244000000040000024104001cb784824b94f122fdeac2e476beddffdb9afb733f7ce73c7efd9cffee2eb11ca7a394f44494744444947444947494729ef85f7dcaf94af73deeffdcf7b9af77bee67dcf7f103f1f9fdc57264eef8480006a0800000004824b94f1000000904100072de245f3d585c8ecfdbbffb735f6e67ecee7b9cf1f7f673bdc97b92f32d11dbf200322002123b5e004240445f3d8848ecf9031113abbff5735eae67d5c97a9d8fa1f5ea737d5c9795289d7f3ade757c4ea78888a0a11e13888888a0a1190888a0a109388a0e1d3f789e4c68bc84bdf9396f6727e58ce83ddffb92f735eee3dccfb92f725e74bce8f902f1f3ee4bdc97a358dd9d0f1b1111cb212b72bef7fc4444446c5ece7f9095b95f725e322222362e42563222e73c6c5ece779297af2b72bee4bc64e89ce7cb9ef272fea737cdc978ea01ee733ce5f9caf7393eeef78e53dd2fb97fc72feec3deffbbbbde397fc72fee7bce47b92f7729eef6ee5fddcbfb92f774ff6e73cd0fb97f325e5e7dcbfb9ef38fefb3ddd2f965f293ee87dcf7b9ef38deebbece2faa1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_136 : wideChunk book at2 at3 0 136 8 0x89fcf0014112110011113f7e00022623c0444444fd791f9f12b1112753e4e6bc8fc79399f23d9e4e4bc84f853f2725e5ee27dfcfb79f5f14141111212c114141111212114141413e9f6f7fc8f9f8d88909b4f2b12134de4261bc8b47955f741eea7dc97b9af3e5e7c7ddc7b99f725ee4bc847852f725ee4bd1e45dcf878bb888d890b93b97f73de2e22e2ee7bfc4444849dcbfb92f1411117212772fee7bc5c5dcf778d89edf272fe47b3c45c88c2f93b97f725e28a553c9d5f8a2b92f19447dcf5f9eaf3d3eeeecfdd9fbbd9dff772fee6ffdcbfbbdf747eeecfdddeddcbfbb97f73de7a3dc97bb94f77b7367ee5fddcbfb9ef747f6e697dcbf994f309ee5fdcf79e7f7d9eee97cb3f953f3cdeeafddd2f9e5f75df6793d61c848000020482080000000482080000204820800396f09049729e2460fd585c8f1fdbbffb735f6e67edc97b9cf20df678bdc97b92f34f200000201212121208e5bc6c1cb7800004820800396f09049729e2460bd585c8ebfdb9afb741f6e67ef9ce7901fb399fdc62251d2f8000020804848484868396f09d091b072de00001202000e5bc02448c0fab091d6fb77ff6e4bedccfdb92f739e403ece5fb92f725e6e64f0fccceb96fb72df33b3a6fbe6e75d979a4fd93bbf664fcc07966f299f676fceafbe3f735eed7dccff7105f1ffe743ce57f7197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_144 : wideChunk book at2 at3 0 144 8 0x5c4444491caf8b8888d8912395f729e4e28ee53c4444849c5045caf91395f27147409eac4e280fdcbfb9af72fee83dcbfb99f72ffc447c2dfb9bfe72ffc7aa0000008022020204820b820000208020223b3f090d1713efe00822637c8ae7bb9af7741eee67dcf5fbf110f0b3fdc5d602000480820223a5f04044040404090417040000410004090113ede00822633c8adfbba9f7725eee67dcf57bb92f21fe163dc97b92f35d1017a224a3a224a1b5f7444401f26fbcff7b9fcf3ebf2869fdccaf98bf2d3e56bdf1fb9af76bee67cf879e9fee21de15ffb8c7c4403e08800120208080000020000082008088ecfc24345c4fdf8020898af22b3eeea7ddcd7bb99f73dfefc437c2b7f718088e53d11124f07a3a394f4729e88928e88928e928e53df0c4fb95f2b1ee7bdd4fb9ef735eef7dccfb9efe219e157fb8bd44401e000881202080008008088ecfc00400001044c478020804848b89faf22afeeea7ddcd7b9fff7733ee7bbc85f854f725ee4bcd0ffbc01000001000000034001000108400002401cb789f9f030fe55bc5d4f8b9af13fbe2e67c4f6f8b92f1215ee4bdc97980 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_152 : wideChunk book at2 at3 0 152 4 0x121200000812082012000009212092e53c40000024104001cb784824b94f12323ecc2e484beddffdbe2fb733f6e4bdce7915fb423ee4bdc979c2880012020808880bc1011100f8200048082020204820b8202022210f09041fe2e283bc01044c87915ef7735eee83dddafba0df7e229e177fb8e344940fe8e8e53d1017a2249e1f474729e88833e505fba0af94729ef863fdcaf95df73dee6bdcf7ba0f413e823dcf7f113f0b9fdc67a6503f8000248804800068204e9def041072de000012082000e5bc24125ca78918ef6617240df6f8bedd07db99fbe739e44bed02ff71ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 156 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104)) (appendSafe (wideChunkSafe sound3 g2_112) (wideChunkSafe sound3 g2_120))))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_128) (wideChunkSafe sound3 g2_136)) (appendSafe (wideChunkSafe sound3 g2_144) (wideChunkSafe sound3 g2_152))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 156
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x440dde81b7d1ca7a222486cf70d7e8e53d1ca7a2224bb7f773be8e97d1d3fbb7f0d5e8e9fd11dbfa3a7f755ee9fdd77ca3a7f773be14fdd5783ff741eea7decfb9af7b3eee3decfb99f7b3ee4bc127807f725ee4bd52f29ee53c34f868f729ee97dca7867f77deebbc337ba5f729ee97dca7bc9f7b1ee7bde8fba7f74fe197dd3fbaef74feebbdd8783df75de0f3deafbdaf7d1ef0fdf77b99f7d1e193c10f820f725ee4bd3ae6063f0c5f8e73dd2fe394f739eec3f1e27861fc743f8e73f1ce7ba5fc729ee73dd87e3d1f743f8e87f1cefba7fc74fee73dd87e3d1f755ee77dd0fb9df731eebfdce7bb0f743eebbdce7bb0f743efcfdd77ba1f761ee63dd07ba9f7cbee6bddc7b99f7cbee4bdf2fb92f03fe013df2fb92f71f83c2ff85ef0bbe173dd87bc4f0b7e16bdd77859f761e163dd87bd1f75de15fdd77bd1f0adef47c2af854f75de14fc297bb0f07beebbc26f83bf741eea7dc97b9af771ee67dc97b92f03de00fdc97b92f503cafb95f0a3e143dcafba1f72be13fdcafb9bf72bee6fddefb95f729eebbde3fba1f72bee87dcafb9bf72bee6fdcafb9bf73dee57dca7baef78feeabdcafbcef09dee6fdd57b9bf77beeabdd3fbaef78fee63dd0fbaef737ee87dd87baef09bee6fdcf7ba1f74beebbde3fb98f761eec3dd07ba9f7b9ee6bddc7b99f7b9ee4bc0e781bf7b9ee4bdee7b92f8ab33c25f84af093e123dcc7b93f08fe11bdc9fb94f08bee4fdcc7844f731e10fdcc7bb6f731ee97ddb7b94f731eedbdcc7bb6f731eedbc217ba7f76dee9fc20f840f731e0ffdcc7ba5f731eec3c1f783df731ee63c1e7b98f731e0efdcc7bb0f761ee83dd4fb92f735eee3dccfb92f725e0ebc1cf81af033ee4bdc97bdae3c1bf836f06be0d3df57bb0f067e0cbdd87831f061e0bfdf2fb92f05def23df5782df7d5eff3df57bd4f7f9e0b3df2f82bf7cbefa3dfe7c23f7d5e0abc14f828f04fe09bc12f824f047ee4bc117babf7d5ef53df57bd4f043e083df2f81ff03def97df4781df725efabdea781cf037e06bc0cf818f725e05fc0b7bd9af814f027e04bc08fbd4f78fe043c07f80ef01bef53c067bd4f82befdbc05fbe8f015ef53c04f808f00fe01bc02fbf6f009e00fdf47802f7a9e007c0079e9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x2394f4729e81fbd1ca7a3a5f4729ee5bc3efa394f44729ee53c3e7a07bf44472de8e53dcafb94f73de888928e8881dfc397b95f0d7f2e5bc337be059f72be113dcf7ba0f73deeffdcf7b9af771ee67dcf7b92f05fe03fdc97b92f5a51ca7a394f44729e888928e88e97d1ca7cbd7f4729eeebbd1ca7a394f74be8928e88928e928e53df02c7b95f087ee7bdd4fb9ef771ee7bdf17bd9f733ee7bdc9782df019ee4bdc97a3e8e53d1ca7a2394f444472de8e57d11d3fa394f474be8e53dcafbaef4729e8888e5bdca7bc9fc4729e88edfddbfb95f76ff2e5bdec7be057f72beedbdcf7ba9f73df093dcf7b9af771ee67dcf7b92f7f9e0b3dc97b92f5611ca7a394f44729e8888e5bd1cafa23a7f4729e8e97d1ca7b96f75fe8e53d1d87a22396f4729ee57dca7b9ef44755ee77dcafb9df972def47df1e8fb95f76dee7bdd4fb9ef725ee7bdf17bb8f733ee7bdc9782bf017f05bdc97aca881ebd1ca7a394f44447a1f28e88e53d1ca7a2223a7f9474975fe8e9fddd77a3a7f474fee97e51d251d3fbe3d1f72beedbdd07ba9f7b3ee6bdecfbb8f7b3ef3fdecfb92f055e027e0b7b92f4b9321e7e66675cffe878f9729f61dfe66675dbfebc9f9729f6eabe65dbfba7f7aff6edff5dbf865fd793f2e97debfbc7fb755e157de77841fb77beeabc3b7ba0f753efefdcd7bfbf733efefdc97829f051efefc3afb92f725eb022074f4729ee97e087a394f40e7e8892e7fdc397a394f74fef1fd1ca7a2224bb7f773be8e97d1d3fbaaf75de8e9fd11dbfba7f7afeeabd1d3fca3a7f773be153c277840f741eea7decfb9af7b3eee3decfbb8f7b3ee4bc13f826f725ee4bd78770e3eeeef6e57dcbfb95f72feebbddca7bbbbdb95f72fee57dcbfb9ef7729eef6eabdd57ba7f75df6e87dd77b97f743eebbdcbfb9ef774feebbc387b9bf731ee5fddefb98f0dfee83dd4fbdcf735eee3de7fbdcf725e097c047bdcf725ef73dc97b0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 8 0x11ca7b94f4444947444449474474be8e53d1d2fa394f9793e8e53ddcf7a394f44947494729ef8183dcaf84cf73deea7dcf7b9af73dee4bddc7b99f73dee4bc1c7815f725ee4bd17c729ee9fde3fa394f474be8e53e44dfa394f775de8e53d1ca7b94f412be8892227d1d1ca7a3a5f4729e8e97d1ca7cbc9f4729eee7bd1ca7a24a3a4a394f7c0bfee57c25fb9ef741ee7bdd07b9ef725eee3dccfb9ef725e0dfc0a7b92f725ebca6bc4cfb94f74bee53c4c7b94f12fee53c4b7894f729ee97dca788af111ee53c3ffb94f0f9ee97c3d7879f0e9e1c7c377bc9f74be1a7dcf7863f0bde147c257be3f735ee83dd07bb5f733fdc0dbc09ff72838825bc4af894f4729ee53d12443fa3a07bf474be88e97d1ca7893f125e8928e889281cfdd11d2fa091f729f04fe43c7890f7b1eeebbc47f88ef940d1ee18bc2ef850f093ee83dd4fb92f735eee3dccf88df119ee4bdc97835f025ee4bdc97af58e53d1ca7a3a5f4729f222fd1ca7bbaef4729e88e53d1ca7b94f4494744444947444947494729ef8173dcaf848f73dee83dcf7bbff73dee6bddefc09f73dee4bc1a7811f725ee4bd1f4c88af113e223e443fcccb96f729ee97edcb7cccceb96fd793f2e53c437885fb72df33b3a1e3e5d3fdcebb2f0cffaf27e5d2f884f78ff6187c2df84ff08bf6ef7c41f882f741eeffdc97b9af771ee67dc97b92f067e0cbc40f880f725ee4bd7ac729e8e53d1d3fa394f474be8e53dcafbaef4729e88e53d1111cb7b94f74bee57d1ca7a2224a3a2239ff73fee57c367cb96f77def816bdcafb93f73dee83dcf7ba9f73dee6bddc7b99f73dee4bdd87831f725ee4bd52f70ffeeeef6e57dcafb94f73deeeef6e57dcbfb95f72fee7bddca7baef78feef6ee5fddcbfbaef774ff6e87dd77b97f743eebbdcbfb9ef774beebbde3fb9bf731ee5fddefb98f75fee83dd4fbdcf735eee3dccfbdcf725e0c3c087bdcf725ef73dc97b14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 24 := (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (wideChunkSafe sound2 g1_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 24
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0xbf816f02be053c09fbd4f78fe04bc08f810f01fef53c077bd4f82befdbc06fbe8f019ef53c05f80af013e023c03fbf6f7a9e01bdf47805f009e00fc017ba0f753ee4bdcd7bb8f733ee4bdc97801f001ee4bdc97a9d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe0 : SafeN at0 0 1 := (wideChunkSafe sound1 g0_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound0 : ∀ j t, at0 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1
  · exact safe0 j (Nat.zero_le _) hj t get
  · simp [at0,widePageBank,hj] at get
end BudgetB10U2
namespace BudgetB9U3
open SixInputPrefix SixInputCompact MorningSuffix
def shortCode (s : Nat) : Nat := if s % 16 = 15 then (s >>> 4) % 512 else 189 + s % 16
def shortTail (s : Nat) : Nat := if s % 16 = 15 then s >>> 13 else s >>> 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 189 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-189]?.getD 0) && wideEdges book next width ts tail
theorem wideEdges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : wideEdges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [wideEdges] at ok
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
def wideRowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && wideEdges book next width (Fused.children s) data
theorem wideRowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : wideRowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact wideEdges_sound past steps t mem r
def wideChunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      wideRowOK book next width s (bits % (2^n)) && wideChunk book bank next width (start+1) len (bits >>> n)
theorem wideChunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : wideChunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [wideChunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [wideChunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ wideRowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
def wideExtras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 64-1]?.getD 0 :: wideExtras dictionary k (v/64)
def wideDecodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0xb,0x7,0x13,0x23,0x43,0x83,0x1b,0xf,0x33,0x2b,0x17,0x103,0x53,0x203,0x659440,0x1164920,0x143,0x2a88200,0x4b,0x2a48200,0xa3,0x2f,0x47,0x5b,0x63,0x283,0x27,0x93,0x69a480,0x1f,0x1470c20,0x100248,0x3b,0x113,0x8b,0x965140,0x73,0x40010c,0x11b,0x2e9a480,0x87,0x100288,0x4f,0x920c70,0x9a6180,0x1141458,0x2a68a20,0x10b,0x1141470,0xb3,0xc1,0x107,0x10f,0x153,0x2eb0c20,0x60c100,0x145860c,0x2eb0400,0x85,0x213,0x14b,0x1441164,0x20b,0x2e70400,0x3a68a20,0x37,0x57,0x147,0xa20c70,0x2a8820c,0x403,0x2a4820c,0x223,0x123,0xa7,0x2e5860c,0x2e9860c,0x920cb0,0x207,0x28aaa0,0xcb2480,0xab,0x163,0x15,0x10c248,0xc71440,0xd,0x109,0x133,0x15b,0x25,0x89,0x10c288,0xa20cb0,0xaf,0xbb,0xc3,0x117,0x45,0x49,0x97,0x9b,0x127,0x12b,0x183,0x1a3,0x6b,0xb7,0x303,0x40020c,0x114ea68,0x29,0x91,0xd3,0x105,0x111,0xa209a4,0x8f,0xe3,0x233,0x293,0x2a3,0x92ea88,0x9a2180,0x1142a68,0x2a0c100,0x5f,0x67,0x9f,0xc7,0xdb,0x121,0x137,0x13b,0x173,0x193,0x1b3,0x243]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xffff,0xffff0000,0xffffffff,0xffff0000ffff,0x55005555555555,0xcc00cccccccccc,0xff00ff00ff00ff,0xff00ffffffffff,0x505050505050505,0xf0f0f0f0f0f0f0f,0x1111111111111111,0x1111111155555555,0x3232323232323232,0x3333333333333333,0x33333333ffffffff,0x4444444444444444,0x5500550055005500,0x5555555500000000,0x5555555555555555,0xaaaaaaaaffffffff,0xaaffaaffaaffaaff,0xbbbbbbbbbbbbbbbb,0xcccccccc00000000,0xcdcdcdcdcdcdcdcd,0xeeeeeeeeaaaaaaaa,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xff00ff0000000000,0xff33ff3333333333,0xffaaffaaaaaaaaaa,0xffffffff0000ffff,0xffffffffffff0000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 15 14 #[0x20bf73fd7ff6fbdaff0ff837e12f87fe1f78aee3bf8ef64ff93fa]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 78 20 #[0x813be713fe5d3fe012fe011fe6d3ea693fa010fe4cefd4cef5813ba713fa5d3fa4d2fa4d1fa4d0fa,0x80ebe70efe5cef66ceee68ef6016fe383fd387fd38aed80eb670ef66cee658ef6383f5387f500efd,0x807be707de6c7ee687fe015fe1c3fd8079e5c7de6c7ce687de547de80aae70aee5caee68aee283ed,0x8033e7037e5c37e002be6c3ee683fe014fe0c23e6c36e6837e5037e704be5c4be01fbe6c4ae684be,0x1be81c3f01eff008fe8173f019ff00ffe81baf71bef6d7ef009ee81abf71aff00bfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 169 26 #[0x113bf4040ef50002ff604ceb57133bd4048ef50113bd4038bf581c4ce804c8f98174ce804cff981348ea04d0ba71343e80593f9,0x194fe804cffd02048fa06d3aa71b4fa9b5d3ea81a4ee9c693fa02042f80710fe01b43a80016fd8133af5c4cefd5d33bd4048efd,0x58e0fd4050ef500f3bd60387b56ce1f956387f50153bd4080ebd01c3bf405cef501b3bb4068ef581c4cf80793fa01323f605d33e,0x68e2b94058aed81c38d8078ef601d3bd80388f581b3a99c6cee600e37980389e58163ad9c58ef66d63b8a03833500e0ad5b383e5,0x163bd603833d70e0df40382bd6ce0fb5a383f50160ff4050efd0003ff60387bd6ce1fb5a387f50161ff4054efd80e2ab5c38aed,0x81c38f8078efe00077f80388fd81738d8064ef681b3ab9c6ceee6d73b98000dee00e27b6068eb671a3bd80816be01c5bf806d6ea,0x81b1e39b5c7ce81a1e7a070a2e01e2bb80288ed81728b8064aee00f2bb6068aae71a2bb802caed80a0cb5c2836d68a0fb4050aed,0x1f6eb9c684be01f6afa07071e01e1f7a06c7ae71b1f3a0687be71a1f7802c7fd8070cf5b1c3ed6870ff40008fd8171c780647de,0x81b0cb9c6c36e6d70db806c2ae0090fb606833e71a0df80682be00b0ff408143e6c308b9a0c23e01e12f80644be71b12b9b5c4ae,0x1b06ba071b2f01b23ba06d72f01b3fb80809ae01c27b805c9ee00063b80681be81c68fc0688fe0202ef8070bfe01e0df806437e,0x7013e02078fc0005fe02020f80006fe01704f808193f00033f8080f3e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 189 32 #[0x80bbd00070bfd81c4ce3501e4cef101d4cef502048e3502038bb501c38bf50204c8390004c5f90204cf390004ccf981c4d03a013408f9020593b901c593f9,0x1a4c8f90207103e000790fa000408fd0206d0aa01c6d0ea000816bd000716fd0006d6e981c4ce3d01e4cef98174ce350194cef102048e3d02040eb501c40ef5,0x206cead01c6ceed01b5cee502068eb501c68ef50207933a0204c83d000005fd0206533a0204cf3d00000cfd81c6d32a01b4c8e981b5d32a01b4cfe981c6933a,0x1b382a500e343e581638335016382b56d6383e102050e350203ce3501b3cee581b387a500e347e5816387b56d6387e102070e3d00078efd0205ce3500064ef5,0x1d6cee601b388e502038da601c38de600060ee5020389a501c389e581c58e3601e58ef2000756f6016388f581b58ea271b58ee200058de2016389e181b38325,0x81a387b5020587bd01b587e981c38a2d01e38aed00074aed81a38aa571a38ae502058aad01c58aed02078e36000385f502074e36000386f50203883581c6ce26,0x1c58ef501b58ee181b3832d71b3836d01b382ad000343ed81a3833501a382b50205833d01c5837d000582bd01b583e902050e3d00080f3d0006cfed81b387ad,0x81b5ce2600080dae00070dee00038de5020389ad01c389ed017389e581c68e3601a388f50207163e000796fa000588fd0206d6aa01c6d6ea000589e902058eb5,0x1a288ed0202caad01c2caed81a2832d71a2836d02050a2d02078e3e000385fd00081d3e00074ef50203883d02064e3600038cf581c6ce2e00075bee01b388ed,0x202c7bd81b1c32d81a1c33d0008083d0006c8ed000688fd0206471e81b5c70e02078a2e000285ed0202882d000286ed02064a2e00030aed0203ca2d81c68a2e,0x3c9ed000818ae000718ee01c6813e0206883e02070b3e0002c8fd0202432d01c2436d000603ed0202c33d01c2c37d0002c2bd0207871e81c6c70e81c6871e,0x7813e0008053e0008063e0006413e00080c3e01c6c12e0206c82e0006c6ee01b5c12e0206cf2e0207092e000248ed0205c92e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 115 38 #[0x1e5be400206d6a900071b5ba4081e4ce3902065338c4081c40e350007903bc4002070b3d02079338c4081d4ce3502070e2cd400204c53900081330e408134083900001017e4081c59339,0x2038d1e9606d6387a100058d1f84002078e3d00081938d4081c6ce2d0206d73894081c68e3500002014f4000080c3d0206d320a4081b4cf2902069320e400204083d02071b40a800207163d,0x74e27940000586f502058e20d6071b58e2201b58e2384002058da200071637880000616e102058e26840716389e102038d0c94000e342a581b58e0c8406d6382a100058d0f84081b3ce25,0x2078e28b4000e285ec00081d28b6071a38a2502071628b4001e58ae900080e14d400203863502075b3898001b386e50206ce2094081c38d2600038d2394002060ea50007183b94081c38925,0x6d623a40020589a900071627a4081c58e350007963bc40000756f50206d63a84071b58ee1000016378400203432d00070d0db4081b5832901c6d60da4001b582a900081b3cb4081b587a9,0x80e30d4002075b2e00075b3b94081b3882d00081c34b80000348ed00080e3694001c38de502070e24b40000749ed00038923b008173892502068e20d40000585f900081620f4081c6d62a,0x80f24b400207182e00001823b400202c83d0008180cb4001c6036d00081b20b400206883d00080a14b400202862d00080c28b4081a2882d02070b28b4000b288ec00080e14f4002074e35,0x206c62e00080920b40000246ed]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 32 38 #[0x206ce1894080e3482502071838940018388e402074e2494000e246e481b58e2084081c58d2200058d23840020616a10007185b8607163892102058d0c840016342a102058d1e84081c6d629,0x80918b400206082d0202ca20b0081d6ce2500080d20b4081c38d2500081d24b4080e2482c0206d620a4081c5892900058923a2071b58e210008163684001c58de102038a14b00016285e8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 7 32 #[0x8162482881c58d218183882480e246248163482181c61621018588e0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 := widePageBank dict 4 1 32 #[0x81858820]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at9 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound9 : ∀ i t, at9 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g8_0 : wideChunk book at8 at9 0 0 1 0x89f80d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe8 : SafeN at8 0 1 := (wideChunkSafe sound9 g8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ j t, at8 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1
  · exact safe8 j (Nat.zero_le _) hj t get
  · simp [at8,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 7 0x7c43c08c43c06c4fc01e06a21e037c027804f907811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 7 := (wideChunkSafe sound8 g7_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 7
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x2f3200781b803e640007fe4000f0352cf01b9a1998168cc056679010801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0x113f01f81abc009e05fe04f0253e31e00f0432cf01f81afe5be04ef00d10f6e7b33c05ed0f00f84e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 8 0x227e06f035f037812de00f96f8218bf8817c0f405f2202f7ca3fe063dfc067bf80c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_24 : wideChunk book at6 at7 0 24 8 0x1f806887813c0d45fc06e2fe0380062fe05f103d0029e03f037821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 32 := (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8)) (appendSafe (wideChunkSafe sound7 g6_16) (wideChunkSafe sound7 g6_24)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 32
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x1111111110101063117af93bfe41e0d241e20056102102337bf8033840410cd00137bfbdfc00efbf881088809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x77f90814c01e866606e000cfcc8840a444849dfe009a222222022220b6eff177fc23c41877f9010001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x21021022320110650808211900882e88c8880888de9efcf20911192111a10902e8a27e04fd3c1efe0087d3de9ef4f687c23c01e1362eff1007823 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x333cc03e008733cc003e087eccf15211325555555509d11212177f82688888880a02590bf3c5a1e200f071114101403b8ff8812 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 8 0x604f33313304f3ce31e407222a2200fc1191101e688802f0464405f11501191007e880e3404644017a02bccc07ee6f113133401791a9999869888020a01d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : wideChunk book at5 at6 0 40 8 0xbf008c782bc157bfc63c0ccf880c8bf8823db9eccf04f813e11e00f0d93e8007f3304b023c88db9e603f00fb33cda1e606f0eb1e51ff737b73d99e07f677817c33c406f02f919191919192aaa9b3068 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 8 0x317f6e783fe73e0bf7afbf3c2e7f8c63c15e09a02000779027c441c45fc11e2dcf66783be55ed0f06f86cef403f81833c1760df433312033037840df3202f833c154000bf1027888034 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_56 : wideChunk book at5 at6 0 56 8 0x30177f9047c1447c21e05b000000483c4418483c408f7f8010eff008781d80900113dfc4441b42024040ff327bf888848 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_64 : wideChunk book at5 at6 0 64 8 0x1104fc25e46464646464aaaa17222a221021a322037c43c009445444246224406711001ba2212311202688c90c88481366798014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_72 : wideChunk book at5 at6 0 72 8 0x2fe80718f0af82fc2de86446606f310796f32202f857c17c5dfeeff10a7830eff21029dfe2f7f03b853ccc4dccc27e0e29e64f7f109782f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_80 : wideChunk book at5 at6 0 80 8 0xc033e00df0b79063c2167c8808e3c19e0af0af83080504500d000fbf843c0cdfdefe206ae0f66785fc2de14f7a784f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_88 : wideChunk book at5 at6 0 88 8 0x10100224111053c1efcf667867c39f08f09bcf137bf81ec037e00ff0bf9063c214b3c5c1eccf0df86bda1ed0f0bfbf40302b86bcccccc27e26e0f35e6f7f097882b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 8 0xc48c48c88c04c23e0fe1212228878019037c0808c8800cc17710f0ef81c883be04fbf40f02d81803dfc023e0c20002e02001cf277f843 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_104 : wideChunk book at5 at6 0 104 8 0x19a1998a180982e80fbafc3ded0f06fb43c277bd25be0cf04f443c03be08222a202222202b880588c88808c9f9e40de289f813 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_112 : wideChunk book at5 at6 0 112 3 0x1cccf0ff83fdf9efcf08b9a1998187bc3fe006618f0abff305781a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 115 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_32) (wideChunkSafe sound6 g5_40)) (appendSafe (wideChunkSafe sound6 g5_48) (wideChunkSafe sound6 g5_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_64) (wideChunkSafe sound6 g5_72)) (appendSafe (wideChunkSafe sound6 g5_80) (wideChunkSafe sound6 g5_88))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_104)) (wideChunkSafe sound6 g5_112))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 115
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x1800000809a00001880998018a08a0005e44fcf0302780b28809e2020242024606c001f000c9800000809a0000080980019fe504500a44d4603f014b100fc84404044050c0d810002fc079f5e02f687b8bda1e00f0b77928023dbc03e000f208803d4451d44505285108901103678a0998898828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x100411ea8028e028808c04202881a23c50cc00012444444444044440fe234206f1117af88d08038bc0be22ba207f1111111111a1101101010c5bc444445ebe4e2f8a784ad088888088888d08088b4fc442445dc1405a7e25e00817d10051c051011845110305f1438a780802c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x33077837cd0d0d0d0d0d0d0eceeeed1a3e8d1f4968fb6bd1264644c419e4fcf1847918c13c15e2400f0479084cf31121121204f803d8888888888888bd7c4684044417e2342420aa225e20bf11110111111116bf880880886f8448044880449a7ea47002a4342006a445822e0882bd056850451211e228e88808221e6bc504c13e22f6f84f884b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x27e0a484314f05d77f8047c7999e12f68782bda1e10f0ebdfe4d9fe00fb33e75e09f07f862979283d3c11ede80010f08fa21981a3d3d1e9ef4f7a7a343d211e80ef12d1f3227a7bd3de9ef4f677c27c1be1c208843d4451d04505285101de44481c61e28266220ff106f843 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x808021080217136fc9a1e403f505f9343c43600406800406a04614f24824355231330a330b790a0882de42202022028406c04002219e200008f97136fc82be4d0f847bd7c9a1e21620af889990091e0111011111c03d3dede04424624220423e36df9b43d5ebe614f368787b8829e4222404780408444700842441ce1cdbf09fb43e09f04f687857 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x2089006bc5433e2840922240828d7f44687820b5fd09101de3075e208246264f6f16778837c2e4433e2200222d7f111116bfa0880a07482218f157144111146bfa21012069c78a188cbfc417400404000009dfe5c404f26df9343c19e07f26878a0c0080d0c0080c0c08c2be49048613f09793f3ccc28cc2fe42fe20bf8808090809101b010008863 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0x20200ccf1000106bf80881007fc043de0202237feccf1b311431bbbbbbb0ef85b25dddd883ccf040000f780835f7b33c6cc450ec6eeec2daec3bf69777620e202220e04c2020e01cf0107e7888386bc0984431e410f16dcf311211212107f83eb8888880088b8888088b88867c1804437e0ee0a26e21bf11110111111116bf8800a067 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x10035fd9fe00004040a24f020251179033fc9449c4412fb9bc45050511449e6968821f0464444441374016c01415815447ea4a0e6aaa1a228002b02a88bd494d42444411fb9bc44450511445e69608c8821f44444413771111771101111a11101111169f83080b8288ed088888d35fc084444184044441e12212402e0a26e220f1100010067f8808048a00a06b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0xeff21737b73dc5eccf757827c1fe1bfbfc5efee6f6e78bbd99eeaf7b7b8bc3c5be0a002bf401440778b3ccc4dccc55e8dcf411f87bd99e827f4847a03bc53d9e64f7f114fb9bdb9eccf15f89be13e0df11710abc53e46464646464aaaa21f737b47db9e1df667b47d9ded1f1478decc4fe26f343434343434343bbbb4b468fa3a347d1a3e2bf3fc000008099fed8f000020267f82897c0809447e40d3f201078cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x37f137bfb9bdb9e36f6678bfdebef6f0f5af88800008133fc4080067e05222bf01411138d3cccccc55e26e8dcf412f87fd99e92af4687a0cbc55e9e6f7f14f8b9bdb9eccf19fcabd9de31f10f98cbc63e6868686868686877697768d1f474894468fb47c51e32240008080061e0012412400040404827f07729413587800000004900010bfc84284de2201e22eff77f88b3db9eccf16fbabc15ee2f08788b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0x2000efd40119000ccd110981103277e0806003af3006f11111101077f8373c073e12bf0757881fc39ed0f143cf880808900810130b8bc440431c0005c04006fe4eff26e790e3ca73e4eaf037b8bc1f9e2ca21c788080890090dbcc049c5de02221e700000101340000140133000d7ca00a0085be40e6142a6202237f1a78b3c1b9e0ccf01af80c3c5ebe1af6878a7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0x199e08020020a333c1000081e020d607b33c6cc450ec6eeeeecadad08aeeec4040040004c470004c43ff2021ef800f3c801cc77e044c42cbff0030003011d790fbc267be0000000c0006004c00114f110d700079e0ac0880064480e6888183cf04008a79882f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x2802d802a82c82a913cccd54942943840444271e043f106f1401416415485e666a4a14222113c87e222a2288a42f34b442464422444412d100011120111069fa814890b4fc4540428d447e00000202680000202600067f91107ca00d49a8c2852c441f21112023c02042380221220d799e04800640ebf0012079105a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0x133c504c4497e4af124784ecc93e48f343434343434343b3bbbb46bfb47db5e88d1f68f91fd069500325b0032550567faa91bc9419feaa4cff0355227a9a9907c64c0c4045d3e045f0021f9050c91400c94159feaacef25067fa929aa90bd4d44b444237917c5445051159de69688408868c888825a802d802802b3fd54c94980d55434450000567faa99111aa84c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x29f828200a0278bbfc4a1ee0f667947c77e4cf687803c3f77f90ce3dc1e52f6678ebc97f3af0df47c14009fe82ef01408b943d0ccc0dc011c1e844f207b33d09de849f47a78a2a1e644243f707b33c9fe4df247bd3c3b664ef26f9a1a1a1a1a1a1a1dddda5a4422347da3e28f468fa50c88224cf1147441114714424fa12069 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 8 0x1114101406e78333c0a9e220f17afab43c41e5bf43333012374707a11bdd7eccf42cfa343d1a1e29adf9c63c48bee0f66796bcb1ecef67787bccb3e58f3434343434343434bbbbb4468fb47c8fe88d7f68fb6bc69400322bf82953c10c92000c9025091065e6884ef01438416f5fc0900c0ccade6031f26f9157c35d4f022000090000202106bfa08a06cc7fc623eccf29f8f3c0bf04f68786d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_128 : wideChunk book at4 at5 0 128 8 0x11111711111112f7c7fc1c1e0fcf066780f7c0c1efcf8278bac1e2202202e202e222005df225786d800808c00988e00800098b9e47006053f231c781947c088986144444440501b9e12bf0757817fc417ead0f1177fc0440404404080985045042fc84bde25bf1287b83d99e5cf2bfc23c3cdef0374fb83dedeccf2b7977e13e1bae781281816bd006de24ff422af86b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_136 : wideChunk book at4 at5 0 136 8 0xc9e4a06130f431783d84063f542046203020444443820d18fc10c88c8c5e0d2912d912a29329c119aaaa85790888101990000967f91900014010101357c1148288101afe27e224242eff707987d99e3ff067867c3e0606400252f201f784d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 8 0x11000111011ba3cccfe6edf1ffbabcda1e4d0f12b999fc48080c480c888c04ce087de1c282223232386af91419191c4a193cc98ccde48528527062d6233789010091014c3c008c88983440404004046e8f376f9997d5d5e6d0f268788ccccbe60040400406444006670419e822232386af9911191c119229c35fcc990a50a4e0c545d1eedf32798fc79ed0f68785c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_152 : wideChunk book at4 at5 0 152 8 0xdbf04102000518191a182181994999919919999999a7c3fc00640468f04f800000809a0000188099801888d3e500668f27e781850b288d3e226440247804440447004f6f022101a3c14908629e0c22222222241c2edf16df8cafc5b7e4d0f105111120e175f8b33c599e2dbf3687872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_160 : wideChunk book at4 at5 0 160 8 0xcc4dafe846684822624344266af30030f9110d7e6af1515114456779a5a02222222208aa40b640aaa4b046040aaaa4a4c19e222440066045205525823020555220a51100911011f1b6fcddbeccf95f9b6fc9a1e2322320122203e36679bafd99eccf36df9343c465cccf76fb6fd99edbf687854 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_168 : wideChunk book at4 at5 0 168 8 0x199bfcc00c80d1abe4646628660267061f3377a219899a407d0d7eebf75fa343d065e8d0f135bbcc8d5f01f7ef9b7d9de31f67786ebb9d1f12f88ff343c214513fe667993cd9e53f09fb43c32c4bdb7e6cf31f817e09ed0f0b7b3c149261e4062f07bb57cd0d0d0d1abf1df43434346af9a357d514d7e8d5f3499446afa20de = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_176 : wideChunk book at4 at5 0 176 8 0x11111901111f1f1c07dc1edcf3e268787a88c88808c8e5e47c6ccf338f973c6be615f268789de5e0d9fe6679c3c6def6f7b7861cd4cc8cd39203f6dcf4e4e368786988c90c8848f8d99e66ff51079853cda1e20e223202377889c07cdd7e671f2bf8c3cda1e4d0f13d99c7c450cc04d1abe4666066df3879001999c1957c53e6684422901f475fa953d0dfe8d0f3687884 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_184 : wideChunk book at4 at5 0 184 5 0x20022222223e3e3747b83db9e7c4d0f0f50810811190089f1b6fcccfe61f1cf9813c9a1e26202000072f089f9171333c8cde438f7e7bf3c1f9e286225200223e37479f5b73cf89a1e1b6101042320113e36df9997d4bfe603f268788b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 189 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_128) (wideChunkSafe sound5 g4_136)) (appendSafe (wideChunkSafe sound5 g4_144) (wideChunkSafe sound5 g4_152))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_160) (wideChunkSafe sound5 g4_168)) (appendSafe (wideChunkSafe sound5 g4_176) (wideChunkSafe sound5 g4_184)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 189
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x5c44444044445c0445c68418045c18007e0dccfaf603fb343e09ee2f687b43c7ce603f803b80048140133038000010134353c1c0001880998018a089a1bbe0e02f227b783981bc289ce8444440444446840445a7e234124a40c53d2faf9687b7fdc5f205f687b43c7ae602f83000003b9013300000010134353c1c000080981c019fe5044d0ddf075226a302785124c00000440000404c001850440a44c11d0faf8687c13dc5ed1f687cb93c7340101faa82b080a2200a3a0af2b93dd7efaf5687ab8bd5a1ea01f1a7f820999808b67f9f5e02f677b8bd9de00f1131003e00f454545a47545454545a475454dddad7d45566fad337dfdeaeacdf566fae62ab37d9feacdf66f952 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x10890100890100893c3c008e00449e1fa4047003a43404cff003d226227678f28811f087a2a2a2d23aa2a2a2a2d23aa2a2eed6beeaab37d9bf09f5a5766fb4bd59beaacdf66fab3fd9beaad3f69f971880ff077a2a2a2a2b23aa2a2a2a2b23aa6eaeab6baab37d559beaccdf6efab3fd71a7eaacff69fab37d9be55ed3f11117171a1701106f8888b8bb4fda5e34e5f0578b80b4fc445c5c685c045c5a7ed3f7af8d34fdfde2d3f067f8833fd5c5ea09f169f9b78837c44445c468444445a7e222222220222d7f1171106788d08b5fc017e222f5f11a100717823c49d46a815e342222e2e122222222342f4d2f0111111a17011169f8d0b8488bb82830b4fc88c68444444685c04444444685c04445c5c24445e1e342e1222ee1a0c6def1d71013e08f45454545647545454545647545ddd56d75566fab37d5599beddf569fab4fd59beacdf66f942 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x8021ef540561014440df80a38a222f2b93dd7eccf5687a847d5a1ea19f1d1ef041330ef8086bc5b3fcccf0e7b3bc21ecef0c78a2cc37e1af343434343434343b3bbbb468fa347d191a3ef4f7a7b37de9ef4f7a7b37d9decdf84fb37c2fe52e2067c31e8a8a8b48ea8a8a8a8b48ea8a9bbb5aebaaacdf5a66fbfbd5d559becdf0bfae62e2b37c9c5110020320b78d853c40159fe5612f0325c1100203211569f82ac23c9714d5abe4a2d3f55827aa847d45a7e6b8aa01f5507f9ae19cb78811289a0a0057c90dede309f231817843c4801e0ef217110a78888881088b4fc4444444444445a7e222f5f11a101171109f88d08b4fc84154487c412f211069f801137fc0448099fe40224040224d3f52023801521a0169f801a913116118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x27f011001111010094214004286f97136fc99de404f509f933bc666626f31100203000203468f90010192811887c9208d1abe46aa4626786146625f32621f800000880000809800308b080d49809de3a199f0d0f09782bda3ed0f97278f2900020200127800108bc0b00008081024999037e19d8e4f75fb6ff1a1f08f7afe343c8949e00440001200000c46400001af26cf97136fc847e4cef84fbd7c99de39a2117900010149021014902101c37cf8db7e6cef57af9887cd9de34608883c55c554444125111109795c9eebf6dfab43d609eb04f56878d783c50c40c1b3fcdbf0ffb3be05f02f677885 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x33f00107100107000067f888088838130800488380490cbc09841ede220e2ef0261115f9063c9645dc63e2e222220c0e22222e2eed2f1100111717110117177697888b7c18068461e0ee0a47a20bfc5de8a8a2df46bfaa2b37d2551515a7e8d7f545c49d4d787ebc3d775bdfaecf566fab4fd9bf07f566fb37d9deacff566fb4fe0feacdf5c566fb37c2fe7d620b3c57e8a8ae8ea8a8a8a8ae8ea8a8a9ae8ebbbaaead3f66fc1fd559beacdf55c67fae2b37c984220242202462042af0360210212781b01083c3de07c6dbf314f9b43c2de0df1f7578880888880308000001077c9b3e5c406f26df933bc2be0cf26778dacc53e228006c4900602004068d1f23002030302311f92411a357c8c3fe1cf27b7919e185198a3cc98a16220262202a624622f0492355212213f81b127236fd1a1f614f41378dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0xaaa3df73788880b97c1585454016c79e800ba0ac0aa3bf5555265073555551e91771d78b8888d50d0b83088888d53ffc5c440444685c4404685c45a7e0c20cff17052231aa1cf8d088888348493888888834b53c5c084444185c044471e0d2ddf17092067f8b8291ec0e0000404c0e0ccccf070000620626076697838383831403000dfca00981c86be4c0e4c1449f7f06678380001013b3c1afe0e0e0000404cff06bf83b3c1c1c1d9e4def0767e8dbc09d9e0d3f2d1a7933fc1e1e4ecf078798bd7d99e201a82200a8221ac1ac3bba1ac1ba34fd55d26d073d5ddd1a917111117171101111117171101111aa1a170611a1711787830960b868e2cff0000707202607019f80003b7fc63e0e40cff260767fb4bc001c1c80981c1c1d9fed2f2517f936377c1d5a7ea2cf5c50cf991 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0xcc9be4cf3434343434343434bbbbb4468fb47c85e88d7f68fb6bc7dee6f66fb73c6deccf66fcabd9becef66f92fcb74c92bc93f2cff966fce4b3fe59ff39392cff767b7bdd9f8ecfc66f907d9fed2f697e43bd9be4aa08923c451d104451c51089e848adcf51ef8d7d99eaeaf508fab8bd433e3a6478a098891fc8de243f737b73d99e45f757843dc5e18f16d9913c87e6868686868686876777768d7f68fb6bd11a3ed1f217a0efdcdecdf6e78d3d99ecdf20fb37e13ecdf0bf96ecd4f666968686a7bbbd9a5a1a1a9ed2dff207c387da19b1e3df861d7c48e7c7b666696866697b53d9a5a1a1a5bfe3ff870fb43363c79f0dff868f8d4cff067fb3fc81e0e6f07070707067f9397c19fe000000404cff6c78ffc1afe0000404cff0787a8fbc099fe0d3f251df933fc1a7e4cff01c79c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x110b3e58f45646545454545646545454d6465ddd5456afe2e2b37d9a5ead5f566faab37d59bea4c2215fcade8a8b28ca8a8a8a8b28ca8a9bbb3acbaa8ad5f6afab57d59beaacdf566fc377d6559beacdf28d711111011111061117112af8014fc44a1e0c2048f66e7b333d8a3eceaf06fb8bc67ed0f23b12af8888888888d00880811fc1cde0dcf02a78333c1d5e20cf197b3bc71d3f1101101710171110027f911bc9cde4dcf22979333c9d5e0bf71783dbc76e628f803b80003103133038000010134353c1c0000a00998009de5004d0ddf07222f933fc1cf0289cdafe2222202250f111116bf80b5fc44440509be20844f67fb73d9fe40f1bfb33d9fe4af69fbd7c5fed0f29f128788888888b5fc4044684409fe4cf21f839bc1b9e0ccf02778127c5ebe2ef67790a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x6631783000003b9013300000010134353c1c000080981c019fe4461f2686ef839a9351e05124840080808999e204c04404c404cff1102602612238026002630791c010017fc89801ccbde4044c44c50f07b33c400cb504400c9534435d9e1aecf1d3d83796b7bf435d9fbafdf2d5d0767ee93b3f41e1e7ba5df5dd36f7e9b7bcc05ff6678806a08802a0886b00b8eee806bb3f7554cb49941cf577746adef6678806a08802a08ee86c86b0ee86c86e977d54ccf77749b429746ec40004440004441e1e44400522220f0f20d0291226f780b8e8133fc428f476d844c4c64704c6445cf2266c7babc98cb0e09b1bbe644c4c64704c64acff52cf9c133fd9a5ead5f52bfa933fcf21bbe7060a22e791013011013111160010001311c0013114196fc8e008b5e6052058f200732b781131123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x110e1e6ff4545747545454545747545454d7d75ddd5766fb4bd5d559becdf377ab37d5719be4a26c79111313191c131b63e0de444c4c64704c6d8f226266c7b53cecdbe70d1f70f93195b7fecd3e6d8f86a7935b47eccfe6463f3836c7c18bce244254004060004c470060243404c4342e9f21a0274f8080131b3c8e00233e44c0666f0222624f1111313191c13133fdb1e444c4c64704c644c4cd8f6a79d9afce1a3ee1f2632b6ffd9a3ce09b1f6d1fb32f9d9c1b63cbdd5536f9b3c4442dd3e02d3f153172f92e00192d9afd000c9754159feaa6af2555067faa933fd419be6aa64f5553c5330f984aaa69f8cf88885b00b8a8a802d9a3d001740159feaaaa64a4ca0e6aaaaa3aeaa99fccde2236202e5f05615005b32fa002ea82c82a993d54ccd555499429547e63f011069f911001488891363c004448004441a7e40a052242d3f017150267f8851a910 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x113ff8880088b5fc44445afe8220280e9f06e78333c0f3e238f17afab3bc75e67ef3ef9a1a1a1a1a1a1a1dda5dda347d1a3e92d7f44868fb6bcd5ee9f66fb83dfbeccf66f9f3d9becef66fb3bcb6c43df9ebd14f3e92a8acdf485454567fa4aa2b57d21535d9faecf5dd837eb7bd7559becff877ab37d7159becdf25fab57d59becdf38fab3fda7eacdf6afbbbd59be82a089e3c55c51044451afe884048b11f534f97fd99ea59f504fac13d5a1e3a7c78a188cbfc633f11f6679dfcb1e08f817b3bc4c4113b7a88a3a08a0a50a21cfc88915c1ea67f2f7b33d4afea70f5687a807c78f6f14133113af89cbccdee0f6679d3cade6ff677803c56e673f3979a1a1a1a1a1a1a1d9dddda347d1a3e92d1f6d7a24c993dd3ecdf707977d99ecdf38fb37cddecdf7a7964 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x1101110702610107044f80821fc441d05e04c2278f23b79383c999e485f22e785be09e45227cc448448484ebee9f707a23d99e5bf0af88f8a1fc4444445c445c4448444503f2ff074f8383c1ede0ccf02d7821bdedf02f1f91217c4409808809880400808db1e0004c470040004c80f238023c003bf9194bc01cce9ea044cff22628b71111100111711101117113ff83008a13c1dc159b9ecccf6757d0e7c29ee2f6ffb43c89c509e2222022222222d7f1001409bf8373c199e0eaf041f884fd59de37a089020bc54ffe2840922240828d7f443f7820b5fd0910e7eae0f536f983d99ea7bf584791f82f10412313240f89f7c4e5e6cf707b33d01e7af84f8ad = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x1144247ca088998c8e20c88888c8e1abee1f2632223238263245386bf9932357ca50a4e21bbe704d200243c15815000d01c89115d1ea8cf75fbb7d51dea59f5687ab43c6c4878201198a2fdd1eedf47fa37cb1ecef677890888ef46fa2a2a2c232a2a2a2a2c232a6eaeac6b2a2b57d9feab8cff5566fab37d9beaacdf566fb57dddeb055e1c3f190d5f86afc357dc3f33fc86afc357e1abee1f88efa33dabf0d4f6afb87e23bf927f6afe22bdabed5f2b541141543fbc88c8c8dabe4c45064646d5f262c2a369f9ba7cdafe4d4daf26a445f9931c121499499942aaa8cf45f895c10d588a88912db3bd0897514994e1498cd555555546d4ca2bc240030a30b0d8800000a31c3e0c464000500c40404d5f064520a2809406bf90c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x888889d0888a63c4468c68468c4684c80e7a599ed7f75fb33d99ed7f6dfbafda1e41e298f1111111a1111a111320667870bf7c599e2ccf16df9b3bc6444445c4444446844844438199e2edf16df8b33c5b7eebf6878c4c000404000c40401204497f207348790398543a3e1dbf095f2e7babda1ed0f6687909892fe004000004600e444046e9f37479a5bcddbe5bf7579b3bc99de36e2884af9155161194191c49511119191c357dc3e4c450646471288ff32634a793214a357ca4e21bbe7052640008080002408081148288d27e41480d7fc747e3b7db1eeafc48fb43da1f2d0f20d124fc800880000810c01c808e15e6e8f376f9a4bd5d5e6cef26778d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x283c0440449b3fcccf76fb6fd99edbf6778879ff6df8906a08902a08ee8e90d06b6e96c12a98106eeeaea936930d5a0988888c8e098e1abe4c5258506cff283886ef9411419a7bce098c913be704c7047052652707109cf29199a7bccdb3e02d7f114113316bf91e00191a3cfc8c10c0cca48dbde66464664646666678669bf26b3bed9f1211579f9006990102a6bc37e64e7803b80048103133038000010134353c1c00018809980188937e4d0ddf0734d793dbc1cf0289cc444449c445c45c4531e0222402299f206006ea76fd333e999edbf7d7cb43c7ac533e22222222234222242240ccf0e176f8b6fc599e2dbf26778cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x80520000040400040408125298cefceeec80fb83db9f9c2de012217773a3e25f11fe67785b8a08888824a2002b3bd7bb95d1eb12f588faf095809800182408945e0ee00c44a1f20350790390474333e1dbeccf667b6fdf5ecd0f211128bc048444868040488808db3e7c6dbf376fb33d99e6dbf26778d284808943e2644052426424440440447c69ef375f983c6fe6ebf1991287cc8c044a884868c448048880db3e7c6ccf37efb33d99e6dbf26778e6a0f0401201e4efbafd3fe5ff75f86d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0xaaaa5f527888d88a90d02b102da8fd0817554960954c08155555549949875684444469afe0422220c202238020581826b3d2ccf945798fc75f2d0f68fb93c7ee68686868766d1f4343468fda1a5a222347db3f0cf66fc6bdd3ee6f66fb67da3ecef68ff120888eda3f766464676d9f867ec2bf61bfb19fd6cfdb3bef85d4600004500440444447c7c7c6e8f707b73cf899de28a002230002022c52052023e3e37479f5b73cf899de29623230222222834323029223e3e3e380fb83db9e7c4cef16d91121192991e19919133fd3939203f6dcf4e4e36778aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x1611119191e347c88c8c8f094b0c8f14f08cf1a3fc9ef667b47d51e6df207b47dc9f8d0f23b1095181118090d18890091111f1b67cdb3e6a7f367b9bcdb3e4cef1b389d21189a889d11880900a72333d235f6e9f474fa437cd9de312222323229c2232323252c323c53533c68fb67de7eccf68fb3bcd7e3ff68fb3bf38846d5f36afb57d51e6a7f36bfa46bcda7e8d3f36afa34fcdafe668686868d5f8efb3bce10d0d0d1abe6def46afaa2a9bd1abe6cdf49946afa357d1abe8d5f3d74016c01409715549808956f93beccfb467da97ecd3f6e4f56878ce8808907367db3e8bf527c67db3ecef0f1140009715480896db3ef3f667db3bed47f668fb677af0b2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x33577ab7cd0d0d0d0d0d0d0eeeed2d1a3e8e8d1f468fa9be35ecdf80fbf7dfbecdf677b37c97ecdf67794bacf0b60b545005025c552022beeeb747dc4bee23f7cad0f1790567a83d57e90f5579e3c41e182afc14908629ed9fe667a3fd53e77f0ffb3bc48401557aa00a380a202301080a22c4bd54be9ff6dfaa3bd413eb04f56878e8aaf1433000527c4bdb7ea9f46f823e05ecef1213001121a01012222223e36cf9b67cdd3ee9f7379b67c99de3026002442254a402024047c6ccf38579c37ee6fe70df26778bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x25bf9111ad3c8cb0a7088c8c8cb14b0c8f14c8cda3fddcd1f80fb83db9ed1fec68790b800096fe4a1f25b792cbd05e50f212787d896de226440247804440447004b5f02236cf9f1b33cd63e80f277988fc99de3de2422035a79a63cd61ea7ff359f988bc3e44b3f21112023c0204238022122374f9f1b33cd5fea38f310f9b3bc6cd046464644b2f235879194191919191c21a2bbcea9abf01f6afaa3dd7eebf3df92bdabed0fc6879388965e446444450446664604c4adf11353f9c07cdfbe6b1f3d7927cd9de4cef1f19ac3cc888c8e0c8d0c8c8a445235e901f47efa9e7d15fe8cef36778da = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x800808000012f3c977e4a2f24bfa27cabe42af13112efc404048404880d8080044db3e7c6dbf34b7a23ca9e606f26778dac00000404d00000c404cc00c44b6f280355f92ebc0c2a3a199f095f42f947c53e07f6687921baf101011001005af8083c53c089b3e5c4ccf24a7914bdedef6f07b78e19020209006ff80491ad3c812c808d73e0d7f920cec747b7bdb9f9ddd2d0f1e10100401025cf9267c927e4b8f5427909fc43c4b8f211010110142036020011386f9f1b6fcd25ea83f3027933bc6ae00000202680000202600067f912cfca00d49a8c2a3a199f091f6c78e7c4de05f9687914 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 1 0x18808180182408979e0ec00c44b7f2035679010474743a3dc1edcfee66878ee = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 169 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 169
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x5509f84bd6d6c23ead3fb6b7ab3fec21eacffb6b7ae5adadb97d5a7f6dff567fdb63d59ff6d1f5cb581fc2fe07f0bfb6b7c0fdf7f03f07fabefe07f05f81fbe3edcbf6e5f6b7c03edbff6d6f6b7c27edb1ed6f797db5beda3ed6f87fdb63edadee5f807db5bdadf02fb6b7b5bc1df6d6f72fc03eda3ed6f797db5bdade00fb6b7b5bc1bf6d1f6b7bcbe24e9fb4fc19e0bf69fb97da7ee5f807b4fda5ee5f057b4fda5ed6f69fb97da7ee5f69fb97dcfed3f697b97dffed3f697b7fda7ee5f69fb97e01f0bf78fc2fc13ed3f78fbefe17ee5f73fb97e01f00f7afb97dfff00f947b97e01edff7cfb97dbfef9f6b7b8bdade08f72fc03dacf697bbbd3b3b81fddde80beec03f777a767a7697b377d9fe02f67fb53f9a9ee4f75fbebda9ed0f827b8bda1ed0f2d717703f8bb888d08308b88b8bbb4bc4444044445c045c5ddb5e342d7f060911706000f83367db99f5ec06f6677c0bdc5ecef67799a8d5017c684445dc04444444685e9a5e022222342e0222d3f1a17a6978492903133fe663f3d2faf9677b7fdc5f204f677b3bcc76601f830000034fc9e800000088981d9a5e0000404c0e0185044c0ea44c0d3f898fc743ebe19df02f717b47d9df2e4f2f7800000088981c00000088981c0001bde4f400def2822607d226069fc367e3a1f5f0cef817b8be0becef979f95e8802f00fa2a2a2a2b23aa2a2a2a2b23aa6eea6b6baab37d59beacdf565766fb4bd59bed3f727b67dadfcf3f7d7b5bd9ded6f717b5bd9ded6f0079d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x5844464744e6c4e423f222310791d13e34bcd9a3e1df2722323a27362732c3a267fe073cd9abeddf267f9e2867d42fe4cff68ff347dc9eebf6dfb47da1e13f067a048847e446224e06c2444582202422024450682740422f03602921020df81b01063c2de06d9f3e36df9887cd9de12f05f97dcc41e644220264782202642202a64782461af0492355213a220ff81b1133fd21be9c8dbf4677d847d03de54f3077c1800001a7e4d7f270000002226076697800010130380611613039a93034fc9de1c9f1d0ccf8677843c15ed1f677cb93cca600000022260700000022260700006f7935fc9c01bde44def26073d26069f93bc367e3a1e7f0cef07f827e0becef979f980990e786fe59ff21af9c967fcb3fe72725d9f2def767b7be59becff877e377dbbecdf0afb3fdc9ed9f797f3cfdb7ef2f677c27debef2f6779bd8819f0c7a2a2ba3aa2a2a2a2ba3aa2a2a6ba3eeea2bab3fd9bf0ef5566fab37d559becdf566fae393db3ed6fe79fb6fdadecef6b7c0bdadf02f6b7b3bcf3440bf85bd1515151591d51515151591d5375775b5d559beaacdf66f857d595d9bed2f569fab37d59becdf727b67dadfcf3f667b5bd9ded6f077b5bd9ded6f0a7a00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0xcc20f903f1b1eeafc6efb5bf1a3ef2fc6efb47f1b1f8d8f6a7e377da3f8d1f70fe377da3f8f8f71fbe3dc7ed6f7c7c17e2bef8f71fc17f1adef9f6b78ffda3ee1f6c7be7da9f1bf6b7c3fdade3ef6b7b63df3ed1f797b87e39ed1f70fae5ed2f777a76771efbbbd3b4bd9da5eef4ecf4d3f1cfb377dd9fe35f6a7b73da9e32f167b33da9eeaf067b8bc51ed0f2e91771ef8bb8888b80b8b88b8bbb4bc44440444441845c5ddb5e3423cf0601df888e3c184069ece6f66e7b333d875eceaf05fb8bc4fecef36bafed7f1cf8e3dafed3f6bfb4fdafecdf6bfb4fdafed3f6bfb4fdafecff6bfbc3dafed3f787bb3de1ecdf1bfb4fd9fecdf19f8c3dcdef9f6e78afd99ef9f1b7c03debe25f677a2e8835f1a7a2a2ba3aa2a2a2a2ba3aa2a2a6bebaeeeabb37da5eaeaacdf66f8cfd59beab8cdf17fb9bdadedcf157b33dadeeaf6b783bdadee2f6b7853cef66a7b353da9e32f6737b36bd9b5ecdaf9997b353e20fecd4f6666968686a7bbbc63ecd2f66968686a7b3c7e5bfe30f870fb4353d9cfed8f17fc353d85df0d4f916fa0ccc2cf6667b36bd9a5a1a1c7ecd2f66d7b36bd9a5a1a1a9ecd2f66d7b3c7e5e3ece3f88afb38fe5f7e2bf88afb4353d9e3ef8f157c38fd853f0e3f98f79e5cff67f8a3c4fecff6ffb3fdbfe26f67fb4bdadecff6c7be7d9fed2f6ffb3fdbfecff6ffb9fd9fed2f6c7b3fdb1ed4f67fb4bdbfefbf7dfbc7df7ef1f6b7befdf1ee3f7dfbc7dbfee7f6ffb9fdf3f1bf6c7b5bc4bed8f6a7bcbe39edff73fb5be01ed6f127b5bde5ed6f0a7b59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x19fe0000e0e404c0e05ff000076ff96fc1c819fe4c0ecff6978003839013038383b3fda5e4a59f26c6ef83ab4fd4a9eb8a52f6c7b83db1e4ef237b33db1e41f09fc13d09dff00107100107000067f8880888381308004883804917bc09840bbe220e58f0261129f9147c89be4e0f26679173c881e12f81799c8bb96fc5c44444181c44445c5dda5e2200222e2e22022e2eed2f112bf8300d096bc1dc159d3ecdcf6667b3abe85be11f717b7fd9de69e2167cb1e8a8a57f46bfaa2b37d2551515a7e8d7f545c49d4d787ebc3d775bdfaecf566fab4fd9bf07f566fb37cadeacff566fb4fe0feacdf5c566fb37ca1e4bf74fb5bdc1e45f667b5bcabed6f84fa778854f29fa2a2ba3aa2a2a2a2ba3aa2a2a6ba3aeeeabab4fd9bf07f5566fab37d5719feb8acdf257c67dadf11f227b33dade3ff6b7823dadf02f6b7b3bcf344297947d15151691d51515151691d5153776b5d75559beb4cdf7f7abaab37d9be50f5cc5c566f927dd3ed6f70790fd99ed6f1f7b5bc9fed6f677b5bc01e7ba6c79363db1e4ef226f9515151337bdd3e4d4fff37879363ce1aff21f266c7b53c88889898c8e098db1f06f267933fc889898c8e098db1e4fbf26266c7b53cec97e70d1f70f931b63c9bff6dffb2579b63e1a9e4dff67cfdb47ec93e6d8f22479b63e1a9e6d8f823fb43888de4ccf2a22262632382637c7933fca8a8889898c8e098db1e4cff2a285f933e3dc7e4cf8f71f9c2fc9f1e7105f8af933e3dc7e4c4cf8f71f9c0fc8be7105f8af931b63c9f7f03f7dfc0fc89e6f8f871f93efd9e3f03f82fc0fc87e6f8f22179be3e1c7e6f8f871fb49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x2a8dff546efa6bfd41beaa9aff4d7fa9a787d487e0df4d7f90fbc3e0dedef9837b33e19f24fe91fbf7d99eccf91fb6fde7ecef32d136f888b8b8888e8888b8b8888808b8d3c3e43e22f0f1178780ec0b8d56e86b33e19efbfe85fbb7e17edbf85fb33e17edbf79fb3bcd3c8000048391900000038391900041bca81c8e0de404def074d20a496bfe433f3b1dbeccf667e3cfe8defaf979f968cddf69686866367b49a7da19bbf0d2d0d0cd5f337c334bdabf2fef70fba3dc3e63f75fbb7c83eeaf687b43da9ed0f2e998d9e0cc12040c400c00c0ccddf0020200062020090928235f9403b36bcccbe40e615062f8747c3b7e0d5e40f757b3bd9deccef33b3269f09006620200000090696ef90100004831010229051419a3ca0299a5e80d7fc857e3a3f1dbed8f757e19fd9decef96779928866f32fa2b232a2a2a2a2b232a2a2a6b236eaeaa2b57d59becd2f5cc5566faab37cc3f0af6b7ba3dfbeedf6b7993dade3ff6b7b3bdadecef3890e1f870fb87cc7f062f87f7e42be1ffed5f9f7c387dabf3cf87f7c464357e1abf0d5f70fccfd9df0ddfc86afc357e1abee1f871fc77cc3ed5f86a7b57dc3f0f9f8efe49fdabee1fc307b57dc3ed5f70fa82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x60700002026070663e783800481031303b34bc1c2824189afe0c00c447af260733c7930393054741d7e1d7e46f167bafdd7e63b31f3c00240818a01c1c1d9b5e0000404c00e0cedaf090726bf91efc1dc01888f3e40677f2072086cfc74333e1dbeccf667b6fdf5eccef36d11ebc8f3e544464646def292a2a2232323c2926f7951c1bc9bde6d7f26f7e937bcdbde4cff36f7e9b7bc9d9e786def3a7b67e0bfd05f7ef917c57f05f79f9f2f1e77f100d4110054110d601add1d02d6f7eeaae93283916eae9cfdb3f03fe81fbf7e07e76f81f913e07ef3f2c11a1111111a17021111111a170211116f7834849388b7bc185c09bde0ecf173d96cfcf4b33e5fbe42f14fcb3be0bef3f2fb41441d7ca21b3e4d4fef2a2a2c2a369f941c35fdfde4d0d4f26262222323826386afbcfc9898a4b0a0d9fe50710ddf26871f914199d3ce098e0990e7e704c704c70527052710d4f388397a56eeeed7f786d7bbbb9c7ddafeedaf876d7bbb6bea8dfed4d7f36fc34cb77f9bbeccf7f7bb7d99eccf6dfbebdd7ed0f2e917738f888bb8890b88888b8bbb6bc440445c5c5ddb5e226ef01112016bf89c3ca01801999edd4edfa667d333db7efaf967798e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0xaaaa6bfb4fdaff4d1f42fe5535fe9aff4d1fa72fd3ffe69afefff72fb47dcbf2d1f83ff367e19f07f8d7ba7dcdf07f6cfb93d9de67e2222e2e2223684f51117171111b1171a72fbffc45cbe22e5f01b8171aab10b787f367e19ef0f857bc3e1bef0f8cfbc3db3ee4f6779a7a31dde0e4658140000500e4052000d1f2a072368f901347c1d2c82925aff9d90cfc857ba7dcdf8e4f66fb67e5c9e5bf3000481031403800031010303033377c2419fe50483f2807669780311207c80cfde40411d1d1d0e8f707b73fb999de5e6400019880b02800002418808001bfe120d2d4f23407902590141a0bca0299cfe419d9d8e8f6f7b73f3bba59de597bbbb4fdf1dddde9d9dde9d9e9da5eccff3ffe1f7da9ecef6a7f77353dd1ee0f6e7f711381fc6c7e203f1a3f8d1fc3ffb7bf20dedef68fb7bda3f925f6c7cbbda3ed8f68fcbbe4bed1f6c7b47da3fdddd26f80fb83db9f26fe797b3bce17ef5b5b656b5b5b53efdaeb2b6ededadb5b63e4bf2efbb92fddc97eeee2dadb1ed8fbbbbeeee94fba3e53f12f94fc47e53fcd6f6779a8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x66a7b334b434353dddecd2d0d0d4f6966a7c363d1ff0cd1f457c353da250deeefe3afb33ddde63f2778cbdc9ee4f6a7b43cc4e0060766d780001014038000310140383833b6bc241c9afe491f07700622477901a27c98082a3a1b3f0d9f8317937dcded9f6cfb33bcd6c83cb6bc80b0280000241c80a4001bfe0e0f2daf2346f90259503951a43c1dc833b199f90af6f7ba7f1d3f0df98fcb3bcc0e66696866697b53d9a5a1a1a59a9f0d8f467c3347d11f0dff868fbbbdb3ef3f667bbbd9de4cf18fb3bd9ded4fe2cf616623fc91de54545468df269f9b5fcb08888c8c8f1a3e8cf292232323c2767a961e133fcf14f099be7878d1fe3a7b33da3e8bf25f8c3da3ee4f3a355515e89f1110b6017b115005b447a002e812e2aaaa93283912aaadf1cfd99f661fb43fd92bedc9e50235486f1a1111167f8348493888888834b53c5c084444185c04470185c0b0305cd65b3f3d2ccf9307923c5df2cef68fb93cc44464357e1abf0d5f8c8777b57e0de85f6afc357e19be84f6afc357dbded5fc6afb37db3f0cf87fc2bdd3ee6f6cfb67dddecef777f1a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0xcca0f06000007720266000000202686a78380001013038033fc8937e4d0ddf073526a3c0a874fc74333e0cfed8f16f87bc09f2cef3492000404009ef00024e7810480101020494a627ff11fe7af37fe26bcb3e39fc0e79069ef00200000900000623200024779207c8f3e49df24cf963c71e41bf1c11273c800080a481080a4880d1be680f33779a63d4afe69bf30d78d2884d7a67e131f0d5f86afc64357e1abf0d5f8837b7bdabedef6afb7bdabeeef66fb57d9be97f6afbfbdfde8bf8d7c3fe03efdf7ef957c6df0ff677bcbd9de7ce08a57c55c550444125100152dea8af3c79b7d4cdea93f52a7a867c6c4af8a18818227cfde77f4a7997d25e53f0c78908893f497a2a2a2a2b23aa2a2a2a2b23aa6eaeab6baab37d559beaccdf6efab3fd71a7eaacff69fab37d9be87f86fb5be25e76f6dfb5bcc9ed6f047b5be05ed6f677a0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 6 0x6547b334a8fda19a9ecd2f6a7b34b4343353e59a9f0d8f4ffc3347d2df0d12eefeee777ba3dc1edcfee6a7b43cb2dc44444044445c0445c684014fe22e009ef24afb2a3d8f9eca5f636797fc7be23f03f914a7f110111110061000000248f920fc94de47bf235f97bc79e422f1a9994be00ee0012040c4cc0e00000404d0d4f070000620266006224ef934377c1cd29e4a4f073c0a86cfc74333e0d5e5cf1d7887c0deccef373a111110111111a1011169f88d01273cd40945f2a3f938fc9a7dbfe5bf9507883c0be4428bc0440044440402500500921e482f238791a3c943ea5af20ff8cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 78 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 78
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0xd3da9f22f6a78cfda9f26f6a7bbbda9e32f917b8fe49ee3f937b8fddded4f877c8be7feeefa278c7dddf22f9378c3dddf22f777c3bfbbba8bee8f707b73fba2decef421985fec2ef66d7b34b43438fd9a5ecdaf66d7b34b434353d9a5ecdaf68f7cc93d9c7f123f671fcb38fe1f1e2df86a7b3c7e0be2cf871fb3c7e1c7f22bf157b67e69fd34f7ef863c23ef3f79fa5edaf6d78a7db5edaf147b6be47edaf8afb6bdb5edaf697b6bdfdedaf6efb6bda5edaf9efbfbe3de27f6efc7be47e26f8afb8fe49e25f667c33e85fd41f76fb33d99edbf7d7bcfd9de8ff77dbbe24f11fb77c45eddf87fb77dc3eddf6a7b77e4feddf70fb77dc3eddf927b8fe1fee3f8afb77e1fe21f70fb53e37f0ff93fca3c41f0afa1fba3dfbeedf0bfbabd9decef8b7b3bd2467fb3fc3fe1ef67fb7fd9fedff0efb3fda5ed6f67fb63df3ecff697b7fd9fedff67fb7fdcfecff697b63d9fed8f6a7b3fda5edff7dfbefde3efbf78fb5bdf7ef8f71fbefde3edff73fb7fdcfef9f8dfb63dade1cf6c7b53de5f1cf6ffb9fdadf00f6b786fdadef2f6b786bc33ee9f9afb83c31eccf9af85fc0ff02f7b7a5ed2f0b7857da5ee7f697c03da5ef2f697b9fda5ee7f697bffda5ed4f697b9fde3f00f78fb8fde3efff807853da9f1cf73fbe7c27e12f737c5bdb9e11f667c5bdd5e06f717843d9de923301fe0efc6c7e037f1a3ef2fc697b47c19f8d2f6c7e363f1a3f8d1f7ffe34bda3ed4fc697b63f20bef8f68fbcbdf1ef1f82f82ff1e3ed1f6c7bcbda3efff6c7be7de5e0af68fb53e1ff1cf6c7be7da3ef2f6b7827dade08f6c7be7dc9ed9f9b7f3cfdb7f36f67781fc0ded574bda5e05f027b4bdcfed2f01fb4bc05ed2f73fb4bdcfed2f7ffb4bda9ed2f73fbc7e3def1f00fbc7dffee7f8dfb53e39ef9f007be7dc9ed9f8b7f3cfdf5f16f677c0bdc5ecef677a3f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 7 0x3b4bddde9d9dc99eeef449f767697bbd3b3d3b4bd99fe46fc217b53c9bed4f1ff8bfc53ed4f12787fc2de0ff02f96b8bb933c5dc4468405c5c45c5dda5e2222022222e022e2eedaf1a16bf83012fc45c008be441f61f7b0d3d85dec4af611f87bc2be0ef0279b58d5127c684445dc04444444685e9a5e022222342e0222d3f1a17a69781113cd418891f23df919fc8a3e445edff0efc91fc1be03f3413246f22fcb3fe489f392cff967fce4e4bb3e5bdeecfc767b37d9ff0efc877b37c77e37f7978c7c5be27f79790fc39e14f79782bccfc4217907d1515d1d515151515d1d5151535d1f75755d59fecdf877aab37d559beacff67f8ebc6ded6f1878b3c4ded6f10fb5bc81ed6f0dfb5bc13e75b353d9a9ed4f1ffb0fbd9b5ecdaf66d7c8f7d9cff107f66a7b3334b434353ddde3cf6697b34b434353d9e3f2cd4f86c78efe1a9ece7f68f8ebe1a9ed00f86a7c8e7dddfc2af667bbbc41e19f097b93dc9ea176bdb5edaf6d7b4bdcfefef7ffbbbc71ed4f6d7b6bda5edaf83fb6bdddedaf697b6be77efef90f8dfdbbedaf83f8dbdddf32f8778d7e51fcd9f867ca3e15ee9f737b67db3ee4f677a3f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 15 := (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 15
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x697b4bc1de0df697b9fda5e0cf697bcbda5ee7f697b9fda5efff697b53da5ee7f78fc7bde3ef2f78fbffdcff1bf6a7be7c17ef2f057827c11f16f03f81bc0bf16f02780fc05e01f007a48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe0 : SafeN at0 0 1 := (wideChunkSafe sound1 g0_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound0 : ∀ j t, at0 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1
  · exact safe0 j (Nat.zero_le _) hj t get
  · simp [at0,widePageBank,hj] at get
end BudgetB9U3
open SixInputPrefix MorningSuffix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checkedFloor (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (sampleTarget i)
  obtain ⟨b,u,hbu,run⟩ := initial fan rep
  have binary : 9 ≤ b := by
    by_contra! small
    have chk : Matrix.binateClique (rootState 8 u).words [12297829382473034410,14757395258967641292,18374966859414961920,18446744069414584320] (rootState 8 u).bin = true := by
      change Matrix.binateClique roots [12297829382473034410,14757395258967641292,18374966859414961920,18446744069414584320] 8 = true
      decide +kernel
    exact Matrix.binateClique_sound chk ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  have drop := checked_chain_bound (r := 0) (xs := [32,48,52,60,62,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [32,48,52,60,62,63] := by decide
  have inv : 2 ≤ u := by
    by_contra! small
    have choices : u = 0 ∨ u = 1 := by omega
    rcases choices with h|h <;> subst u <;> norm_num at drop <;> omega
  by_contra! low
  have possibilities : u = 2 ∨ u = 3 := by omega
  rcases possibilities with h0 | h1
  · apply BudgetB10U2.sound0 0 (rootState 10 2) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
  · apply BudgetB9U3.sound0 0 (rootState 9 3) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
end PEqualNP.Outside.V_meta_129894__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_129894__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13532678948752558473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_129894__k13.witness, by simp [PEqualNP.Outside.V_meta_129894__k13.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_129894__k13.checkedFloor
