import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_127206__k13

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
def target : Nat := 17216979534516444421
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 678 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-678]?.getD 0) && wideEdges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: wideExtras dictionary k (v/512)
def wideDecodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0x1c30400,0x92c308,0xd30400,0x38a2000,0x32c920,0x921840,0x1cb,0x1c7,0xe7,0x313,0x30b,0x1141820,0x18f,0x72c920,0x18b,0x383,0x28b,0x14b,0x147,0x183,0x1c3,0x8b,0x87,0xc7,0x303,0x20b,0x207,0x187,0x243,0x47,0x127,0xc3,0xa7,0x67,0x930400,0xcb,0x10b,0x107,0x213,0x97,0x1820400,0x920400,0x141820,0x22cb040,0x9a78a0,0xe3,0x24b,0x4b,0x27,0x293,0x93,0x283,0x57,0x63,0x37,0x14d,0x10d,0xe9,0x4f,0x6b,0x143,0x223,0x117,0xeb,0x193,0x203,0xb,0x13,0x113,0x103,0x1b,0xf,0x403,0x123,0x8f,0x23,0x1669820,0x119,0x131,0x10f,0x12b,0x153,0x17,0x132c920,0x2b,0x83,0x11d,0x191,0x38a0400,0x9b,0x7,0x43,0xa3,0x8d,0x33,0x109,0xcf,0xd7,0xc9,0x1830400,0x92c348,0x22c9440,0xcd,0x53,0xab,0x199,0x49,0x2d,0x30a2000,0x129,0x111,0x89,0x922000,0x1822000,0xd3,0x9a4d30,0x99,0x219,0x95,0x39,0xb1,0x9d,0x15,0x115,0x51,0x2f,0x72c100,0x121,0x4d,0x1441820,0xa9,0x530400,0x9878a0,0x211,0x121840,0x26d9648,0xd1,0x3820400,0x3cb2000,0xd20400,0x3830400,0x3822000,0x26c9440,0x9a2000,0x9870a0,0x85,0x91,0x59,0xd31440,0x151,0xc1,0x31,0x61,0x19,0x221,0x29,0xa1,0x112c920,0x1d,0xd,0x32c900,0x105,0x22c9648,0x921800,0x45,0x1420400,0x1141420,0x9a70a0,0x25,0x3d,0x69,0x141]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0x5555,0x50005,0xf000f,0xf050f,0xf0f0f,0x550055,0x555555,0xf000f0,0xff00ff,0xff55ff,0x5050505,0xf000f00,0xf0f0f0f,0xffafafaf,0x5000f000f,0xf0000000f,0xf000f000f,0x5500000055,0x5500550055,0x5500ff00ff,0xff000000ff,0xff005500ff,0xff00ff00ff,0x50500050505,0x505000f050f,0x5050f0f0f0f,0xf0f00000f0f,0xf0f000f0f0f,0xf0f0f0f0f0f,0x505000505050,0x550000005500,0x550000055505,0x555500000000,0x555500005500,0x555500005555,0x555500055555,0x5555000f555f,0x555500505050,0x555500505550,0x555500555555,0x555500ff55ff,0x555505055555,0x30003000f000f,0x5000500050005,0x5050500050505,0x5555500055555,0xf0000000f0000,0xf000f00000000,0xf000f000f000f,0xf000f00ff00ff,0xf000f0f0f0f0f,0xf00ff000f00ff,0xf050f000f050f,0xf0f0f000f0f0f,0x11555500555555,0x33003300330033,0x33003300ff00ff,0x3300ff003300ff,0x50505000505050,0x55000000550000,0x55005500500050,0x55005500550055,0x55115500551155,0x55555500000000,0x55555500555555,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000,0xff00ff00f000f0,0xff00ff00fa00fa,0xff00ff00ff00ff,0xff00ff0fff0fff,0xff55ff00ff55ff,0xa0a0a0a0a0f0a0f0,0xa0f0a0f0a0f0a0f0,0xaa00aa00aa00aa00,0xaa00aa00aa0aaa0a,0xaa00aa00aa0faa0f,0xaa00aa00aaffaaff,0xaa00aa00af00af00,0xaa00aa00af0faf0f,0xaa0faa0faa0faa0f,0xaaa0aaa0aaa0aaa0,0xaaa0aaa0aaafaaaf,0xaaaa0000aaaa0000,0xaaaa0000aaaf000f,0xaaaa0000aaff00ff,0xaaaa0000afaf0f0f,0xaaaa00aaaaaa00aa,0xaaaaaaaa00000000,0xaaaaaaaa000f000f,0xaaaaaaaa00f000f0,0xaaaaaaaa00ff00ff,0xaaaaaaaa0f0f0f0f,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaa0afa0af,0xaaaaaaaaaa00aa00,0xaaaaaaaaaa0faa0f,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaafaaaf,0xaaaaaaaaaaafafaf,0xaaaaaaaaaafaaafa,0xaaaaaaaaaaffaaff,0xaaaaaaaaafaaafaa,0xaaaaaaaaafafafaf,0xaaaaaaffaaaaaaff,0xaaaf000faaaf000f,0xaaafaaaf00000000,0xaaafaaaf000f000f,0xaaafaaafaaaaaaaa,0xaaafaaafaaafaaaf,0xaaafaaafafafafaf,0xaaafafafaaafafaf,0xaabbaabbaabbaabb,0xaafaaafaaafaaafa,0xaaff00ffaaff00ff,0xaaffaaff00000000,0xaaffaaff00ff00ff,0xaaffaaffa0f0a0f0,0xaaffaaffa0ffa0ff,0xaaffaaffaaaaaaaa,0xaaffaaffaaf0aaf0,0xaaffaaffaafaaafa,0xaaffaaffaaffaaff,0xaaffffffaaaaaaaa,0xcccc0000cccc0000,0xcccc0000ccff00ff,0xcccc8888cc888888,0xcccc8888cccc8888,0xcccc8888cccc88cc,0xcccc8888cccc8c8c,0xcccc8888ccff88ff,0xcccccc00cc00cc00,0xcccccc00cccccc00,0xcccccc88cc00cc00,0xccccccc0ccccccc0,0xcccccccc00000000,0xcccccccccc00cc00,0xccccccccccc0ccc0,0xcccccccccccfcccf,0xccccccccccddccdd,0xccccccccccffccff,0xccccccddccffccff,0xccccccffccccccff,0xccccccffccffccff,0xccccdd00ccccdd00,0xccccdd88ccccdd88,0xccccddddcc00dd00,0xccccddddcc00dd55,0xccccddddccccdddd,0xccccddddccdddddd,0xcccfcccf000f000f,0xccffccffccffccff,0xeeeeaaaa00000000,0xeeeeaaaaeeeeaaaa,0xeeeeaaaaeeffaaff,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecc00cc00,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xeeffeeffeeffeeff,0xf0f00000f0f00000,0xf0f000f0f0f000f0,0xf0f0f0f000000000,0xf0fff0fff0f0f0f0,0xfafaaaaafafaaaaa,0xfafaaafafafaaafa,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xfafffafff0f0f0f0,0xfcfcfcfcf0f0f0f0,0xff000000ff000000,0xff000000ff0f0f0f,0xff00aa00ff00aa00,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff00f000f000,0xff00ff00ff05ff05,0xff00ff00ff0fff0f,0xff0f000fff0f000f,0xff0fff0fff00ff00,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaeeaaffaaeeaa,0xffaaffaaaaaaaaaa,0xffaaffaaffaaffaa,0xffaaffaaffafffaf,0xffcc0000ff000000,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccccccffcccccc,0xffccff00ffccff00,0xffccffccff00ff00,0xffccffccffccffcc,0xffeeaaaaffaaaaaa,0xffeeaaaaffeeaaaa,0xfff00000fff00000,0xfff0f0f0fff0f0f0,0xfff0faf0fff0faf0,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfffaaaaafffaaaaa,0xfffafafafffafafa,0xfffafffaaaaaaaaa,0xfffafffafffafffa,0xfffcfffcfff0fff0,0xffff000000000000,0xffff00000f0f0f0f,0xffff0000aaaa0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff0000ff0f000f,0xffff0000ff0f0f0f,0xffff0000ffaa0000,0xffff0000fff00000,0xffff0000ffff000f,0xffff0000ffff00ff,0xffff0000ffff0f0f,0xffff000f00000000,0xffff000f000f000f,0xffff000fffff000f,0xffff0055ffff0055,0xffff00ff00000000,0xffff00ff00ff00ff,0xffff00fff0f000f0,0xffff00fffff000f0,0xffff00ffffff00ff,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaafafaaaaa,0xffffaaaaff00aa00,0xffffaaaaffaaaaaa,0xffffaaaaffafaaaf,0xffffaaaaffafafaf,0xffffaaaafff0aaa0,0xffffaaaafffaaaaa,0xffffaaaaffffaa00,0xffffaaaaffffaaa0,0xffffaaaaffffaaaa,0xffffaaaaffffaaaf,0xffffaaaaffffaafa,0xffffaaaaffffaaff,0xffffaaaaffffafaf,0xffffaafffafaaafa,0xffffaafffffaaafa,0xffffaaffffffaaff,0xffffcccc00000000,0xffffccccffffcccc,0xfffff0f0f0f0f0f0,0xfffff0f0fff0f0f0,0xfffff0f0fffff0f0,0xfffffafaf0f0f0f0,0xfffffafafff0faf0,0xfffffafafffafafa,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffaaff00,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffaaaaaaaaaa,0xffffffaaff00ff00,0xffffffaaffaaffaa,0xffffffaaffffffaa,0xfffffff0fff0fff0,0xfffffff0fffffff0,0xfffffffafff0fff0,0xffffffff000f000f,0xffffffff00505050,0xffffffff00f000f0,0xffffffffa0f0a0f0,0xffffffffaa00aa00,0xffffffffaaaaaaaa,0xffffffffaafaaafa,0xfffffffff0f0f0f0,0xfffffffffafafafa,0xffffffffff000000,0xffffffffff00aa00,0xffffffffff00ff00,0xffffffffffaaaaaa,0xffffffffffaaffaa,0xfffffffffff0f0f0,0xfffffffffff0faf0,0xfffffffffff0fff0,0xfffffffffffafffa,0xffffffffffff0000,0xffffffffffffaaaa]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 27 17 #[0x83ff28ff9fffc7efe7e7f157f9e7fcf3be66ff337b987fc4cfe5dff2abb943fc47fd,0x34ffa43fcb1fe8d7f297fa2dfd16ee44ff16bfa29fcadfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 199 26 #[0x3f11ff5f847fd2a91ff5e647fd7991ef48e43fd7391ff400e7fd6691fb49847fd5511fb48e42ed5091ff40099fd3e11ff4007cfd,0x66a87b9a647fd9091ff63447fd8d11f754a47fd8b11ff62c47ed4491ff4b447fd8a11ff48e44fd5691ff60e47fd5191ff5fe47fd,0x42ff9e6bbfe79aeef8003efd58aabba34aaee0045fba28aaee56aabba0eaaee79aabb9e6aaae00347ba34a1fe8b287b8009dfe,0x8a30ff800befe002faf9e6c3be000e3f6344cfe8b133b80113fe66933b9a6bbfe90aeff8011cfe8d2ef7a2cbbee8a2eff800b7fe,0x66a27b99a5aee8a337b99ac6ee86b37b99aadee83b37b99a7eee7e337b99a55ee79b37b9e6cdae6694fb99a31ed000c7b62cc3ee,0x7988ef4011ffe66a97ba2ccdee8a337f800c6fe66a8fb9fecdee79b36f80031fd69b37ba42cdee66b2bba3ecdee0047fba34cdee,0x8a3cff800affe00207d9e6adbe83bcef80023fd79ba2fa44f3be79ac6fa34f3be8b3cefa2cf3ae8a3cef9e6afbe85bcef9e681b6,0x569faf800c1fe0026ff800fbfe8d3f3fa2cfcee8a3f3f800b0fe83bf2fa3455fe8b157b800e8fe79b4efa42f3be8d3cffa2cf3ee,0x40ffa3507fe8d41f7a2d07ee8396bfa2907fe83a1bd80086f683857f40015fd00327f800a7fe0006ff6347efe8b1fbba287efe,0x8bc53ba28d3fe8d453fa2d14ee69ab6fa34adfe8c2b7f80118fe8b2b7b95a5afe8a2b7f98eadee0031fb800c0fe5c2b7f800b8fe,0x8fc5bba2c5fee8b34fba3516ee8b037b4000ded0030bf800acee0027bf9a65afe8d16bfa345a7e8b16bb800a0f68a357fa3914fe,0x8d35ffa34d7be0035ff800d7be8fc6bba348af60022bda3461fe8d34ffa3409fd00027f400ccfe002a7f8000dfd8b35bba2cb2ee,0x104fe004137800fdee003a7f80106fe0032fb800bafe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 558 35 #[0x1d48efa003e113f4007c2176802347cfd00468f9ba008b1f3f401163e76800f875fd001f0eafa008a1f3f400007d7e801e67cbd00334f9da003e12fb400aa3e7680000a2fd,0x4448fdaf32390ab400e72176800e647ed8d2848fbb165091fb4009d23fe8022c99ed0026513ea008a267f400993f7a801e699bd0028533eb1a3e11f762c7c23f6800ea47fd,0x8d3348f9b146691fb5e6cd23d6801cecded8d1308fbb162611fb400003e7ec695447cd0045c8fdb145511fb5e6aa23f6bcd5447ad0039d55db1a2390b36284721768008842ed,0x8a11c87fa007191ff634e723eec51ce47fd0039da77a008d39ff4011a73ee8022ce7ed0039cb5fa008a39ff400e75276801ce59fd0041dcf7a00739faf400f373de8023e47ed,0x8d3cc8fbb167991fb628f323fe8015e47dd002048feaf37411ef634f323dec69e6479d8b3cc8f7b167991eb628f323debcc8e44bd79abc8f3af34091ed400fa79dec688e43dd,0x8a41c8ffa004311fd400a723fec68fc47dd8b1f88fdb143f11ff4009b23fec69f847dd8b3f08fdb147e11ff400b023eec68aa47dd8b1548fda00001d3f400e823febcda647bd,0x8b1688fda005011fd400003b7ec51aa47fd8bc508fdb146991ff6351423eec5a2847ed004688fba005311fb4007923fec695a47dd8a2b48ffa005c11ff4000073fec6a0e47dd,0x8d34c8fba006611f7400a923fe8000045fd8b17c8fda008b117b4004722f68000045ed8b34c8fdb1a8b11f3400c223ee8015847ed002788ffad32d11ff6345a23eec68b4475d,0x4693afc008b275b8011f50f70019a9dee0028463da008211f7400fd23f6801d247fd00001c9fa006b91ef4008a23fac69ae47dd8d35c8f3b1f8d11f36348a23eac68c247dd,0x83bcd555c005508fb5e6e85557469e6aaae0045de75cf357aaaba16f355573cd5481a679aa8475a0000483b8011468f7001e6d1ee003cda35c00000b3b400a104fe801420ded,0x3cc7d7a000038bf401065577001aeaaae002a813da000002fb628ad557700170aaee0040d55dd1a83aab3800aa0af6801d0aaee8d3cd55dc008bbcfb800af55773cd5aaaae,0x171fc005d88ff5e6e85ddf00238f3be8d3cd773d1679aeeb800f35c5f3cd76af9e79aed036cf35d88ef400d31f7e802423efd004687dba008b0fbb401141f7e801e63efd,0x45871da008a0e3f400f31c5e8000072fd0013013fa0026037b4011f26770009831ed00001b57c000001bf400bb456b001760ded004516ffc000004bf4011c79ff469e6bbde,0x3f063da002a8c7b400f318f6801e631ad000c45fda00708c7b4006f18f6800006fed0030c1bda008b2fbb801145f7f0022cbeae004517d7c0000316fa2cf361d700000bfbe,0x43463daf3668c6b400e166f6800a631ed00334dfda00698c7b4012118f68023431ed0022463da002d0c7b4011418f68006230ed0043c63da00568c7b4010718f6800fc31ed,0x47de7dd1479b37b800cd40f30019a23ed79ba19b5d1f79b36b8011f79d7469e6cdae8a3cd9b5cf366a0699e6cd11d68023e53ee0032863da008f8c7b628cd18f68018c31ed,0x33511cc0066843b628cd56f70019ab8ee8d41d9b9d1483b37b800cd43730019a15ed0047cfddd14669fbb800cd4df70023efcee8a3f19bdc008f957b800e866f73cda6cdae,0x7da006bb36b800008ff70019a8ae60033413da000034bb800cd4f7734d9a5aee0047cb5dc0066a839a28d566f70024114ee8a34d9bdc008fc53ba28cd63770019ccdee,0x28c63da007f8c7b400f318de80000e1fd00000dffa0000433b8010466e7001d2cdee003419bdc0066a2f9800cd01f68023edbae0047d17cc008f98fb8011f69f70023e03ed,0x42c477a004088ed400f30fde801e696b50000007fa0066aa7b800cd06f680228c6fe000019dfc0066a9fb800cd0df68023ef3be8b3cd9b5c00528c7b4011618f68022831fd,0x8a3cdd07c00742bef8011979df459e6afae8a3cd5f7c0079b22b800f324de801e612bd8d3cd036d1679a069a28f340db0015e81b6003a0477b1a7988ef62cf311d6c51e623bd,0x3cd975c008d3aef800f375df00000ebbe8fc69e75d1a79a2ad800f3455b469e6e83e8d3cc137a0079826f400f306dec7e2cf3ae8b3cdd05d1a8b3ceba2cf306d6801e60dad,0x461e77d1679ab6ba28f356df001e6c7ae003cc2b7a006988ef4011a11fe8022c23ed0045047fa008388ef400000ffe8000096f500425e77c0084bce78010079d7001e601bd,0x173fc002a827f4005506f68000109de00469d0fc0079827f401167437001e60ded00451d0fc008b2bfb8011457ff0000049fd0046903ec008b20798011440fb001d0adbe,0x8b2b4fd5d14569faf800b83f5f00234c1de0045983dc008a307f800001d7e802349bfe0045937dc000026bf801144dfd0015a9bbe003f013fa007e037b40116587700228b0fe,0x8d41cb4bc008d21bd8011643730022886f6002182bea0083a43d4011a0afe8023415dd004582bda002d057f401140afe8012015f500000d5fa00000d3f4007e04fe800fc0ded,0x237fc008d2e3f801165c77001705afa0045171fc0067ae3b800b820fe8000041fd0000211fc0083827f4011a826f46a0ed79e8fc6a0f9d1a83a2b5a350704ee8020e0ded,0x8bc515bdd1469ab6fa2d1456f74518eadee002b46dda0000477b8011463f70000036ed0045981dc008a303f8011b56ff00230b8fe0031d71dc0056907f400d35c5f00236b8fe,0x451b5fc008a36af80114037e802280bed0045209fc008a4137801146bff00228d7be0045013fa008a037b400e956df0015a09fd00001af7d1669ab6b800ad06f6c51aaadbe,0x35cb57d1a69969f8005a04fec69ae5a7e8d35cb47d1f8d169ba348a2d3b468b4097d0016812fb1669969ba35162d37000b40ded0046941ec008d281d8011650730022905fe,0x17c1bda008b37bb401165a768022c69ed0034c1bda008d037b400de06f68001a0ced002d01bda00002d3b4006906f68000069ed000017b7c00000e7f401042d7f002085ade,0x169fa00001a7f4011675770022c48ed00459b75c008b00fb4011f2ff70022d04ee0045a099c008b3a7b801166bf70022cd7ae0045813da006b037b400b206f68023e0ded,0x469bbfa008d376f4011a477a8023467fd0034c13fa006e827f400006efe801ba09bd00001bb7a0004823b4008e04fa800008ef50019c13fa000019ff40000197e80000defd,0x3b1af7c00003b2f8011f6bf70023ed7ae0046807da006ba2ad8011f4573001ae61be0047cc3dc008d3c6f8011a74ff001ae09fd0035c137a008f827b4008a04fa800c209fd,0xbfe8021904ce004110bac008205f7400000ef68000033ed00469d9fd1a8235e7a34ec6bdf00234ecbe00001fddc00003b3f801046bcf001fcd7ae]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 678 44 #[0x458f8756d00002347cdd00001567ced00468f8755d002acf8756d00469e67c9d00459e67cad000023e7ced004699a7ccd00468f84bcd00000ea4b6d00002247ced00469547ccd000022e7ced00001f4aaed000022ca2ed,0x459e699ad004594299e5000013a99f500000ee47ed00000f845ed00468ea475d000014c7ced00468f842cd00000ea426d00002227ced00469ae7c9d0047e347ccd00469147cd500000f877ed000000077ed0046a2c7ccd,0xf242ed000000045ed0046a22474d8d3cc8e428d00445e647ad00468e647cd000022a47ed00000e644ed00001ce73ed000014245ed004693a475d004593a476d000013c99f500459327ee500451327ef5000013699f5,0x8d3cd9a478d00469cecdcd00451cecded000009845ed000022c7ced000000046ed8d3cd5447cd002bd5447cd79ba15447ad8d3cd54478d0045de647ad79abd54478d79aa90247a5003e9e6aaad00469ceaacd003cdceaaad,0x8b3cd0247a58a3cd0247b5002bd02479500001f481b500001d2e7bd00469ced79d0047e34e7cd00469ce8ad50000000e5ed00469ce5a5d00001cea8ed00001ce86b500001ce9bbd00001ce81b5003351447c50047de647ad,0x1d6479d8fc69e6478d8d3cd1447958d3cdd0471d003cc8e45ad00001e645ad8b3cdd0472d8d459e6478d8a3cdd0473d00469e6479d003cd4c47ad003a15e479d00465e6479d8b3cd5e478d8a3cd5e479d8d3cd024795,0x4593647ed000013447fd004513647f9004596047cd004516047dd00000aa45ed000023474dd00469d0475d004595e47cd004515e47dd004690247d5004510247f500425e6479d00401e647ad00469d6479d003cdd6479d,0xb445ed8b34cb4476d8d458b4474d004694047d500469404755004594047e5000023476dd0000234765d000022c76ed000022846ed004520847dd000022845ed004697047dd004690c47d5004510c47f5004693647dd,0x7bfd000022c78ed00000be45ed000022c7bed00000f647ed00000f645ed00000007bed0045a0847cd00459d247ed000023445cd00410b447dd8d34cb4475d8d35cb4475d8d35cb4471d8fc68b4474d8d228b44755,0x168a1ed000013a097d000013a0d6d000014203ed000023e9d6e000013a31ed00001d847bd00469d847dd8d3b1ae479d00469d8479d0035d1447950047d1447c50035cc2479d00469e2479d00469d247dd0000234e4dd,0x8d3cd5423ad0045de623ad0042d5423ad002a90223a5003cd541fad003cd5496a5000000002ed00001a223ed003cdd0d1ae0000240f3ae003cda281a6003cda223ad00002282ced00001e62ced00001e62cad00000006fed,0x41d5423ad00001541fed000015496e500425e6aa8e00001d6aaae8d3cdd0aa2e003cd5409ad0045de6e82e00001e60bad003a15eaaae003cd5449ad003cd5412ad8d3cd5481a60045de681a6002bd5481a6003a15423ad,0x3cd023eb500001d8aaae00001baaaad000015467ed000015467e90000000b3ed000000069ed000015441ed004695415cd00001546aed003cd5409ed00001e60bed000015449ed003cd5415ad004695423ed000022e23ed,0x3cd760dad00001d0b8be00001e641bd00471e681b68d3cd768196003a17623bd00471e623bd8d3cd76239d002ed0223b5003cd7696b500000003ded00469e63edd003cdd03ebd00469e63e9d00459e63ead003cd5e3e9d,0x4ffd00001684ced000000051ed000009803ed000000052ed000000067fd0000000bced000017669ed00001e606fd000000041fd000023823fd004697623dd000017696f50000000ecbe00471e6e83e00001e606bd,0x1be31ed00451c231ed00000d831ed00000de30ed00002346fed00000de6ced00002286fed00001e66fad000018669ed000017c0ded000017c0dad000022cc5ae003cd860dad000022cbfae00459e638ad000022c72ed,0x46a0e31cd004520e31ed000010c31e500450fc31ed000013631ed00451f831ed00000006bed00001d031ed003cda631ad00451e631ed000010231e5003cdd031ad00469e631ad00451e631ad003cc6230ad003cd0231a5,0x1d231ed0000000e0ed00001ae31ad000011431e5000013c31ed000000098ed0034cb431ed000014031e500000006ded00451aa31ed00451a631ed000016c31cd00000dc31ed004515a31ed000017031ed0000000b5ed,0x8a3cd9a81a6003a19a23ad0047de623ad8a3cd9a23ad003350223a5003cd9a96a500000a603ed00001a031ed000011631e5004518c31ed000019c31ed000011031e50047de631ad00451c2cded000023e6fed000020831cd,0x34d9a23ad000023e23ed004519a23ed000019a96e5000021cf3ae00425e6cd8e003cd9a03ad000023eefae0047de68ba60047de6e82e0047de603ad00001e603ad000023ef3ae003cd9a09ad8a3cdd0cd2e0047de681a6,0x22802ed0045208cdce000022803ed000019a2eed000019a41ed004519a86e6004699a15cd004519a15ed00000fc03ed000023e9bee000019a9aee004519a9bea00001f803ed00000aa03ed00001e603ed004519a81e6,0x1a603ed000021e036d00001b803ad0000000b4ed000011803e500000c803ed000000064ed00001d8cdae000000003ed00001bacdad000019a67ed00000002bed004119a5ace0047da65a6e00000b403ed000023ea0e6,0x22c6fed000000011ed00001b8cdad000019ab4cd000019a64ed000023ef0ae000023ef2ae000023f04ce000023ee9ee00001b603ad000011603e500000c603ed000023edcad000023eb4cd000023e8ce5000023e64ed,0x4590223a5004510223b500001021fb500001d096b500469e696b500459e696a500451e696b5000021696b5000000064fd000019a69ed00000002efd00001e603bd003cd9a0dad000015231ed000014e31ed00459e631ad,0x1d049bd00459e649ad00451e649bd00001e66abd003cd0209b5003cd020da5004595e81a6004515e81b6000010249b5000021223bd0000212239d00001d623bd00469d0233d00459d0232d00451d0233d004690223b5,0x1e667bd000022cefae00459e603ad000022cebae00459e609ad0047de60dad003cdd00d2d00469e60dad003cc1a0cad00001e6b4ad00001e669ad00001e60abd00459d0af2e003cd5e0dad000023cf3ae00001e635ad,0x1e629bd000000029bd000023eebae00469e603ad0047de68aa600001d609bd0047de609ad003cd1409b50000234f6bd00469e68eb5003cdd0093d00001ec09bd0000000f6bd003cc1208ad003cd1c09b500001e68eb5,0x1020de5003cd5a0dad000023af3ae00001e636ad000023496f5000022c96e5000022896f5000020e96b500001e614bd0043a12f38e00425e6879600425e6149d00001e61aad00001e633ad000023429bd0000202f3ae,0x1709bba00001f867fd00001f869ed00001600ded00000003ffd000000057fd000016855ed000000058ed00001d0097d00001e667fd00001d00d6d00001e669ed000015e0ded000022c49ed000022849fd000010209f5,0x7ffd00000fc67fd00000fc69ed002b4fc0dad00459707eae00000fc41bd00001820ded00002343add000022c3aed00002283afd000013609fd00001360ded00002349a7e000022c9a6e004595a9bae004515a9bba,0x47e0e8ac6000020809dd0046a0e8ed50046a0e67dd000020e69ed0046a085a5e8fc6a0e5a4e8d41d145a568d41cb4095d000010c09f5000010c0de50047e3415cd004691415d500468b4155d00002346add000022c6aed,0x1700ded00001702ded000023641fd000019e41ed00001a641bd000023441fd000022c41ed00000b441f9000022841fd000008240fd00000823cbd00000823bed000020e67fd000023417dd0046a0eec9e0046a0e03cd,0x15a69ed004515a0bed004515a0ded004515a36ed000000005ed000022836ed000000071ed00001800ded000015a07fd000017036ed000023041fd000018e41ed000017007fd000000007fd000017009fd00459a6b8ae,0x1400de5000022816fd00002288df50000228b3ed000022817fd004521904ce004520817dd0045208d79e00002288ef5000022867f90000228b4ed000022869e9000015a67fd00459d2adae0034d5a0dad0000000aeed,0x16812086d00000ba097d0045a085a6e0045a085a4e00459ae5a2e00458b4096d0034cb40d6d00468b40d6d00001685aed00000005eed000014009f50047e34a06600002349f7600469400975000014009750046a2ca066,0x410b417dd0034cb4097d00000005dfd8d411ae5a1e8d3b1ae5a3a0047dae5a6e0047dae5a2e00468b4036d0047d145a660035cb4097d0035cb4093d0047cb4096d00228b4097500469ba5a3d00002345d7d00374b4093d,0x1ae0dad00000d00ded0000234b4cd00001684ded00001bc69ed00000a00ded00000d20ced000016869ed00001a669ed000023469ed00001ee69ed00000d250ed000017869ed0000000c4be00000b417fd00432085ace,0x45a08d78e00459d8d7ae000022cecae000022c8ee5000022c67ed00001d40ded00001b60dad00001685fed00001ac69ed000016469ed000023e69ed00002080ded00002080dcd00001d20ded0000000d4ed00001ae0ded,0x1ba67fd00001ba67bd00000ce08ed000011c67f500001a667fd00001ec67fd00001ec67bd00000ce4aed000022c2aed000022cf0ae000022c8ce5000022c64ed00000be03ed000022c17ed0045a0817cd000022cecee,0x1e209bd00001bad7bd000023eddad00001ba8ab500001ae8eb5000023e8ee500001ae67fd00001ae67bd000023e67ed000011467f500001d209fd0000222096d00000cc09ed00000cc09e900001ba8eb5000011c08e5,0x28bd000023eecee0047e08d78e0047dd8d7ae000023eecae00001ae03ed00001ae03ad000023464ed00001d88ab6000011403e500000c203ed000023ef1ae00001d809fd00411ae099d003b1ae09bd00001d809bd,0x469ae28bd00469d8e83e0046a14ec9e00469d880b600469d828bd000023428bd00000001ced000000028fd00001ae1cad0000208ec9e00001fcecae00001ae28bd00001d8e8be0000204ecae00001d880b600001d828bd,0x20811cd000020891d5000000070ed000023428fd00469ae179d0046a08ec9e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 343 53 #[0x469ce8a2d2a80000eb5511e3634f3742a88e1a0000001e646ad003a15eaa23c6c69e6aa4091e1400af552048f0a00003e95481a5000022c9b4cf280000004d267d400008a26d33e200004593a996500000011a3d66800011f451f314000000000f5da0000000007bed,0x46a2ca023a2800011a4d11d7400008b2688eda000047dd6478d0047de68a23c28000000799eeb400008b3ac8f1a008b3a15e470d004595e8123c280228af4091e5400008d3b1cf3a000000234e6cd000023ee745628000000003e3b4011a73b5cb43a008fc69ce5a4d,0x1e681165280000004e80db4011a763a08e3a008d3b10047950000234fa764e80000ec4511e540000001ecbfd20000000f6756d00000011a3de6c69d8d72d11c64011f451688e8a0000000f65ae90045a085a23a6800011a2d11534011f8d2808e8a00004693e4755,0x469d0aa119680001177408cb4011a55204474a000045d0223a50000154810fd280000e85525a94011a79aa92d4a000045de696a50000216aa4b52800000000193b40000003452dca0000001e602ad00001d0d111d680000d14088e94000079b452d4a00003cdd02cad,0x67337480000f35519fa400008d2a92dca00000022e96e5000020eaa4b528000000550a6b400f3742a8125a00003cd5467a900001e6e80596800000079aceb40000742a8935a00003cd546aa9003cd548104d280000f34082e94000055204934a000042554238d,0x11c4b7a800011a5da5b54000000000517a00003cdd0063d0000000e820de80000f34081ad400008e3a0467a00004710223b500469768111ca80000e85da5ad400008e3cd2d6a008d3cd76969500469e6811f4a8000000550a2b400007b2a8cfd200003d95467a9,0x2a768000000760c6b4000082168639a00004520831cd00002288618f280000004d0c7b400008a26c63d200004510231e50000212f318c680228f3740c4b4011479a04634a00000017c69ed0000000be34d6800000062836b40000002fc1b5a0000000004eed,0x11f7a56800011f79a3294000079ba0065a0000001e803ad00001e68c01d2800000079992b40000003cc075a00003cd0203a50000212cd11c6800011f7408cb4011474334465a000047d0223a5004519a8111d280000e866a5a9400008fbcd2d4a008a3cd9a96a5,0xcd1456800011f821693800006996806da0000000005bed0000000a001f280000008a193a40000001f8c9da00000013603ed00000011f4d3700000000015bb400000047d2dca00004519a96e50000000f307d680000008f896b40000003bc075a00003cd1603a5,0x1094b4a800011a74258d400008b3a12c4a0000451d0963500000000049da80000008f892b40000003c0075a0000001e403ad0000000db325680000004599394000000410079a0000001d203ed0000000dc32568000000461939400000034cc9da0000001e864ad,0x22cf34752800000077836b40000003ac1b5a00003ccd00da900001e6e8349680000e857834b40000003cc095a0000459d0492d0000000f3425a80000f34099ed4000079a04d34a00002bd020da5000022c8124d2800011440926d4000087424471a00004250e2395,0xf302d680000000024ad4000084bcc1f1a0000425e68f950000000f30cd680000008f8a6b40000003ac075a00003cd1403a500000011f7b56800011f79a3a9400007999813520000001ec8eb500001e6e8339e80000008b096b400008b3cd194a00000022c29ad,0x23e8a0ae28023f1a2d05534011a451682aaa00002b4fc69ad00001707e06d680001163f106b4000000304d3da0000000009cfd00000009a04be80000004d035b4000056a6c1b5a00000013641b90000000e833be8000000741a5b4000000204cfea00000010269e5,0x1a6b806d680000005c1a7a400008b34c835a0000000820dec00000007d20fc800000088107b400008d41c513a000046a0e64cd00000010433ee800011a2d05d74011a83968069a008fc1d145a4600002085a04ae800011a8397574000000218cfea00000010c69e5,0x234b42d26800011a5000d9400000047d3ecc000047d40096500000009f04ba8000116500259400008d2801aca00004520811cd00002290448ea80000e956836b4000069ab4d35a000045166adcd0000228ad34f4800000000197b4000000300d3da00000017067f9,0x469ae5a141c8023f046b96838011f7635cb454000035cb4036d00001ae5a019680000008d16db400004516806ca008235cb4091d003b1ae5a049c80000662d025a400000017012da0000458b4176d0045a085a0ba680001042d035b40000821681a9a000035cb40d2d,0xec06f680001046b8363400007635c1b5a0000001d80dad0000000d96bd68000000821a7b4000000410d39a0000001d269e90000000d734f680000006b9a6b400000020cd3ca00000000037bd00002085a08e680001044896b54011a6b9682e3a008d411d85a1a,0x8233fa80000f67419cf400007b208cf6a00000022c24ad00000000030768000116822471400000045851da000045a08ec8e000022cd714568000116763a0b800008b3b1014c0000459d828ad0000001161456800000078036b40000003a8d3d20000001b669ad,0x317680000007880eb40000823b0133a00003b1d0093d00001d88004da80000007b3b2f40000003b1bb7a0000001d88eb50000000ec33fc80001046b99e7400007635ccf720000001d867b900001ea6604d480000004719b94000000238cdc20000001d267f9,0x11f1476800011f823b23800008fb5c515a000047dd8e82e000023eec4053000011f760a2b400000047c515a0000001d803ed0000208d701c680000ec6b80eb40000003b0075a0000001b0d7ad0000000d7327680000006b992b4000000228516a00000011464e5,0x234ec0fce800011a7625ed40000000a0457a0000468501f9d000023497145a800000076072b4000000410513a0000001fc28ad0000000ec0c568000000740a2f4000000408515a00000010028b50000000ec4bda800000014086f40000000a03d5a00000012e28b5,0x11a7605e7400008d410513a0000469d8139d0000000ec115e800011a740a0f400008d428513a00004690028b5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 80 44 #[0x47dd096257b3a15467297b2a90467a1000015492a579ba154672979aa90267a1004255496850045dd09625000015493a5003a1a296a50047d3e47450000234f9cd00001cc8ac500469cc5a4d8fb9d145a4500459349965,0x8235cb4030d7635cb4032900361ae5a2d823b0b409198b411225a45000013e03650034c820dac00000d241e800000820eec8fa28b41545001f8820dac00002129595000020864cd00001d264e900410b4034d0000134036d,0x500dec00411d80d8d0035c500dac003b1d00d2d003b1000da500001dcecad003b0500dac00001d8d9ad00001d869e900411ae698d003b1ae69a900001d869a98d3b0b417198d410b428198fc11d85a0a8fb5cb42829,0x1daecad003b05003ac00001d8d8ad00001d864e900411ae648d003b1ae64a900001d864a900001d884b5003b10067b10045a08288d00001d826ad00459d0282d004590028a500459d897a5000005026ad004592e28a5,0x1d894b50046a149795000012828b50000220282d0047e08288d00001d827ad0047dd0282d0047d0028a50047dd897a5000005027ad0047d2e28a5000005003ec00411d8038d0035c5003ac003b1d0032d003b10003a5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 22 44 #[0x35cc828a8003b0c828a800410500d8c003a0500d2c00200500da400001dc28ac00001b228ac00000d228e80035cd228a8003b0d228a88fc10b42809823b0b403096b968500328000023420cc00001f28ac500399145a45,0x41050038c003a050032c002005003a400001da28ac00001b028ac00000c828e8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 := widePageBank dict 4 2 44 #[0x82168500308000011420c4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at9 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound9 : ∀ i t, at9 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g8_0 : wideChunk book at8 at9 0 0 2 0x1001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe8 : SafeN at8 0 2 := (wideChunkSafe sound9 g8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ j t, at8 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 2
  · exact safe8 j (Nat.zero_le _) hj t get
  · simp [at8,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 8 0x1a280ad3b450290030030020020038000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_8 : wideChunk book at7 at8 0 8 8 0x1a280ad3b450298868a0534e015a280a001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_16 : wideChunk book at7 at8 0 16 6 0x3a280bd380567ba2814001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 22 := (appendSafe (appendSafe (wideChunkSafe sound8 g7_0) (wideChunkSafe sound8 g7_8)) (wideChunkSafe sound8 g7_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 22
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x301ba6f1c06f1065a0e02052e8ba2e8ba6f1c030008d00805e0180001800038060011b000158000a001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0x180683806000a3000158000ac06e9bc701bc419000e0002ae9bc701c06f1bc41e68378dd374828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 8 0xc54055d002b10d140a6018060178de37403c001001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_24 : wideChunk book at6 at7 0 24 8 0x4bc406c00c06de202b000140037460374603805d1806018085ac434e029a768ba2e2b9f832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_32 : wideChunk book at6 at7 0 32 8 0x10013200159000e05322ba34e0181456778e0007ae0003656602d9f6782ba0180d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_40 : wideChunk book at6 at7 0 40 8 0x80099f6400681ec400d02407051910180534e02c0a5004c02c0a018114804 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_48 : wideChunk book at6 at7 0 48 8 0xe9d8001a07af1c000a60006014b0098000ac02e8c000a0517400a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_56 : wideChunk book at6 at7 0 56 8 0x6018002407a80982407023c0300c0011051000b806400532003c0a6457469c07028001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_64 : wideChunk book at6 at7 0 64 8 0xba300029805d1800240a2e9ba00a4002cc032005410e0a82207820c03220500f6019fe9c09828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_72 : wideChunk book at6 at7 0 72 8 0xc02e8bc40f60178de380028c000560180603806000cb00017000541460178e0180028c03000500f60009814 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 80 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8)) (appendSafe (wideChunkSafe sound7 g6_16) (wideChunkSafe sound7 g6_24))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_32) (wideChunkSafe sound7 g6_40)) (appendSafe (wideChunkSafe sound7 g6_48) (wideChunkSafe sound7 g6_56)))) (appendSafe (wideChunkSafe sound7 g6_64) (wideChunkSafe sound7 g6_72)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 80
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0xba000c000f60174014ba2e802980601806038060180046c0300c0300ba300bc4236018060178e01805d18060016b00c0300c0300c02f108d78e0374de378e0180046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x1c0005de380de37de0380de380e0380864cf701bc40f64578e0374e719c60380de378e0378878c8b010297de45806017ddf60f322beefbbeefbbc700beefbc07010dd78df774de378df778df77885a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x2e8c8ae8ba6faba320c0300c03000dd9100ac0301c070005180601800078060001600026018006ec030000f00c0300c0001c0300c00375d374dd374e017483cacf01c000f55980380020 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x300ba2e8ba300bb6e8ba2e8ba2e9b56f1c030012d59dd18001eacf01d16f1c0000079745e3745d37d5d174603745d178e0180082ba2f1ba2e9ba2e8c06e8c02e9c00375e378e0374de378de378e0178864ba2f1ba2e9beae8ba301ba2e8bc700c00415d1915d174df574601746458060180078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 8 0xbc6f1bc6f1c06f1c06f10a159de380e020a301c0701bef01c0401c06e8c0405ba30110578de380e0380dd378e0178df17886ebef01c030105180e0380e03746036ae0380e03745da1e2e8ba2e8ba2e9b56e8ba2e8016e8ba6f1c030012d745d17400b745d174603805d1745d380082 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : wideChunk book at5 at6 0 40 8 0x2fbaa6fbbeee9c02fbc03000b57ddd174601805d180601745f6192b3c06f103d745677ddf77de000f300bc6f1bc70006578e0380de37dde380e0380e038086ebc701ba6f1bc70007980e0180df780832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 8 0x178df774de378e0203df77885ac02f1c0701c03000797de217ddf77ddf77d846c8b01bc701ce301c0701c0701c0701c9441645805f78000c0cb22beefbbeefbbeefbc03000b5b10beefbbeefbbeefb0937de037881e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_56 : wideChunk book at5 at6 0 56 8 0xc8b00c03100519160378dd3805e378de37881178de21e322c0701c06fbbec1e64578de378de378de38060016afbbc701c06fbc0701c070101f01c043c62174de20460378de380df604dd380de37880d788a0bef10bc6f1c42fbbec235d3885d37481174dd374de374864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_64 : wideChunk book at5 at6 0 64 8 0xce2f1bc6fbbc6e9bc710bc6f1bc43762174de380e2b8ae0180e0380864c880560174de3805e378e0378de216b00bc6f1c540a06578de374de39c62b78de37885ac8afbbef00c0301ba2fbbeefbc00375e380df780e0380e0380e0204e0380878 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_72 : wideChunk book at5 at6 0 72 8 0xbc6fbc02fbbc6e8c0301be301ba300c02e8c004b6018060180028bef10bc6f1beefb07974e2174dd374de374846bc6fbba6f1bc701032f1bec2d60180601805d1746017de0180064bc70002c0f5df778de37401580e0380de380df18087c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_80 : wideChunk book at5 at6 0 80 8 0x2e8c0701ba0146217de217ddf60303cbef10c03100518060178df778e000f2e8c0300c001460180601746017de0180050c0301c0300051d7dde378dd18081b80de380df180872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_88 : wideChunk book at5 at6 0 88 8 0x300c430003d805e378e000a300c0300c02e8c02fbc03000b58000ac88056017460007b22c031003d915d17401e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 8 0xc02e8ba300c02e8ba2e8c002d000e0002800700bc701bc70006574601805d17460180846c0300ba2e8ba300c0423601745d1806018083c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_104 : wideChunk book at5 at6 0 104 8 0x300ba2e8c0300c041e60378df77de0380e0380850ba2e8ba3000518000ac00055d1745d174e000cae90158000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_112 : wideChunk book at5 at6 0 112 8 0x2e8c02e8ba2e8beee8c02e8b0efbba03c5d1915d174601805d1805d007e4574078c8b1002974645745d174601746018005ac88056018001f80601886018060161e017d80d8008cc0300c4300c000fc0300c03000c97de218801e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_120 : wideChunk book at5 at6 0 120 8 0xc0300c02f1c030007980601805e3806000f2e8ba2e8ba2e8c0300c0300ba3220dd74601805d18060174602142e8c0300ba2e8c02e8c0428645805e39c6038060211ae8c0300ba2e8c0300ba3010b574601805d174601805d19c05a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_128 : wideChunk book at5 at6 0 128 8 0x42cfacecfb3ece06f805d17460180832c0300c4300c0300c03000a18062005300ba300c0300ba30108d80601805d3805d180046ba300ba2e8c0700ba300ba2d6ba3010f174601805d174601745d3805d18086e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_136 : wideChunk book at5 at6 0 136 8 0x300c0300bef00bef00c002846b3b3ecfb3acf06f1ba007e0378e0180e038060180e0216ae8ba300c0301ba300c02e8c043260180dd17882800185d174019 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_144 : wideChunk book at5 at6 0 144 8 0x300bc700c0715c0750c03000b5805e380e038060180602142380601745d180601745d1745d009873ba2e8c0012051805e374603746038060014300bc701c0700c02e8ba0284f000480ce45805e39c6018083c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_152 : wideChunk book at5 at6 0 152 8 0x300c0300c02f8c0300c06f1c0300b0f00b0f00c06fbc0300ba301026e8c04786018001f8060161e2180601806017de2020b00c000fc0300bc6e902300c02d6c0300bc6e9c0300ba310ba2f11a5885d3788118060374de3885e37886ec0300b0f00c02f8c0300c06f1c0300b0f00c02e8bef00c02e8c0407ba3011e18060180601a160180601916018006ec8b01bc700ce315ba301c0701c0701c0750c944b5d180601745d174601805d180864 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_160 : wideChunk book at5 at6 0 160 8 0x300c0300c0300c0300c54286017401407af1c02e9ce300cdc1e601805d174601745f17467b806701bb00ba322ba700c02e8ba300c003264402ae8ba2fbba2e8ba300ba2c3beee80dd745d174603745d180dd3805d00a60374082 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_168 : wideChunk book at5 at6 0 168 8 0x300c02f1c030006574601805d180e01805d16b602192e8ba2e8bef00c02e8ba301c02e8c02e8b5b0112d74601805d17460180846ce2f1bc6fbc02e9c034a0a1745d18060174601745f174671806701e2e8c0300ba2e8c0300ba3010b5805d1915d374601805d1746018006e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_176 : wideChunk book at5 at6 0 176 8 0xc0300b5b00bc700c00236018060161de38060011ae8c0300c02fbc0300c02e8ba2e8c02e8be301c0300ba300ba2c3bc7011cd80601806018060180846c000b02980601805d3805d180046c0300bc700c00196018060174e018060180601745d180078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_184 : wideChunk book at5 at6 0 184 8 0x2e8c0300ba2e8c030108d8060161e01805f18060180de38060161e01805d17de01805d180819746023c300ba2e8c0300ba2e8ba2e8bec32601806018060180601805f616b00ba300c02e8c041e6018060174dad8060180601805d37460020ae8ba2e8bef00ba2e8ba301c02e8be2e8c02e8b5ae8c045a5d1745f780601745d174603805d174e0174587808a0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_192 : wideChunk book at5 at6 0 192 8 0xc000562b80e0380e0380de380e0380e0380878c56e8cfae8051a769580df77ddf77ddf614300c000a5e37de0174e7178de380050c02e8c000f60174e4578de38003c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_200 : wideChunk book at5 at6 0 200 8 0x2e8ba2e8ba016ba2e8c02e8ba3000dd6ba3000336ba30003380e94052e8cfb4a05414601a702a07b01bc40a601805d180028 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_208 : wideChunk book at5 at6 0 208 8 0x1805d18001eacee8c000f474cba345047806980b59f67e9767846c07000298000ac02e8c000f60174e4578de38003c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_216 : wideChunk book at5 at6 0 216 8 0xcfb01bef3d0641967b78e6fa76959be038283016b4ebc41903d9c433e05725d4725c5325c9418c9439e0002ae8beee805c145f77de0007a7a600f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_224 : wideChunk book at5 at6 0 224 8 0xc00055d180e0180828c0700c073d051805e2052f1015805e380e0380032c040560180014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_232 : wideChunk book at5 at6 0 232 8 0x301c0701c0701c06e8c0700c06c30dd745d174035806017460374603805d161dd180896c0300c02f1bc6e806ae8b3ee8016e8b3f01b384b5d1745d1745d17460374603805d1745d020ae8beee8ba2fbc0300ba2e8ba700c0300bec46601745d1745d1806037460380601745d020ae8ba2e8beb00c02e8c0701c02e8b0f011058000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_240 : wideChunk book at5 at6 0 240 8 0x7300c000ce017ddf77de01805f778e01805f776df77ddf77d8a0c0300c0300c0300c0300c0300c003756602ab3bef20c030106c1e5f780df607b38beefbc06fbbeefbbeefbbeefb0dd9c6857ddf7a0df77ddf77ddf77d86e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_248 : wideChunk book at5 at6 0 248 8 0x401160180024841facecfb3eceb3c21420f04167d6767d9e10a2017e0f5f77d83b7ddf77ddf77ddf77ddf77d887c0701d1701c0701c07010a1a65f77ddf77ddf77ddf77ddd17d8357ddf77ddf77d8aae60380019 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_256 : wideChunk book at5 at6 0 256 8 0x180e001381ebef00beef109b0009701093000c9805d3915e378e000f300c0300c0300c02e8c02fbc03000dd745d1746000a3780601806000b6b308ee8c00144374838118458b62d8b04c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_264 : wideChunk book at5 at6 0 264 8 0x2e8ba2e8ba30009c2f08d9c601805d1805d0176001305aba342ba3000b8280942d0a166037dde3800561560380e03808481487ec0300d0700c0300c03000a02d60378e0180028bef00beef109b01c0301c042d5d374dd3745d378e0374850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_272 : wideChunk book at5 at6 0 272 8 0x300ba34ebc436c002d08d60695455553d4c0e2baa033aaaa8a981c6001a86978866195e214850c0300c0031c0300c03000c300c003764580de3806718ae0380e0380ea192878ba6e9ba6e9bc701ba6f10a1805e38062b80ea180046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_280 : wideChunk book at5 at6 0 280 8 0xc02e8c000f5d007014ba00d0298060180685806018064580600192f1c0301c0700c041e601806000de01806018060016ae8c002f03d9e85d545541b54f53046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_288 : wideChunk book at5 at6 0 288 8 0x300c000a6019f5d180028c0300cfaf1051a15e380dd17886f80e0380e02192e8c0300c02fbc0300c02e8ba300ba2f8c0700c02e8c02e8b0ef1c046e5e380e0180dd18060361e0174601745d18008cc0300c0300c0300c06f1c0300c0300ba300b0f00c02e8c02e8c006960180014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_296 : wideChunk book at5 at6 0 296 8 0x5e38060380e018060380850ba300c02e8ba2e8c0300ba3010c9cc02fbbef3e05b80601a101ec0300bec380dc1960180df778e000cb00c0300c0300c041e5e380de37de0380e0380850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_304 : wideChunk book at5 at6 0 304 8 0x1fc0300ba300ba2e810f00ba2f8ba03b0fb7403d746002187a1d0841420e037dde3800801fdd17c60380e0380e03808721f0a7c0300c001dc0300c0300c0300be300c02e80f44b4f000f00cdf7805f778877806037c075808738060020b00c0300c0300ba300c02e8c02fbc030010580df7805f778e9980e0380603806037c60180896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_312 : wideChunk book at5 at6 0 312 8 0x2e8c004403d088767d6625d9f67042ba020bc44bc00420790449b3eb3b3ece07302cf122b3b3ece0738009424de22408f7887c14300c0300c0046b5b00c0300c0045c0300105745d1745d18007822046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_320 : wideChunk book at5 at6 0 320 8 0x301bc6fbbc700c0701c0701c06db0dda5f7806018002ec0300c0300c02e8c02fbc03000c99df77ddd17ddf77ddf77ddf7806001d3000cb01beefbbeefbbeefbbeefbc043c6017460180028ba300ba04cc02e8beee8ba2e8c02e8bb44161805d17ddf77ddf77ddf78060180074 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_328 : wideChunk book at5 at6 0 328 8 0x5d180e03745e20cb0011c4fc0700c044e08d805d1805d17de000f2e8ba30003d144dc02e8c0017e0378df778e0180e0380e036d864db4abeefbc02e8beefbc0300beec3c0300111806018060180601746017de018006e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_336 : wideChunk book at5 at6 0 336 7 0x2e8acefbbec23c001e4bbeefbba022c001cdd17ddf780028c0301c02e8c06fbc042349c0300c0012df77ddf627028917ddf7745f774039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 343 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_32) (wideChunkSafe sound6 g5_40)) (appendSafe (wideChunkSafe sound6 g5_48) (wideChunkSafe sound6 g5_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_64) (wideChunkSafe sound6 g5_72)) (appendSafe (wideChunkSafe sound6 g5_80) (wideChunkSafe sound6 g5_88))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_104)) (appendSafe (wideChunkSafe sound6 g5_112) (wideChunkSafe sound6 g5_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_128) (wideChunkSafe sound6 g5_136)) (appendSafe (wideChunkSafe sound6 g5_144) (wideChunkSafe sound6 g5_152))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_160) (wideChunkSafe sound6 g5_168)) (appendSafe (wideChunkSafe sound6 g5_176) (wideChunkSafe sound6 g5_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_192) (wideChunkSafe sound6 g5_200)) (appendSafe (wideChunkSafe sound6 g5_208) (wideChunkSafe sound6 g5_216))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_224) (wideChunkSafe sound6 g5_232)) (appendSafe (wideChunkSafe sound6 g5_240) (wideChunkSafe sound6 g5_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_256) (wideChunkSafe sound6 g5_264)) (appendSafe (wideChunkSafe sound6 g5_272) (wideChunkSafe sound6 g5_280))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_288) (wideChunkSafe sound6 g5_296)) (appendSafe (wideChunkSafe sound6 g5_304) (wideChunkSafe sound6 g5_312)))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_320) (wideChunkSafe sound6 g5_328)) (wideChunkSafe sound6 g5_336))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 343
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x300c0300c0300af300c02fbc0300c0300c02edba300c0300c03011a5745d174577745d178e01745d1745d974e01745d1808aaba2e8ba2e8ba2e8ba6e8bb2e9ba2e8ba2e9ba2ecba6e9ba6e8bb6e9ba2e9ba2e9ba2f1beee9ba2c3ba6f1b60af601806016b60180e01806016b6018060180601745d1746017460034b01ba2f1c06e8b5701ba701ba6d5beef1c0700beeedc06fbbaf01c046e60380de37d801805e3805f76dde380e0174e03745e374dd3805d1808dcc02f1af2f1bc6ebba6f1bc6ebbc701b6f00bc700b5af1bc701bc6eb1b980601805ad80603806016b601806018060180601740aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x300c0300b0f00bef00c0300c02e8ba300ba301ba30015580601806015e601805d3806018060176dd180601746022d300c0300c0300b0f00c0300c0300c02e8ba2e8c0300c02d6c02fbba3001cd806018060176e01805d380601805d1745d9806017ddd180601740d2c0300c0300c02e8ba300ba2fbc0300b0f00baee8c00556018057980601805798060174e0180601806015e5f7806017460234b00c0300b5b00c0700c0300c02d6c0300c0300c0300ba2e8ba2f1ba3001cd806018060000e0380601806898060180601805d1745d1805d1800d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0xba2e8ba2e8ba2e8ba6e8bb2e9ba2e8ba2e9ba2ecba6e9ba2edbb2e9ba2e9ba2e9ba2f1beee9ba2c3ba6f1b60af60180601805ad806038060161e01805ad8060180601805d1745d1805d1800f0c0300c02bcc0300bef00c0300c02edba300c0301ba301169806018060001de380601800058060180e018060176dd18060032300c02bcc0300c030000b00c02e9c0700c0300c02edba300c0300ba3011cd8060180587806018060180601805d17460174603746017d8bec0300c0300af300c0300b0f00be301bc700c0300c0300c02e8c02d6c0300ba300b5ae8beee8c02e8c0301c04002d180601806017d601805d3806015e5e380601805db74601800be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0xc0300c02d6c0300c0700c0300c0300c0300c0300c0300bc700c04696018060180e01800098060180e0180601805d1806017c601788c8c0300c0004c0300c0300bef00c0300c0300c0300c0300bec5f601745d1745d1805d1805d174601745d1805d1745f574df7746017ddd174df5805f780118ba2e8ba2d5ba300ba2e8ba2e8ba6e9ba6e8c02e8ba6e8bec5f5d1745d980601745d18edd1805db74601745d1745d174601745d1745d376601745d1805f774601745db7460057b00c0300c02c3c0300c0300c0300ba2e8ba300ba2e8beb00beee8c006e5d1745d15ddd1745e3805d1745d1745d974e0174587745d1808c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x5e378de375dd378de375e0378e0180d7978de380db778de378e0378e01800f0ba2e8ba2d5ba2e8c02e8ba301ba2e8ba2e9c02e8ba6e8ba2e9ba3011b9745d174567745d1745d1745f7805d1745d3745d15ddf7745d1800d2c02e8ba2b3ba2e8ba6d5c02e8c02fbba300c02e8ba300bb6e8c02fbba2e8c02e8c02e801301c009b6038060374e01745f76adf78060374dd17ddf77de01748b4c0300c0300c0300c0300c0300c0300c02e801c4b6018060002828e035f602dd7805d775dd375dd78060374dd175dd175d7780e016b5d3808e9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0xc06e8beeecbc701bc6f1ba2e8c06e9ba2e8bef01ba6e8ba701c0400c04735d1745d1745f5745d180de374dd17c5d1745d1745d3745f574dd1745d174dd1745ad7d5d3745d3745d38080057ae8bb6e8ba2faba2e8beae8c06e8ba6fabb2e8ba2e8ba301bc6e9beae8ba2e8ba6e8b56e9ba2c3ba6e8ba6e8ba6e8b0cbe5d374db1745d3745ab74dd180dd374dd3745d359dd374df774dd3745d36add3745d180918c02e8ba2b3c06e8ba6fac02e8c02e8ba2d5ba2e9beb00ba300ba2e8c0300ba300c06e8c02f1c009b60375d55806038058780e01746037d6038058780e03746037dde380df762e0380e0375dd380dd380940c06f1ba2fac06e9b56f1c02f1c06f1bc738c0301ce2e9c0301c0301bc701bc70120980603805f778e038057980e0378dd17460380e0380e0380e020060374df5808fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0xdc8b0102ef1c02ebc06fbc0701aaaf10f980dd607601805e380d5580e0161e0380e0161e0380dd006df778e0380df762e038081575e0380e0250301bc701aab01bec0cbc722c02f1c06f1bc738c0338ce2e9c0301c0301c06f1c06f1c048c5e0180e7175dd77581375de3805d77dd8b805d7805d778e0175dd7758e0c000ace2ebc06fbbaeeb02700baef1bac08c02ebbaeaac02ebc02ebc06ebc0aebbaf01baf01bac9b5e378db778de375dd378de375de380db778de380db778de378de38081175de23eb00c0300c02bcc0300c0300c0300c0300baf00baf00bac5a60178de375dd378de38058778de3805e38057978dd778e036dde380de378e0378dd778918 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0xba2e8aeee8ba2e8ba2b3ba2e8aeee8bef01ba2e9ba2e8ba2e8beee8ba2e8c0301ba2e9c0091601806018057980601806015e601806018060175e018060180601800dcc0300c0300aa70107974dd3745d174dd374dd174df574dd17ddd174dd3745f7745d0008d2c0300c02d6c0301c0300c02d6c0300c0300c02e8ba2e8c02e8c00695d1745d1745f5745d17de0374dd16b5d18d5d1745d174e28065d3745d1745ab7ddd16add16b5f574df774dd174df60017cbaf00baf00ce300c02e8baee8baeeb0f175e0180e7175dd1805d761dd775dd778e0175dd16ae0175e0175de3805d7758fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x300c02f8c0300c0300af300c02f1ba700c0300c02d6c0300bc6e904b00c0300c02e8c02f8c0300ba300ba3002bd82df60882007dd7745d775dd775dd775e0175d78282f1bc6f1baee9bc6f1baf00c06bcbc701bc6f1c06dbbc6f1bc701bc7001cd80601806015e601805f18060180de3805ad5e6016b601806016b603805ad806015e601805d180601805d180579746025f2ebbc701bc6f1c06ebc0701c0701ba701baf00baee8ba301aef01c02d6ba7011f580601806015e601805f18060180de3805ad5e6016b601806016b603805ad806015e601805d180601805d180579746025f2e8ba2e8ba2faba2e8b56fbc06e9ba2e8ba2e8ba2e9ba2bbba6e8af2e8ba2d5ba6e8b56e9b56d5ba6fbba6e8ba6e8af0be5d174603745d37d5d1745d174601745d1745d1805d1745d380dd180603800f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0xc02e8ba2b3ce2e8ba6fac02e8c02e8ba300ba2e805f00ba300ba2f8c02e8c0338ba300bc700259805559c6038002d78d677885aba2e8ba2e805ee8ba2eb05ae9ba2e8ba2bbba2e8aeee9baf1cba2d6bb6e8ba2e9bac09ba6d8ba2e9baee9ba2c3baee8af0c36016b601806015e601805f18060180de3805ad5e6016b601806015e601805d175e01805d1808117460252b00bc6fbba6f1c02f1c02e9c02f1baef1bc6f1bc6ebbc6f117d806018060180567806015e60180e01806018060008e01806018002b800e6c030005300c0300c0300c0300acf00c0013c0300c0010c0300c006960180601805798060009e01806018060007e018060180601800c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0xaab22c0738bc6b3bc4235d17457780601745d159dd1805877460180dd1745d1745d17ddd1745d18060374e0043ae8c02e8ba2e8c02e8c02e8ba300c02e8ba2b3c02e8c02fbbeee8ba6fac02e8c0301c008c5d1745d1740319c5d3745d15ddd1745d774e01745d1556018001774e0039ae8ba2bbc0300ba2e8acee8c02c3ba300c06e8c02e8ba2e8ba2fbba2e8c0301ba70021d74601745d159e71745d37d5d174031805d1745d00bdd380601746019c60180600412ebc0301ce33805b0108d745d15de01805d174567746015e5d180555745d1745d1745d7745d1805d15e01574e0180122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0xba2e8ba2e8066e8ba2fbc06e9ba2e8ba2bbba2bbba2fbbaeaaba6e8b5ae8ba2e9bec0eba6d8ba2e9beee9ba2fbba2bc2f9745d178dd174d77745d00e5d1745d00ddd180de3745d3745d180dd1745d180600412e8ba2bbc0300ba2e806f00c06e8ba2e8ba2e8beee8ba2e8c02e8c06e9ba7001f574601745d159dd1555d1745d174601745d1745f7805d15e01b74e00372e9ba2e9ba6e8ba2e9ba2e9ba6e8ba6e9bc6fbba2e9acee9ba2fbba2fb1cd745f5745d174577745d180de374dd17c5d17d5d1745f5745d3745d1745d37ddd167d7774e0374dd174e020d15ec02e8ba2b3c8ae8ba6fac02e8ba018c02e8ba2e8c02e8be300ba2e8c0300ba300c8ae8c02f1c009b601745d159dd174033805d1805ad7460178dd1745e3745d35ddd174603745d17460180118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x2e8c02e8ba2face2e8ba6faba300ba2e8c02e8bb6e8ba2e9c0300ba300ce300c030021d7460180e71806020f2e8ba2bbc0300ba2e8ce6e8c02edba300ba2e8ba2e8ba2ebba2e8ba2e8c02e8af2e8ba700c0096601745d174601905e359de216b00ba2e8ba300ba2e8aef00c02e8ba2b3ba300af2e8c02ebba2e8ba2e8ba300ba2c3baee8ba6d5c02e8c02fbc00b45d1805d174601805d17456780dd174df5805d1805d174601805d1806037460178e0043ae8ba2e8072e8ba2bbba2fbc06e8ba6e8ba2e8beee8ba2e8ba301c0301ba7001f5745d1805d1745d1745d174577745d3805d16b601745d159dd1805797460175dd18060175dd380136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0x159dd38083b555d178e017460174dd17460003dd2283c0edf7a2dd180d67805d1805d180dd174dd18000c296e9ba6e9ba6aabc6b3c02f1014325d1805d1745f5745d174df574601745d1805d176dd1745d174e01805d180671806018060048ae8c0301ba300c041e5d374dd1745d174dd3745d174dd37460374dd1746382ab00c02c3c0300c02edc0300ba700c0300bef00c02e8c030017d74601745d19cdd1745d1745d1745d17de0174587745d1805d1745d3800e6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x300c0300acf00c02d6c0300c0300c02edc0300b5b00c0300c0300c0300c02e8ba2e8c06e8c02f1c00a05d180df778dd17d5d180dd374e03825e380df774e8d80e0380de378de239b00ba2e8ba300c06f1c0301c04325d1745d1745d1745d374de3825e378e0374de378de3788b4baee8ba338baeebba2ebba2e8c03000f1745d15de01805d1746737460176dd1805d1745d1745d175dd1745d17460174579745d3806004b300ba2e8ba300c82f1bcaf10b575d67805d1805d20f5d7745d774dd180082 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 8 0xc0701bec22beef1c06fbbc701ba6e8c06faba6e8c06fac0701ba6e8c06fac0701092e9c06e8b589b56780e41788477460211b00c0701c82aac0700b0f01c06e8c0701bec22c0701baee8c041fba301ba2ed1f5745d15de01805d1745677460176dd1805d1745d1745d1745d17403f745d17ddd1745d35ddd180e01745d38015eba2bbba2e8ba021ba020ba2fbba2e9aeef8ba2e8ba2e8ba6ebb16e9ba2bcba2e8ba6e8b16e9b62e8beee8ba6e8beee8af0c3601745d159dd1745d37d601805d17403f745d174df5805d18060374601805d1806037460178e004db00c02bcc0300c0300acf00c02edc0300c02e9c0300c0300c0300bb700c0300c02edc02fbc0300c02e8c03002bd805db80601805db805db8060176ddb74e01806018060180601746015e601805d1766017460176dd1805d1805f780172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_128 : wideChunk book at4 at5 0 128 8 0xba2b3bc6e8ba300ba2e8c02aaba4375d17d5d1745f574603745d3745f5745d1745d17d602115e374dd17d5d1745d37457774dd174dd174dd174e0213968bec23baefbc0700c02e8ba2fbba2fbba2e8c004b56780dd7746037460011ab304701baeebba30008d80df759df77ddf775e02135f762df608df77ddf7745f75ddd17ddd1768e6c0701c0701bec22c06b3acf01bec25c0701bef01c0410ba301086e8c06e8bb47d5f780df612df77ddd17ddf607df77ddf77ddf7745f6105d17ddd1768dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_136 : wideChunk book at4 at5 0 136 8 0xc0701bc700beeedbc701c06f1c0300c0701beee8c0300c0701ba301beb00c06d6c0701ba30025980601806016b60180601806016b6018060180601745d1745d1805e3800e6c06f1c06e8bc701ba6e8c06faba6e8c06fac0701ba6e8c07010a6e9c06e8b587d5e378e0380e0378e0180dad805e37c5e38085378de3806036b5d378e01805e374601805d18012cc0301baf01bef01c0725c02fbc96f1beefbbeee8c06fabeee8beed5beefbbeee9b56fbbeee9beafb28180dd17ddab78e0380de3745d180e0378dd3745d180e0374dd180e0380dd37d0fabc6f1c070109f01bc7010a2f1c1301092f1c52f1c06f1c06f1c06f106afbbeefbc06d6beefbb0f01c0701c04af601745d17d5d1745d36ae01805d011dd1805d1745f5805d1805db74601745d1745d1745d1805d16b5d1805d180168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 8 0x2e8ba2b3baeebba026ba2e8c02f10543c5d175d7780df778e0359e037d85580e037dd8b80e037d85b78e0380df762e0380de21605780e0380e0252ae8ba2e8ba2faba2e8b56fbc06e9ba2e8ba2faba2e8ba6eb0aae9ba2bcba2e8b56e9ba2d5ba70dba2e9beee9ba2e9ba2bc30d745f574603745f574df586dd1745d1745f58084b78dd3745d1745d37403774dd009dd380dd3745d37400455301c06fbba301baefbb16e9ba2fbaef01ba2fbb56e9ba2fbb56fbba6e8ba6fbba6fbba08c5d17457780601745d1795d1805877460180dd1745d1745d17ddd1745d17460180dd380118c02e8baeb3c0300ba2ebba2e8c02fb0f180601806015e601806018064d8060161e0180e0180601806018060380601806018010e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_152 : wideChunk book at4 at5 0 152 8 0x300c0300c02d6c0300c0300bc700c0300bc700c0300ba300ba06460175dd1746017460180601745d174e017460176e0180601805d17c5d639ae8ba2e8ba2e8ba2e9c06c5ba6e8ba2e8ba2d5ba2e9baee9ba2d6ba2e8b56fbbeee8be2edbeee8ba6e8ba6fbb14b45d17405d745d180601745d17ddd1745d1745d38060174dd1745d3745f639b00c0300c0700c02e80bae8b3ee8acee8b3ee8b3efbb385a5d1745d1745d3805d1745f7745d174601805d1745d15ddf77ddd3805d15e5d180104bef01c06fbbef01baeebc06ebbaeebbeefbbeeb3beefbbeefbbeefbbeea9beefbbeefbbeefb259745d175e0359dd775dd175dd1745d1746000a896 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_160 : wideChunk book at4 at5 0 160 8 0x341bc6fbc06cf0cecf0c2aab3ece0dd78de3a0de3885e38086980d9f9c61780d5580d9f80d9c2d310beefbbeefbb3ecfbac32bac2fbaeaabaecfbaece1559e019c5d775e0375e0175dd775dd6195d775df775dd775dd775dd618dd775d8a402e8c06fbba2e8c06e9bc701b5b01beef1c06a9c06e9c0301c04645d180dd780dd754dd7745d77457775dd375dd775dd775df77ddf775dd3805d78060043b0c06fbc06fbc06fbb1701bef01aa6ebbaeeb0beebbeeebbeefbbeefbbef0db0efbbeec5beefbbeebcaf0a8601806018060180601805ad7de03806018060180601746015e601805d1805f1745f761dd1805d180140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_168 : wideChunk book at4 at5 0 168 8 0x2ebc0338c0701c07010feebc06eb0f6eb0e70112d78e019c5e374de37887d805e378dd378e099c5e378e021e5e378e2b78de378de21c5e378e084b301c02ebbc701c0300c06fbb1700c06fbbaf01c0701c07010df01c046e5f61edf7808797de037dd8b80df780df7758657ddd77ddd77d87775df77ddf77ddf77dd8b7dd8b62df761d8657b01baef1c0701bc701b6f01c0701bec3bbc701baf01c0701b6f01c0701c0702c0701b148c5e21d5e38087380de21c60378e03815e375de21be0378e038158b80dd618dd775e0375e0380e0380e0452ae8ba2e8ba2e8ba2fbc06e8b5ad5ba2e8ba2e8ba7140d2e9ba2d5ba2e8beee8ba2c3b56e9beee9ba2d5bec36b54b45d78067175dd180dd7805d775dd775e01805d780e0175e0175e0175dd175dd61ae0180118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_176 : wideChunk book at4 at5 0 176 8 0x5e223de380e0380de380db778de3825b78a5e38088578e0378e037de037ddf77d88d80e036de0380e036ddb657b10c06c8b200b116a9a9ea60b51738baf01c0700baeebbac41baeebbaeebc06e8c06ebb6efbbaf01baf01bac7bdd778e0380de380dd780e0378e0375dd780e0380e0380e0380db780e02220f0bef10bc6f1bec43b203d02aa9c2aa60f1885d374e2174de2215e3645e21e671685e3855e3530aac42fbbeee8c02fbbeefbbeec8b22eb026eb106ebaa6ebc2aeba98697f78e021f60380df778e017ddd62060178e016b5f7806038058780de38006780e0380e021d6038093c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_184 : wideChunk book at4 at5 0 184 8 0x180e0175de380e01806037dd8b806018060380df7805d780e0380603808978060041301baef1c06e8bc701b6f01bef01bc701baf01c0301b5ae8c0701c0b01c04785e3815e38089b80de22660378e03815e375de225e0378e0362de380de3816037586b75dd780dd780e0380e0257af1c06fbbef01c0701c0701beec8baed0bec40bef12beea7beea61a578e037dde37de0380e03806037dd91758957d81d7dd537dd4f7dd4c37341c04490ff1603717c5b170b52700c02ebc0700bef00af301c030010efbbc6fbb6efbbeef1c0301beedbbeefbc06fbbeec5c06fbbec482a3a0e2174dd380dd374de223de21f5e364645685e353de3530be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_192 : wideChunk book at4 at5 0 192 8 0x2e8ba2e8ba2e8ba2e8ba2e8ba2ebba2e8ba2ebc02e8ba2eb17d75de3805e380dd780dd178e0378e02225d780e0180603805d1808d2ba300c02e8ba2f1c02fbbc6f1bac4e0f1745e38d5e378de378dd378e29745e3745f578dd378e2978e0378de380e0378e0b78de378922baf38baee8c0700baeebbaee8baef1baee8c06e8c06ebb5700ba2ebba3001e175de380e0378e0375e0380e0378e0375dd780e0380e0380e0380db780e0380888412ebc0338c0701c0700baf01baeeb1343c5e38067178e0178e0178dd174de38267178e0378e01805e374e0178e0178dd178de2266018012c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_200 : wideChunk book at4 at5 0 200 8 0x14f38baee8beeebbaed5baf00baed6baf00c0300bc700baee8baefabaeebba300c030022b78e0378df780e037dd91758a57dd557dd537dd4f7dd4c2d300c0300c0300c02d6c0300c06f1c0300c02bcc0300c02e8bc6dbc0300b0f00c0301c0300c02e8c04a05d780e0374e037ddd35de03745e37ddb77409d7d8917de03805f7806037ddb7805d17ddd17d92cc0300c0300c02bcc02d6c0300beebbc0700c0300c0300c02e814450c0300b0f00c02fbc0300c02fbb0c4fb7300ba2fb2f980601806016b601805ad806017de03806018060780601805d18288d806017de017c601805877de0161dd17d95ebc6f1c0701c06f1c06f1be301bc704c52f1c06f1c06f1c06f1b6f01beefbbc6f8c06fbc0701c070128175e7175dd180dd775e0175dd175de375e0380e0180dd77d60175dd175e01800fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_208 : wideChunk book at4 at5 0 208 8 0x1740b02be7175dd175dd6195d1745d774dab75dd77de0374dd775dd775dd775dd77590ead800aa2a62b75dd7805d76b5d775dd775e0175dd618e01805d775de3745d775901ba2e8ba2e8beae8ba301bc6e9ba2f8ba2e8ba2e8c06e8beae9ba2e8ba2fbba2e8b0efaba701ba6e8c0400be8af5d1805d1805d18060011aebc8ae8ba300baf01beee8c06e80dd80dd76ade380e0161e01805d1805d778e03805f761dd1808a78060380e018060041301c0701ba2fbbeaf1c8af1c06e8bc738ce338c0300c0300ba700c06e8c0300c00825d180e71805d7745ab74e0175e018060178e0175dd780601800c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_216 : wideChunk book at4 at5 0 216 8 0x338ba301c06fbc0700c52e8c5314ba2e8beefbba2f8c06f1ba6fbbeefbbef081f588603545502dd5554d4f5305ab79c5d77460375dd775e5d75dd775e01745e375dd175df57ddd774601806003defbc430016ad2162aaaa70aa9832601805e378d55950ae29d538554c1bacdd79c60175dd78060019dd02b06bbaf00ce2e8ba3011670116055c04375d77460380dd780e03740af740a954078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_224 : wideChunk book at4 at5 0 224 8 0x5d1745d1805f7805d180050baf38baee8c06ebbaf00baee8baf00baf00ba300baee8baefac0300ba300c0300209746019c5d174601808be142e8c0700c0701ba2e8178285d7800be2f62b75e01805d76b5d775e0375e0175dd61ae01805d775de3745d780904bc701bc6fbc0701c06fbb4aeb176fbaaafbaa6fba9efba985f6822e0b38b5558b62d8b850b980df780603800b57de017ddad7dde3805f7745f77d5f77ddd1805f75e5f77d901 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_232 : wideChunk book at4 at5 0 232 8 0xc02e8c0300ba2e8c02e8ba300ba2d6ba300ba300beee8ba6fac02e8c0301bec7d5d1745d1805d1745d1805d17c5f7746017ddd1800a0ba2e8ba2e8ba2e8c06f1ba6e8be2e8ba2e8ba2e9ba2faba6e8ba2e8ba6fbba6e8be2e9ba2e9ba301c06db2a974dd17460174dd3745d36add3745d3745d374dd174df774dd2300d2ba2e8ba2e8ba2e8bef01ba6e8b5ae8ba2e8ba2e9ba2bbba6e8ba2e8ba6fbb0ee9ba2f8ba6e8ba6e8beee8af0af60380dd3805d380dd1805f76b5f77ddd180601745f77d601805f761dd1800f0c0300c0300be300c02d6c0300bc6e9c0300c0300c0300bc700be300c0300c02fbc02e8bc4915e380e03806038a5e3a3df7846037ddf7805e37c6037de017de037d8dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_240 : wideChunk book at4 at5 0 240 8 0x2f1c0700c0464c0463bc6fbbeef1c06fbbc6f1c00505d1745d174601805d1745d1745d3745d3745d1745d1745d3745d3745d1800c83eae8ba2e8ba2e8ba2fbc06e8b5aedba2e8ba2e8ba6e818ae9ba2e8beae8ba6e8ba6e8b0ee9ba2e9ba2e9bec632bd805e380601805d0315d1545d1a45d1555d153e03530aaba2e8ba300c02e8ba061ba2e8ba6e8ba6e8ba2e8c02fb169805e380601805d030dd1545d1a45d1555d153e03530aaba301ba300ba2e8c02e8ba300ba2f8ba300c0300c02e8ba30019180601806038060180601805f180601805d18060174601800be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_248 : wideChunk book at4 at5 0 248 8 0xba2fbc0300ba2e8ba2e8ba2d6ba2e8ba701ba700ba2bcba300c03001b9745d1746000a2e8ba2e8ba300ba2e8ba2e8ba6e8ba2c3c0300ba6e8beefbba700ba2bcc00785d1745d1805d174601745ab74601745f620b00c02bcc0300c02bcc0300c0300be2fbc0700c0300c0300bef00c0300c0300c06f821d8060180601805f7806018060174601805ab745d1805f77d8bec0300c0301c0300beef1c02d6beef1c06fbc06e9c0455601806018060180601805877de0380601805798060180601805d1805f1745f7815d1805d17d92c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_256 : wideChunk book at4 at5 0 256 8 0xba300ba2e8ba2e8ba2e8ba2bbba2e8ba6ebba700ba2bcc0300c00695d7745d174601740d011ae8ba2e8ba2e8ba2eb1a2e9ba2c3ba2bbba2e8ba2bbba6e8aeee9ba2bbba2e8ba6e8ba2f8bb6e9baee9ba2e9ba2bc2e5745d1740cd74e01745d1745d1745d1740cf745d17ddd774e017457980601800faba2e8aeee8ba2e8aeee8bef01ba700ba2f8ba2e8ba2e8bef00ba2bcba2e8c0700ba30023175dd174603745d17dde374586336037dde232dd380603808beba6e8c02e9ba6e8ba2e8ba2e9b0ee9ba2e8ba6fb141745d1745d1745d1758cb74dd161dd15ddd174dd15ddd1745d375dd17c5db74dd774dd175dd15e136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_264 : wideChunk book at4 at5 0 264 8 0x1745d15ddd1745d17457780601745d1745d7805d15e5d174601745d1746003c2e8ba3001ac145d1745d1745d1745d635dd37458774577745d17457774dd15ddd374577745d174dd1745f176dd375dd3745d3745785cae8ba2e8c0069065aae8bec69beeebba2e8baebbbaef1baeebba2e8baee9bc700baee8aeee8ba6e8bc6ebbaef1bac99dd1745d180028c0300c0300c0300c0300b5afbc0700c0300c0300c02e8c02bcc0300ba300be2e8beee8c02e8c02e8c02bc2a9745d1745d174e01745d1745ab745d174577745d17ddd774e0174579745d1745d18060180122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_272 : wideChunk book at4 at5 0 272 8 0x300c0300c02bcc0300c0300b5afbc0700c0300c0300c02e8c02bcc0300ba300be2edba2fbba300ba300bef00af0b45d1805e207ae8c006cbc414601806018060180601805d3745db80601806018060161dd17460180601805d3745db8060174601745d16a954ba301bef01ba2e8beee9ba2e8bc700ba6e8ba6fbba2bcba2fb191745d180e0174832baee8c06ebbeee8ba2ebaeeebbaf01baee8ba2e8ba2e9baee8be2f1baeebc06ebc0702231805f180601805f1806018060178dd380601806017c6016b601746017c601805f180601746017c601805d1805d180172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_280 : wideChunk book at4 at5 0 280 8 0xba301c06ebbeee8baee8aeee8ba2e8ba2e9baee8af2ebbaefbbaeebba700beeeb209806016b60180601806018060378e0180601805ad7c601805d1805798060180601746015e601805d1805d18015eba2e8ba2e8ba2e8bef01ba6e8b5ae8ba2bbba2e8ba6eb1bae9ba2bcba2e8ba6e8ba2c3b56e9ba2e9ba2e9ba2bc2d1745d1745d1745d16adf780dd3745ad745d15ddd1745d37457774dd1745d174dd16add161d8774df774dd161dd3745785f2e8c0701bef01ba2e8ba6fbb62e8ba2fbba6f1c02e8ba2e9beee8af2e9beefb1f58060180601806016b601805f780e018060180601805d180579806017c601805d180601805d18057974600552e81b6ebba6e8c06e8ba3000b5745d1745d15ddd1745f780dd374587745d1745d174dd762dd3745d1745d37ddd17c5db7ddd174dd174dd15e15e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_288 : wideChunk book at4 at5 0 288 8 0x2e8ba2e8ba2e8ba2fbc06e9ba2d6ba2e8ba2e8ba6e8aeee9ba2e8ba2e9ba2e8b0ec3ba6fbba6e8b0ee9ba2bc2bd745d180e000a2ebba301baefbba2e8baebbbaeebc06ebbeeebba2e8ba2e8ba6ebba2ebbaf01baf01c088c5d1745d1745d1745f780dd3745ad745d1745d174dd15ddd3745ab745d174dd1745f176dd3745d3745d37457857ae8ba2bbba2e8ba2bbba2fbc06e8ba6e8ba300ba2bcba2e8c0300ba2e8c0301c00826018060180028c0300af300c0300af300c0300bef01c0300c0300c02e8c0300ba3001b9745d1745d1745d0368d974dd161dd15ddd174577745d3745d3745ad76dd17457774dd15ddd37457774dd174dd174dd15e186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_296 : wideChunk book at4 at5 0 296 8 0xc42ceb3c73196b3b3ece0a1745d03b5d03add380601746019a601745d03bdd18060175e0180067745d1805d03959f74122ba300ba338ba300ba2e81db00ba300ba32fba2e8ba2e81d2e8ba300ba300ba071ce2e8b3c915d780671746023ae02398e167864ba2e81d2e8ba2e8ba2eb1cee9ba2e8ba2e9bac32ba6bbba2e8ba2e9baee9aeee8ba6ebba2bcaeeebaf2bc2a9800e580601800e38060180601758e180601806015e6015e57980601745d618e015e601745d7745d6502e9ba2e8c02e9ba6e8ba6d5ba6e8ba6e8ba2e9ba6e8ba6fbba6e91bc6e5d180df780dd1745f7745d1745d174e03745ad74e017de03810c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_304 : wideChunk book at4 at5 0 304 8 0xc02f1c0300ba2e8202e8b3ee8c2ee8acee8b3f01b3855601806838060180601740fb740ed7459f745677459f9159c2fae8ba081ba2e8ba080ba2fbc06e8c02e8af2e8ba300ba07fc02e8af2e8c02e81fb01c048c5d03edd1745d1745d17de037458776dd1745d03c5d174dd03e5d1745d37ddd17c5db74df774dd03ddf77d8f457b00c02f1c0300ba079ba2cfba30bba2b3ba2cfc06ce15574601745d18060180601805d1745d1805d15e5f7745d37d6017de01745d1805d15e5f77d922d06ce1d6cf19ab3b3ece0a18060188601805d03c5d167dd03a5d159dd167e71670aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_312 : wideChunk book at4 at5 0 312 8 0xba300c02e8c02bbc02e8ba2bbba300c02ebc0300baee8ba300ba2bcc03001e17460174671746017460174601745ad745d1745d18060174601805d1805d1805d042e0180122ba300ce2e8c0301210236015e6018060042e0180601805d642601806018057980579805d18057980601745d61ae015e601745d77460057b00c0300bc700ba2cfba083ba334ba2b3ba2cfc06ce155806018060180601806017ddd167dd159dd03bdd033dd167dd7670d2ba2e8c02e8c0300ba2e8ba2e8c02e8af2e8ba2e9bef00ba300ba2d6ba300ba2bcbeefb231805e38060178dd040dd167dd0415d159dd167e03670aa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_320 : wideChunk book at4 at5 0 320 8 0x2e8ba2e8c0300ba2e8ba2e8ba2e8ba2e8c0300ba6e8ba488ba6e82246e5d043e018011167d9f59d9d67d9c1ba1f00c0300c02e8b3ecf1aab3b3ecfb38405d17459d67d9e34d676759e16ae8ba2e8c0300ba2e8ba6e8ba6e8ba2e8ba2e8ba300c02e8c50645d3745d1805d174dd374dd17460174dd174df774dd37490c2fae8ba31aba2e8ba300c02e8ba2e8ba31aba2e9ba2e8ba2e8ba2e8ba6e9ba300c02e8c508c6016759f678d159d9f67050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_328 : wideChunk book at4 at5 0 328 8 0xba301beee8ba301bc701b5b01beef1c06a9c0701c0701c0701c048a1b98059d67d67678d967d9c142e8ba2e8ba2e8ba2e9bc6e8b5b01beef1c0701c06e9c0301c07012286e5d79c5d77460375e0175dd7805d7745d18060175dd175e0174601805d18060180104baf38baee8c06ebbaf00baee8baf00c02ebba2ebbeb00c02e8c0300ba300c03002098059d67d9e35de567d9c142e8ba2e8ba2e8ba2bbba2e8ba2e8ba2ebba2e8ba2e8ba300ba2e8ba2e8c00785d17460180828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_336 : wideChunk book at4 at5 0 336 8 0x2e8ba2e8ba2e8ba2fbc06e8b5aedba2e8ba2e8ba6e81e6e9ba2d5ba2e8ba6e8ba2f8bb6e9ba2e9ba2d5ba6fb0d8b460180601805ad80601806017de03805798060180601805d180579806017460161e01805d1805d180140c06fbba700ba701ba300beebcbeee8beebbc0300beec3ba300c02e8c00735d1745d1745d1745f780dd3745ad745d1745d174dd15ddd3745ab745d174dd1745f176dd3745d37457974dd15e1688ec0300c0300b3eb3b3c6db3eceb3c3b4760046d9f67d6767d9d678588dbeeebc06fbc06fbbeee9ba2fbb56fbba6e8beed5bc700ba6e8bec8bbeefbbeefb2308b601806018060178dd045dd167dd167dd159dd167e03670b4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_344 : wideChunk book at4 at5 0 344 8 0xba2e823700c02e8ba2e8ba2e8ba2e8256e8ba2e925300ba2bcc0300ba0911e18060180601806018060180601806018060176dd1805db8060180601745f176e01805d1805db74df6502e8ba2e8ba2e8ba2fbc06e8b5aedba2e8ba2e8ba6e81f2e8ba2e9ba2e8be2edba6e8ba6e8b56e9bec9329580601806017c601805ad8060178dd3806018060180601746017c601805e3805f1806017460174600502e8ba2e8ba2e8ba2fbc06e8b5aedba2e8ba2e8ba6e81eee9ba2d5ba2e8ba6e8ba2c3b56e9ba2e9bec922957ddd180e037ddd3745f63e5f77de297d92774dd1745f77ddd3745f77ddf6495f77490e91c06fbc06fbc06fbc06d6bef0122b14c5089c52fbc5090bef141eafbbeefbbeef8beefbb0efbbeefbbeca95e380de37de0380df767dd647df6375f759df767df7670b4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_352 : wideChunk book at4 at5 0 352 8 0x300c0300252cfb3acfacecfb38325d1745d1745d1745f780dd16b5db745d1745d174e284cdd181dab745d174dd1745876add3745d3745ab74df64b968ba2e8ba2e8ba2e8bef01ba2d6bb6e8ba2e8ba2e9ba080ba6e8b56e8ba2e9ba2e8b0ed5ba6fbba2c3b56e9bec962d180df7746037ddf774dd17d9317ddd174dd17ddf774dd17ddd37ddf77d86c3c300b5b03c02d6c0301c02d6c0300c0300c0300c06f1c0300c0300ba3001ff00c02e8c02e8c00966016b601805ad7c6016b60180e0180601806018060180de38060180601746015e60180603805d180140c02d6c0300b5ac3c0700b5b00c0300c0300c0301bc700c0300c02e8c007ec0300ba300ba30025980e284be0380df64b60380df77de0180dad80e0178dd1806023fe0374601805d18010e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_360 : wideChunk book at4 at5 0 360 8 0x300c0300c0300c0300c0300c02fbc0700c0300c0300ba300c02e8c006e5d1745d1745d1745f780dd3745ad745d1745d174dd15ddd374579745d174dd1745f176dd3745d3745ab74dd15e168c0300c0300b5b00c0300c02fbc0700af300c0300c0300ba300af300c02e8c02c3c0300ba300ba30028180601805f1805ad806018060180de3806018060180601746016b60161df180601805d18060180603805d18015ebef01bef00c0714c06e8c02fbaf2fbbeefbba2fbc02fbbef00beec3ba300c02e8c008760178de378de3a0de3885e38093380d9f9c13580d6780d9f80d9c34b00c02f1c0300c02e8262e8b3ee8c2ee8acee8b3f01b385a601806004760180601805d04add167dd159dd167dd167d9d670c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_368 : wideChunk book at4 at5 0 368 8 0x2fbc0701c0301bef01ba300beed6beefbbeee8c0300beefbba2fbc02fbbef00beec3ba30024578e037de0180e2978dd1805f780df7745f7805e380df77460174600372ebce2ebba301baeebc02ebc02ebba2e8c02ebba300baee8baf00c02e8c0300c00825d1745d180601745d1745d1805d16b5d174601805d1745d37de01745d1805d15e6037d918ba2e8c02e8c0300ba2e8ba2e8c02e8ba2e9beee8ba700ba2e8c02e8b5ae8c02fbbec875d180df780dd1745f7745d178e01745d174df7745877dde36c0c8ba301bef01ba2e8beebbbc6fbbc6e8ba2f1c02e8ba2e9beee8bc6fbbc6d81e1745d1805d1745d1745f780dd174e01745d17460174579745d180601805d1805e38010e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_376 : wideChunk book at4 at5 0 376 8 0x2e8ba074ba2e8c06f10f2e9ba2e8ba2e8ba301bc6e9ba2faba2e8ba738ba6faba2e9c06e8b5afac06d6b58aa5d02c5d178e021e5d1745d380de380df7808e780e0380e0380e03808dcba2e8aeee8ba2faba2e8bef01ba6e8b56e8ba2bbba2e8ba6ebba2e8ba6fb0eee9ba2d5ba6fbba2c3b549bbef49b54b96018013d806017c5ac4ee0161e0180de24e601805875e13f806017c60161e0180de381601800e580601740ad80601746021d5d1809a4c0300af300c0300c0071c0300af300c0455c030027b00c0300c02ebc0300af300c0300c00540e49b6017c6018060038e01805e374871805f17c13b8060180601805e374e01805f1805f16b601805d18add178954bc6f1c0b00c0055c02e9bc438c0300bc6f1272e9bc701bc6f1c0470bc6f11e1805ad8060180579806017c6018060378e01806016b5864de018057980601745d780601746021bdd18094a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_384 : wideChunk book at4 at5 0 384 8 0x1745d1745d051dd1745d6515d3745d174577745d176dd375ddb74dab765d1745d37588374db1745d375dd37457975dd15e186ba300ba2e8ba300ba300cd2e8ba2bbc0300baee8ba700ba2e8ba077ba2e8ba6ebba2e9b56e8baf00ba2bcbaee82d1745d1745d17d5d1745f780dd3745d17414374141745f775dd36add1745d174df6205d3745d37ddd3745876a93f7dd576a986ba300ba2e8c02e8ba2e8b5700ba300cd2e8ba2bbba300baf00c02e8baee8ba6d5c02ebba300ba300ba2bcbaee82d1745d03b5d02cdd174d87805d17460180601805d175dd17487f805d04f557740faba2e81dae8ba301bc43eba6e8ba2e8b56e8ba301bc6e8be2d6ba2e8ba738ba6faba2e9c06e9ba2d6be89dc06abbe8b959bc7010fae9c02fbbc701c02f1c0075c0701c0701c049cc070119f745d1740e9745d15ddd17d8b1745d36add1745d1745d175dd1745d02bdd174d761ee017460180136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_392 : wideChunk book at4 at5 0 392 8 0xba2e8ba0a8ce2e9c02e8ba2e8ba2ebba700ba300ba2e8116e9c03001b97460174671745d37d601745d0545d180601745d174147745d39c5d1745d1805e38010ebaf38c0700ce0a2bc4235d778e0378e0378e038060380601805d7745d7745d7746037460380889746037460243ae8c0300ba2e8c0300c02e8c02e8c02e8b5ae8ba2aac030010ee8ba6fac02e8c02e829f01298965d17d5d1745d1745d180de3745f176dd0525d174dd1745d174e2974dd17c5d380dd3746038094a4db00c0300c4300c0300cfee8292e8aa2e805ee828ee8c2b38a9864621535a40b14554e1553050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_400 : wideChunk book at4 at5 0 400 8 0xba6e8ba2e8ba6edba6e9ba2e8c02e9ba2fbba6fbba4ac169805f180601805f1806015e601805e374e01806017c601805f180601805e3805f180601745f7745e2502f12aef1c0701c06f1c06f1be301bc704c52f1c04a5bc701bc701beefbbc6f8c06fbc2301c0701c04a05d174601746018060180601745d1805d1745f7746017ddd174df5805d1805d15e6037d918c0300c0310c0300c0300c42e82aae8aa2e8062e82a2e8a9f38a98695d174155745d180601745d1745d0525d18a601745f1745d174e2974e01745ad8a104c0300c0300bc700c02e82a6e8b22e8c2ee8acee8a9f01c245f5d1745d1745d1745f780dd374587745d174577745d3745d1745d37ddd3745f174df774dd17ddd15e140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_408 : wideChunk book at4 at5 0 408 8 0x2cf01c06e9c02e9c04a6bef00beed6beee8c02fbba2fbbeb00beefb122e8bec7c6018060178e01805e37415d7455174165745677454f80d4c2fae8ba300ba2e8ba2e8bef01c02e8ba300ba2bcba2e8c02e8be300c02e8c02e82c6f1c048c6018060178e018060180e01805e3805d056dd1545d0585d00cdd153e03530f0c02e8c06e8ba6fac02e8c02e8ba2fbc02e8c02e8ba300ba2f8c0700c02e8c02e82bef1c04915d17415d745d1745b77460380dd174dd1805d1745d1805d1805d15e5d18060380904ba0aaba2e8beae8beae9ba2e8ba2bbba2e8c06f1ba2f8bb6e8ba2e9ce2e9ba2f8ba701ba6e8c07012aca55d17415b745d1745b77460380dd3805d17c5d1745d1745f7805d1745d180e017457980918 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_416 : wideChunk book at4 at5 0 416 8 0x300c02bcc0300c00b7c0300af300c0701c0300c0300c02fbc0300c0300c07011f5806015e601806018016d806015e5f780e0180601806017de018060180e01808faba300ba2e8c02e8b5b00ba2e8c0300c0300ba300c0300126e9c02e82cc735d180601745d18060180601745d1745f7806017ddd174df5805d1805d05a6037d904c02d6c0300c0300c02f8c0300c06f1c0300c02d6c0300b5b00c0300af300c02e8bef00c02e8c06dbba3012a974dd1745d175dd1745d174d77745d374dd174df574df7745d1745d36ddd3745d35ddd380df77ddd25a94aba2e8c02e8c0300c0300ba2e8ba300ba0b4ba2fbc02e8ba2fbba2e9aef00beefb20980601806018060057e01805f780e0180601806015e601806015e601805d17de015e601745f762df77d94a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_424 : wideChunk book at4 at5 0 424 8 0x2e8c02e8ba300ba300ba300c02e8ba2bbba2e8ba2e8baee8ba300baee8ba6fac02e8c02e8af301baca06018060180161806018060174e01806015de0180601805db74dd9746018060180095745b180601805d374577745d75e17cc02f1c0300c0301c0300bc700ba0b9ba2cfba0baba01cba2cfc06ce1b9745d05cdd1745d05c5d17de03805d17c5d1745d1745f7805d15e5d1745d180e0174579746024b300bc700c0301c0300bc6e8ba0b8ba2cfba30bba01bba2cfc06ce1a5745d1745d1745d7805d1745d1745f7805d16b5d17de01745f7745d35de0174601745797ddf64b2e8ba301ba2e9beae8ba2e8ba2fbc02e8ba2e8ba300ba0b7c0700ba2e8c02e82db01c048c5d180601745d175e01805d1745d1805d15e5d17de01805d17ddd174d77805d3805d15e6037d92c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_432 : wideChunk book at4 at5 0 432 8 0xc02e8ba2e8c02e8ba300ba2e8ba300ba300ba2e8acf00ba300baf00c02ebba2e9beb00ba300ba2bcc06eb2a980601805f780601806017459f7417b74567741437459f75d9c32300c0300c0301c0300c0301ba2e8cdae8b42e8282e8c4ae8aa2fba986e601745d174601745d15de01805d17456774601685d1805d7745d1746017458775dd174dab805d1805d05e5f775968ba2e8ba2e8ba2e8c06f1ba6e8be2e8ba2e8beae8ba6e8ba2e8ba6fbba6e8be2e9c06e9ba301c06db281745d1745d1745d180de374dd17c5d1745d17d5d174dd1745d174df774dd17c5d380dd374603745ac50300c03002eb00c02bbc0300c0300ba6c3c0300c0300c0300c0300ba700ba2e8c008260180601805e3805d1645d05ddd19a5d159dd153e03848b4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_440 : wideChunk book at4 at5 0 440 8 0x2e8ba2e8ba2e8ba301bc6e8be2edba339ba2e8ba2faba6e8beae9ba2e8ba2e9ba2e9ba2f8ba701ba6e8ba701300b45d174635745d180601745d17467374601745d174e2974e01745ad8a0dcc0300bc700c02e82fee8aa2e8c2ee8aaae8a9f01c24555d1745d1745d1745f780dd374587745d174577745d3745d1745d37ddd3745f174df774dd17ddd15e140c0300af300c0300c0085c0300af300c045fc0300c0300c02ebc0300af300c0300c005e134916017c6018060042e01805e374899805f18060180601805e374e01805f1805ad805d1805f1806017462b7460057af1c02d6c030017f00ba6f113300c02f1ba6f1c06f1c06f1212f11a5805ad8060180579806017c6018060378e01806016b5865f601746016b6018057980601745d7806017460225dd180172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_448 : wideChunk book at4 at5 0 448 8 0x2e8c02e8ba300c0300c02e8c02e8ba300ba2d6ba300c0300ba2e9c02e830c78619837de01746017409c13ae8ba2faba2e8aeee8ba301bc6e8be2edba31aba2e8ba2fac06e8beae9ba2e8ba2e9ba2e9ba2f8ba701ba6e8ba701308be5e37898578de378e0174e2978de38098178e0378e2978e0378e0378de380e01a3904ba2e8ba300c02e8ba2e8ba2e8beae8ba2e8ba300ba2f8ba2e8ba714ba700ba2d6c50875d1805d19c5d174df5805d174601805d1745d1745d3805d1745d174601746003eae8ce2e8c02f106580601745d180601805d1805d1745d1805d16b5d1745d180601745d174df5805d1805d181dd060936 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_456 : wideChunk book at4 at5 0 456 8 0x33dcfb01beefbbeefbbef3cb4aeb312ebaaaebaa6eba9aeba9c645d180601746000caf1bc6f1c02e9c52f1c06f1c06f1bc6f1c06f1bc700155745d174601805d1745d1745d17d5d1745d1745d174601745f1745d174e2974e01745ad8a122baf38baee8c06ebbaf00baee8baf00baf00ba300baee8baefac0300ba300c03002097460174601745d1805d16b5d174601745d174df5805d1805d17d8d2ba2e8ba300c02e8bc6e8c02e8be2e8c02e8c004b5d1745d1745d17460378dd3745f1745d1745d174de37d5d3745d1745d37ddd3745f174dd174dd174e036d954 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_464 : wideChunk book at4 at5 0 464 8 0x2e8ba2e8c02e8ba300ba2e8ba2e8ba300ba2e8c0300c02e8c02e8ba3001cd745d18001ec7c02e8c06e8ba6e9c06e8ba0c8baee910180df6635d178de378e0062dd1746037d60378e03745d180dd378e03745f5745d380de380de38093687c00c7aac1ec5b16c5b170b10f78e9578de378de378de378e02636035583b556035460353e03530daba34ac033dc00c5aa2aaaa2a6a9ea60f1745d1535515555154d4d5385a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_472 : wideChunk book at4 at5 0 472 8 0x300c0300c0300c0300c0300c02d6c0300c0300c0300c02d6c0300c0300c02c3ba2e83208c60174601745d06403cbc701bc700bc4ccbc701c0701c04c9c0301c0701c0701c045f5d174601805d1745d1805d1745d1745aa65e017498b741982fb00cf4cbaa0caaaaa7aa2a60b5957ddd775dd775dd7805d175dd775e01805d75e5d77598975e0180600392e8ba2e8c0300ba2e8b56e8ba2e8ba2e8ba2e8beae8ba6e8ba6e8ba2e8c00c91f5745d1745d1805d1805d1745d7745d1745d1805d1745d1800be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_480 : wideChunk book at4 at5 0 480 8 0xd3c02f2ac6ebbaeebba2eb34831601805d1746018060174601745d174601745ad745d174601805d1745d37d6017460174607741a24dae8ba2e8ba2e8ba301bc6e8be2edba339ba2e8ba2faba6e8beae9ba2e8ba2e9ba2e9ba2f8ba701ba6e8ba701340b45d1745d1745d1745d17419f745d17419d745d1745d1805d17460034ae8ba2e8ba0cfba2e8ba2e8ba0cdba2e8ba2e8c02e8ba2e8ba3001a57599c66dd775dd775dd775dd775dd175d7775dd175dd1768bec0300c0300c0300c0300bb6e8c0300c0300baed6bac556018060178e018060180601746018060178df174601805d1800c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_488 : wideChunk book at4 at5 0 488 8 0xc0300c030035300c0300c02e8d32e8b3ee833ee8b3ee8b3f4bd2c69601805d1801a78060174601745d174601805d1745d1805d161dd1745d36ae017460174579741ae4db00c02bcc0300c0300c0300c0300c02ebc0300c0300c030017daf58dd78060174600112f1bc6ebc02e9bc701342f1c06f1c06f1bc722bc6f1c005a47600699ad55e2d8b62f8b0588e35300356f233acfb3eceb3c316a6015899b55e2d8b62f8b058 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_496 : wideChunk book at4 at5 0 496 8 0x2ebce2e8c02ebc06f108d8060175dd38a1b60f342baeebbaee8ba6ebbaeebbaee8ba2ebba2e8baeebaf05a5d775dd3809b575dd7745d774dd7745d174dd175dd174dd1745d175dd75e0f0d1ba300c02e8c001d5d17457780601745d159dd1805db74601745d1745d1741ad745d1745d1805d1745d37460048afbbeef9d373a36712a9ea60b5745d04add1745d17469980601745d1741ab805d15e5d1745d1745d1745d06c0fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_504 : wideChunk book at4 at5 0 504 8 0x37ee8c073ebef00ba2e8c52facf4cbc0714c52e8ba2e8ba2e9c16e8be2f1c1701c531437b403709a5d77460375d53745d775d8b75dd780dd775dd1745d775dd77c5e375dd775dd781104baf38baee8baf01c04235d79c5d77460375dd7805d7745d780dd775dd77d5e375e0175dd175e01800f0ddd2b01baeebbaeebc02ebbaf01baf00ba2ebbaf00c0300c00635d79c5d775dd1805d780dd174064ce338ce338ba325beb003774eba2f1cf4cac0338ba342c0300ba300c02e8c0300c03253709169575e9d8060375dd7805d775dd7805d775dd7805d75e5d7758c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_512 : wideChunk book at4 at5 0 512 8 0xc02fbc06e8c00195d77460375df7745d175d7775dd780dd7745d1745d174dd7745f178dd780dd780e0443aebce2ebba2f1baf01ba0285d79c5d77460375dd7805d7745d7805d7805d7745d77d601805d180601746018060043b00c02fbbaefbc02ebbaf3e0b57de037de0180e017ddd1805f77ddd1805f7745f77d601746017dd877ddf63c300c02e8baee8ba2e8c02ebbace00dd9ede26fd51541bb5554f5305a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_520 : wideChunk book at4 at5 0 520 8 0xe5c0701c00e3bc72233314c5300c04e1bef00bc6f8c0747c50de1a1745d180e01549c9789c6142e8ba301c02f138c1e5d174603805d20cae8ba2e8ba2e8ba2fbc06e8b5aedba2e8ba2e8ba6e82fee9ba2d5ba2e8ba6e8ba6e8be2e9ba2e9ba2e9bece22bd745d1745d1745d174de3745ad80df778e0374e0228300c0300c0300c0300c02d6bef01c0300c0300c0300ba300af300c02e8c02f8ba2fbba300ba30026d745d174601805d1745ab745d1745d1745d1745d174dd174dd174600708e6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_528 : wideChunk book at4 at5 0 528 8 0x300c0300c0300bc700b5b00c02f1c06fbc0701c07011558060178e016b5e37ddad78de37de0380e0223300c02f1ba700be300c0300c02e9bc6e9bc6e9ba4505d374de378de374de36ddd374dd378de378dd378df5749c774de374de374de380e0374de37892cc02fbba300382e8c0023601789cd5454d5555153d4c16ae8ba338c0300ba2e8ba2e8b56e839b00ba2bcc02e837f00394646018060180601805f18060180de3806018060180601746016b601805f1806017460180601746017c5d180154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_536 : wideChunk book at4 at5 0 536 8 0x2e8ba2e8ba0e9ba2d5ba301bc6e8be2edba2e8ba2e8ba6f1b6ee9ba2e8ba2e9beee9ba2f8c06e8ba6e8ba701b6cb4601745d1805e38083cc0300c0300c02f1c02d6c0300bc701bef01c0701c045560180df774e017c5f778e016b60180dd378e037d9c980dd380e0234b00ba2e8ba300acef1c04286016759e7456767d9f67050c02e8ba2e8c02aaacf00c070139c3760153551555518954f53050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_544 : wideChunk book at4 at5 0 544 8 0x2f1bc6f1c06fb3bf01ba6f1bc6e8c02f1be2f1bc6e8c02f1be2e8c0301b5ae8c02f1be08c5e378e0380e0378e0378e0980de37c62178e0378e0378db780de380df780df77dde37c60380e0380e0380db657b00c0300c02e8c02e8ba0eaba300c02e8c0300c02fbba300ba2d6ba2fbc0300ba2e8ba6fac02e8c02e8af2e8becb46018060180601801db805e378dd0775d0765d167dd010dd167e03670dcc0300c00edc0300c0700c0700c02e83aee8aaee8082e8c5ae8c5afbc5c735d1805db80601745d0765d1741d780601745d17ddd1805d15e5d17de0174579745d174d77805d1805d15e5d17d968c0300bb700c0300c0300c02bcba300bb700c02edc0300c0300af2e8b5aedc0300c0300af2e8bb2e8c0300ba700bb6e8bacc360180601806017c60180601805e378dd0755d074dd155dd00fdd153e03530f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_552 : wideChunk book at4 at5 0 552 8 0x2e8baeebbaeebba2e8baf01ba2ebbaec3ba2ebbb2ebbaeebbaeeb3daebbaeebbacf521d58dd775dd775dd7805d775dd775dd775e0175ddb75e01740be8ec06f13c8f4aac23a9ea6aa031476038860380e0380e0380df6789e7555f755df753df7535f7540d0c0701c0710c8b01c0701c06fb3c322aa2fbaaafba9efba9afbaa0696017ddf780dd7805f77ddf77ddf774df778e01745f6756037ddf77ddf639b38c0701ba301bacf23c6fbbc701ba301beaf1c0701bc701c0701c046e5f7911e17ddf762df780e0375df77ddf774df77ddf677dd17d9d37ddf77d8f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_560 : wideChunk book at4 at5 0 560 8 0x301c04d4c0701c0701c0700c04edbecf9b3ecfbec25beecfbeecebeecf1cd805f669e01806000f3e2fb3deebaf2ebbef00baf00c02ebbaeebbaeebbaeebc02ebbb6ebbaeebbac7c5f77ddf77ddd7795f77ddf77ddf774df77ddf7745f6765f77ddf77ddf639ab1baeebbaeebbaf00baf01c02ebbaeebbaeebbaee8bacebba700baeebbac785f77de037ddf775df77ddf77ddf7745f77ddf7805f75e0b4bef01bef00beee834afbbeefbbeee8beefbbef00beebcbec5f6018060180601806018060380601805d78060176dd774dd1758c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_568 : wideChunk book at4 at5 0 568 8 0xd63ceebc82b3c0300ba2e8beee8beee840ae8c004f60269e01805d18003cc02fbc06e8c0701ba300c02fbba300beed6beefbba300c02fbba2fbbeb00ba300beebcc06fb259fc806007c2038b62d8b62f8b062fd402f1c04f73ff1609b16c5b160d91c7e59f67d6767d9d6784ec07013f8fdc0701c0701becfbb3ecfbeeb3beecfbeecebeecf1917d9f87ddf7759f37de037d9ab7ddf77ddf774df77ddf677dd17d9dd7ddf77ddf67d10e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_576 : wideChunk book at4 at5 0 576 8 0xbc6f1c0700c06e9396f1bc701bed0a42701bc701c02f1be301ba6f1423001e180a0e835e380e036de037de0178df180e0380e0380df7805f778dd780e0180dad8090ebc6f130af1bc700ba6fbbc6f1c0505bc714bc6f1c06f1c005f5d180e0380df77dde37de017de037de037d88cbc6f1c06f1c02e9bc6f1bc700bc701bc6fbc02e8bc4555e380de37dde378de380e037dda575a097dd557dd537dd4f7dd4c34b58f4ba2b3c02e8ba301ba2fbba3000ed1d806018060167a0759d9f67d9d67876 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_584 : wideChunk book at4 at5 0 584 8 0x2e8ba2e8ba2e8ba2fb3c301ba2d6bb6e8ba10eba2e8ba50d432e9ba10bba2e8ba6e8ba6e8b0ee9ba2e9ba2e9bed062e580dd180e03805d3745d17d95974dd174de374dd1745d37de036ddd37d8e6c02d6c0300be300c02d6c0301c0300c0300b5b00c0300b5b013bef1c0300c0300ba300af300c0301c02d6ba3002d178e0378dd174de37460178df1805e3805d1805d1800aabc6f1bc700ba6fbbc701bc6e8c06fabc6e8c06f1c52f1ba301bc7001b974dd17460174dd3745d3745d174dd174df77ddd374dd37d0beba301c06fbbeefbbc6e8c06fbc06fb0f180de380de3805d380de37460178e0378dd180df5805e37c5e380de374601805d18010e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_592 : wideChunk book at4 at5 0 592 8 0xbc6f1bc700ba714bc701c02f1c0714c06f1c0700bc701ba6f1447001b980e0378e0178e0378e038060180de380e0178df180e0178d8632301c5110bc701c06dbc0701bef01c0701c02f1ba300c06e8c02e8c006e5d1745d1741e580601745d16add1745d17d5d174dd174e01745f1745d1745d1745d1745d3745d3805d161a1457ae8ba2e8ba2e8ba2fb3c701ba2d6bb6e843ae8ba2d5ba2e9ba2e9ba2d6ba2e8b56e9ba2d5ba6e8ba6e8ba6e8ba6fb424be5d178df578de378e0374e01745e3745f5745d1745d174dd3745f0735e378de374de378de28412cc0300be300c02f8c0300c0300bc6e9c0300c02bcc0300c02f8ba300be300c02f8c0300ba300be300c02e8c02e8c00b95d1745d17464580601745d1745d1745d3745d3745d1745d16add1745d287dd3805d17c6008392c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_600 : wideChunk book at4 at5 0 600 8 0x300c0300c4300c0118ba10eba2a8ba2aaba2a8ba2a7a9aa617d805e3806458023086d508bd515554f53082bc6f1bc6f145af1c0515bc70143301aa11444f01aab01a9f01a986960180601805ad8058780603805ad80601806018060180de380601806017460057e01805d1805d180140c06f1beedbc0300c06d6bc6fbc02fbbc6e8c0301be301ba300c02e8c00735d178df578de378dd3805d178dd17d5d1745d1745d374dd18a5e378de380dd374de378de28892cba2e8ba2e8ba2e8bef01ba2d6bb6e8ba2e8ba2e9c5112ba6e8c0ee8ba2e9ba2e9ba2c3ba6e8ba6e8ba6fb440af5e380dd378e0178dd1805e37c5e378dd1805e37c5d1806036b5d1800dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_608 : wideChunk book at4 at5 0 608 8 0x300bc738bc6f1ba301c0300bc6e8ba6f1c1338bc700bc6e8ba300ba300c02e8c0300c008c5e378de378e8378e2178e0289603546708e6035560353e03530c8c0300c0300b5b00b0f00c0700b5b00c0300c0300c0301bc700c0300c02e8c00b1c0300ba300ba3002818a6037de037de0378df7806037de0180dad78e0178dd1806037c60374601805d18010ec06fbba301beefbba6e8beed5beee9ba2f1c02e9ba2fbbeefbbed1b1b9805d174567745d174df580601741e974601745d1805d1745d1805d1805d1805d18060174601745ad7460055300ba2e8acee8ba2e9b5700c02e83cee8c02e8ba2aac02e8c02edba300ba2e8ba2e8c02e8b5ae8c02e846ae8c00b4601806018060087d508cd515554f53078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_616 : wideChunk book at4 at5 0 616 8 0x5f774601745d1805d180050c0701ba700ba701beee8c02fbb5ae8beefbba300c02e8beefac0300beec3ba30020980dd7745d780e037ddd3745f77d5f77ddd3745d17ddf774dd17ddf77d89e3c301beee9c02e9c06e8c02fb2d2fbbeee8c0300beee8beed5c0300beec3ba300ba0826006be0374600905d180050c3bed1fba2e81441d47b01c06e9c02e9c06fb476fbba300beee8beefac02fbbec50ba2fb1b780dd7745d780e0374dd17ddf57ddf774dd1745f774dd17ddf6278d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_624 : wideChunk book at4 at5 0 624 8 0xc0701c06fbb6f00c06d6c06fbc02fbbc6e8c03012df01ba300c02e8c00735d180df780dd7805d780d63746017dd797ddf774601746017dd877ddd17ddab806017dd87746017d940ba300ba2e8ba2e8c02f1bc6eb480375d1745d176dd1745d17de0374df5745d1745db745d174dd15ddd3745ab745d174dd16add17c5db74dd174dd16add37d97cc0300c02ebc06fbbacf6ba301c0300beee9ba2fb2d6fbbc6fbb6ee8beed5ba6e8beed5bc700ba6e8c06fbbed22c06e9b56fbc06e9beafbbec4f399745d1745db76dd1745d176df67b603745ad76dd1745db745d174dd091dd36add17c5ab6e5d1745d3745ab745f176dd3745d36add161daa90dd36adf6279eac0300c0300c0300b5b00c02fbc0700c0300b0f00c0300ba3002d300c02c3c0300ba300c02c3c02e8c02c3ba3002d1745d1745d1745d17de03745ad6add1745d1745d37457774dd16add1745d3745d161dab74dd174df6915aa9095e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_632 : wideChunk book at4 at5 0 632 8 0x2e8c0300ba300c0300c0300ba2e8ba300ba2d6ba2fbc0300beee8ba6fac02e8c02e8af301bec96601806018060180601805f780601806018058780601805d1806018060161e01806016b601805d094e018060057b00b5b03b1f00b5b00c0700b5b00c0300c0300c0301bc700c0300c02e8c00b7c0300ba300ba30026d8060180601806016b6018058780de3806018058780601805d1805798060161e01805d1805878060161dd180587746025f300c0300c0300c02d6c0300bef01c0300af300c02d6c0300ba2eb4a300c02c3c0300ba300c02c3c02e8c02c3ba3002e5805ad806016b58791e03805ad80601806018060180de38060180601746005b601805d1805d180136ba30035f01ba30049ee8c002d6037ddd7805d780a4d80dd1805f76b24b7da497ddd180601745f76ae01805f761dd180118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_640 : wideChunk book at4 at5 0 640 8 0x178e0380df778df780e0380e0380df7695d698df6155f754df7545f7530e6ba2e8ba2e8ba2e8b56fb3e701ba2d6bb6e8ba34cba2e8ba6e82e2e9ba2d5ba2e8ba6e8b56e8b0ed5ba6fbba2c3b574fba6fb4c0cd6037ddd180df77ddd3745f6975f7745f774dd17ddab7ddf774dd17ddd37ddf77da5e43b00c02f1c0300c02e84bae8b3ee8c2ee8bcae8b3f01b385a5d1805d1745d1745d1746017cdf694dd775a4e25ae8c02e8c00f8c0300ba2e8ba300ba2e8ba12dc02e8b0ee8ba2e9aef00ba300ba2bcba126245741ef745d1745d18025b80a5375dd692882965f780603805f775d7980e015560295df6955d16b5f77ddf77ddf77ddf754df77ddf77ddf6945f77ddf69215d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_648 : wideChunk book at4 at5 0 648 8 0xc0300c030044f00c0300af30050b00c030023f00c0300c02ebbaf00c0300c0052ba141c0300c02bcbaeeb502ebaf2bc2f980601806018027167a7f67d6767d9c1e300c00fec03004fae84dee8b3ee8acee8b3ee8b3eceb385a601801fb8027c9b59e9ed9f59d9f67078c02f1bc6f1bc53cbc7014eef1c0535c06cf4e939c06b3c06cfc06ce1b9745d1745d07e601805d1745d1745d174dd174dd1745d17412b745d174a71805d17c601745d099936ba2e8ba2e8ba2e8becfbc06e8b5aedba2e84dee8ba2e94d935ba134b56dcba2e8ba6e8ba2c3b56e9ba2e9ba2d5ba6fb4c8c360299a6580e037da6180df7806037c5f7806036b60380e037de017dde26c60380e0180dad806036b140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_656 : wideChunk book at4 at5 0 656 8 0x2e8ba2e8ba2e8ba2fbc06e9ba2d6ba2e8aeee8ba2e9bad4aba2d6bb6e8ba2e9ba2e9ba2c3ba6e8ba6e8ba6e8af0b44633ec02fbbeef1beefbc02fbbc6a8d36ebaaaeb526ebc4aeba9eeba9872de378e0178de378de37dde380d5180a9575a9180d5580d4f80e1234aebc0117d2ae8c06ebbaeeb52700baf00522ebbaf00c02ebc0700baee8c02ebba2ebb5700c02e8c02ebaf300c00b445afbbc701aa146aa2aaaa6a7a9836de378de378df778e0364602a3dd6a2e035560353e03848b48adf7805f77ddf77ddf7545a575a8975d5575d5375d5175d4c31e8d8022975d5180dd775e0175e00a2dd775a8975dd775dd775df775d537ddd775dd775a8775dd76293f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_664 : wideChunk book at4 at5 0 664 8 0x9edd775dd1801ff80aab805d1746001de7980a58a962c16e2d8b62e166fbc02fbbeeaacd95454712a9ea60dd802777ddf77da57692a0165535454c1e2ebc013abaeeb54f0154aebc0551c015053f0153b0115580601802738060098e01806015e6018029b61e018060180601806015e60180600a660174600a5e018014aba2e8ba2e8ba2e8bef01ba6e8b5ae8ba2e8ba2e9ba2bbba6e8bb6e8ba2e9ba2e9ba2f8ba6e8ba6e8ba6e8af0af5d78023375dd180dd775e01805d775e01805d7745d18060175dd1805d7745d77d601805d1805d75e60180154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_672 : wideChunk book at4 at5 0 672 6 0xba2e8ba2e8ba2e840ce8ba6e8b0ee8aeee8ba2bbba2e9ba2e8b5aedba2e8aeee9ba2bbba6e8aeee9ba2e9ba2bbba6e8af0c360180601806018023580600811cf805798060180579805877c5d1806018060180579746015e6015e601746015e5d18017cc0300c0300c0300c0300be301bc700c0300c0300c02e8c02d6c0300ba300be2e8beee8c02e8c009b5d78027f75dd77460175e026cdd17460020ae8ba2e8acee8ba2bbba2ebba2e8ba6e8ba101ba2e8ba2e855b00ba2e8ba6e8c00826009f5f77da0096e9aab2ab8954f53078 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 678 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_128) (wideChunkSafe sound5 g4_136)) (appendSafe (wideChunkSafe sound5 g4_144) (wideChunkSafe sound5 g4_152))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_160) (wideChunkSafe sound5 g4_168)) (appendSafe (wideChunkSafe sound5 g4_176) (wideChunkSafe sound5 g4_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_192) (wideChunkSafe sound5 g4_200)) (appendSafe (wideChunkSafe sound5 g4_208) (wideChunkSafe sound5 g4_216))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_224) (wideChunkSafe sound5 g4_232)) (appendSafe (wideChunkSafe sound5 g4_240) (wideChunkSafe sound5 g4_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_256) (wideChunkSafe sound5 g4_264)) (appendSafe (wideChunkSafe sound5 g4_272) (wideChunkSafe sound5 g4_280))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_288) (wideChunkSafe sound5 g4_296)) (appendSafe (wideChunkSafe sound5 g4_304) (wideChunkSafe sound5 g4_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_320) (wideChunkSafe sound5 g4_328)) (appendSafe (wideChunkSafe sound5 g4_336) (wideChunkSafe sound5 g4_344))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_352) (wideChunkSafe sound5 g4_360)) (appendSafe (wideChunkSafe sound5 g4_368) (wideChunkSafe sound5 g4_376))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_384) (wideChunkSafe sound5 g4_392)) (appendSafe (wideChunkSafe sound5 g4_400) (wideChunkSafe sound5 g4_408))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_416) (wideChunkSafe sound5 g4_424)) (appendSafe (wideChunkSafe sound5 g4_432) (wideChunkSafe sound5 g4_440)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_448) (wideChunkSafe sound5 g4_456)) (appendSafe (wideChunkSafe sound5 g4_464) (wideChunkSafe sound5 g4_472))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_480) (wideChunkSafe sound5 g4_488)) (appendSafe (wideChunkSafe sound5 g4_496) (wideChunkSafe sound5 g4_504))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_512) (wideChunkSafe sound5 g4_520)) (appendSafe (wideChunkSafe sound5 g4_528) (wideChunkSafe sound5 g4_536))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_544) (wideChunkSafe sound5 g4_552)) (appendSafe (wideChunkSafe sound5 g4_560) (wideChunkSafe sound5 g4_568)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_576) (wideChunkSafe sound5 g4_584)) (appendSafe (wideChunkSafe sound5 g4_592) (wideChunkSafe sound5 g4_600))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_608) (wideChunkSafe sound5 g4_616)) (appendSafe (wideChunkSafe sound5 g4_624) (wideChunkSafe sound5 g4_632))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_640) (wideChunkSafe sound5 g4_648)) (appendSafe (wideChunkSafe sound5 g4_656) (wideChunkSafe sound5 g4_664))) (wideChunkSafe sound5 g4_672))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 678
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0xc0300c0300c0300c02f8c02edc0300ba300bb700c02edc02edc02e8bb2ecba300032e8bb2e8af300c02e8bb2ec01700bb6e8c000bba2e8b2ae8bb300bb6e8c02e8c02e9b9d13601805d1805977de0180df6016018060375d8b80e0161e0380e0375d8b80df775d5178df77ddd180dd374df780df76ddf77de037d9a4c02d6b5aa8c02d6c02d6c0300c02cbc0300be300c0301bc700b5acbc02d6b0ec7c02d6c02d6b0ec7c02d6c0300b5b00c0300b0f00ba300b5b00c02cbc0300ba2e7c0300ba301006e8c012760180601800158060004e018060161ddb546015e5d77de0165e0180601805978060165e016b6018059780597805d1655957459575dc580601745ab6561d80597745d75cdd16ae0165dd175a58c0300c030002300c0007c0300c02cfbb6cfc02c3baefbc0300c0300c0300c02cbc02cbba300b2f00c0300b2ecbb4ee8baeb9c02cbc02e8b2acaba2cabaebcba2bbc02cbba300461745d1745d0035d1745d16add802dd16add77ddd374009745d1745d174595745f574dd1655d3745d1655d174dd5755d3755d75ddd37459774e1b7459574dd174dd174dd75ca26b9efbbaefb00eebbec02baefbbaec5b2ac8beec5baeb9beee7b9eebbeee7b9ee7b2ee7006ebb9eb9baebbbaeb9baebbbaeebb16d8baed8baebcbaeebbaec5ae6d3baebcbaed5baeb9baeeb4b18060180601806000060161df16d60161e01805d77de01806018060165e016b601805d1805978060165e0165d9780597805d175d778058765d8f8057980601745d75cdd180226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x2e8bb2e8bb6e8ba2e8ba2e8ba2e9ba2ecba6ecba2edba2edba2ecbb2b3ba2edba2ecba6f8ba01aba6cbba6eaba2e8ba6e8c76e9ba2ecba6ecc1017ba2edba6e8ba6e8ba6ecba2edbc6e7ba6bbba2edbc6eaba2ed53d805d174601745d15ddd1805d1745d174601745d174dd374dd1805d0075d374e1b745d7746017403374dd17460175dd65f2e8ba2e8ba018ba2e8ba2d5bb017ba2d5baefbba6e805ae8ba2e8ba2e8b2ae8beae9ba2caba6e8ba2caba2e9baaeaba6eabaebbba2cbb2ae9c36e8b2ae9ba2e9ba2e9baeb944d8060165e0180601800118060165e018060162dd77de01806018060180551805d78060180601806018060003e01805d1745d1805f761dd1745ab805f7746007d30005700c03000530004ecbac700c02e2b62fbb6301c0300c030004300c02cbc02cb032a8c02fbb2b01c0300c0300c0300b2ee8c000ac0300ba006c02e8bec03ba300ba30044d8060180601806018060161e018058775df780601806018058780601806018060180601805d1745d180601805d1745f58060161dd17ddd1801c2c0300c030002300c0300b581204700b5afbc0402c0300c030004300c0300b580faa300b5afbc0700c0300c0300c7300be2e8c0009c02d5c02e8b6f0dba30dbeec3ba2fac0000ba300489806018060180019806018001f806018060176dd375e01806018060180601745d1746018001d745f7745d16ae01746018001b75dd1805d1805d7759d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0xc0300c0300c0300b0f00c02c3baefbc0300c0300c0300c02cbc02e8c02cbc0300af300b0ed6c0300af2e8c0300af300c0300af2e8c02bcba300ba2eb08cf5601806018060180e0161e038058780e0161df7805798060380e037ddf775d51788437ddf780de378df780df76ddf77de037ddf666b00c0300c0300c0022c0300af300b2f00b9c21c02cbc0300c0300c02d6b2ee8c02cbc0300b2f00b0ed6c0300b2ee8c0300b2f00c0300ba300b2ee8b2b00ba2e70810460180601806018003f805878057980597805d77de01806018060165e016b60165e018060165e0165d978059780597745d78058765d8d8059780601745d75cdd762e0165dd175d728eb00c0300c0300c001ec001dc0300c02bcbaefbc0300c0300c02cbc0300c02e8b9eb9c0300b2f00b2f00af300b2ecbba2ebaef00c0300b2f00ba2ebae700b0ebcb1f00baecbb1700475745d1655d1745d174567745d1655d1745d15e5d77ddd174dd1745d174035745d77460174597745d1745d1805d374e1b745f7745d20c60174dd1746017de007d2e8ba2e8acee8ba01cba2fbba2e906f00ba2e8ba2e8c76e8ba300ba2e8ba2e8ba2e8c02e8ba2e9ba6c3ba6e8beed5ba6e8ba300bef00b54dc5d174601745db745d00d5d1745d18edd1745e3745d174d77805d176dd1805d1745d174601805d174567805d174e017c5d1745ab805d774dd174577745d174dab805d3745d1805d775dd174dab805d165df780294 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x2e8ba2e8bb6e8bead5acee8ba2fbc0429ba6fab602eba2d6ba2e8ba2edba2fab542dba2e8bef01ba6fab62e1ba2d6ba2aaba2edba2e8ba6e80aee9bfae8be2e8b0ee8b56e9b0ee8b56e9ba2e9b56e8b0ee9b56e8059545d374dd3765d2165d374dd77dde386dd35dde37485774dd574dd974dd574de3755d37d5e374dd35ddd3755e35ddd75cdd3655d559de375de3755d3655e374dd762dd3655e375d728eae8beae8beae8beae8ba2e8b2ae8ba301bc6e9ba2f8ba2fab2ae8b56e8beb01b16e8beae8beae8beae8b56e8ba6e8beae9ba2e8ba2e9ba2e8b2efaba6e8ba6e8ba70109d0e5cf7ddd75cdf6155d77ddd77d85375d737ddd6145f762dcf555cf58dcf73dd773dd773d7373d537384f75d7975d7375d7975d775cd9375d7975d775cd9375dd775dd775d8b75d7375d8b6c59375d7375d8b6c5c375d72acae8ba2cac0300ba2e8acee8c02bcba2e8b56e8c02bcba300beee8ba2e8ba2e8096e8ba2e8b2aebba2e8ba2e8bef00ba2e8beee9ba6e8ba2e9ba300c00f0601745d159dd1745f7745d213601805d1745d0125d1745d1805d1805d1745f7746017460161dd1745ab7460161dd1805d37de1b745d36ae0174001745d3746017403d80e0186e008eb00ba2e8096e8ba024ba2e8ba2e8ba6bbc02e8c02e8ba2ebba300c02e8ba2b3ba300bb6e8ba2bbba300bb6e8c02ebba2e8ba2bbba2e8ba6d5c02e8ba2e8b2aebbaee8ba6d5c02e8b2ee8c02e8076fbc01406018060180587805ad5e58f805ad80587805f7805878060180601805ad805ad80587805f780e018060181e017c60011601746000fe016b5ad805ad8058774601745ab80001746000f244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x2e8ba2e8b56e8bead5aaae8ba2e9b56d80eae8b5ae8ba2e8b0ee8beae8ba2fbc06e9b56e8b5ae8c6ae8c6ae8ba2e9c5035ba71aba303ba2edba2d5beec3ba2d5ba6fbba6faba2c3ba6d5bec024c5745f7805d75e603745ab75e03745ab745f780dd35de037dd8b8060375e037ddd780e03556017dd9178e017ddf7556017de017de037ddb77de037de037d9eaba2fbb9efbc0039c52e7c06ebb9ee70e300ba2cabaee8b9ee8b2ae7b9ee9b2af1b9c01b9ee7aab00b9eb1baefbb9ee7baeebb9ee7b22f1b9c30c02e7b9eaac02e7c02e7c06e7bbee7b9f01b9f01b9d3b6f7ddd75e5f61b5d77d86b75df775d737ddd762df762dce1a5cf685d77ddce19dcf73d917386575d7975d735cd5575d7975d7375d7975d7375dd775d8b5cda775d7375dd75cdd762dd75cdd762dd75ca7cc02dbc02c3c02cbc0300c0031c0300c0f00c0301bc700b2ecbc02cbb2ed3c02d6c02c3c02cbc06c5bc401c02cbc02cbc0300c02cbc02e8bc430c0300b2f00c0301c0300c02e8c051d5d386dd5555d3765d386d7758dd386df75ddd386de386e0978e0974df586d6774dd374dd386df75ce0378e1b74e1b78dd37d61a16dd374de37485978dd3655e374de374de374de374de37483178df615280ba6e9beee9b6301ba70dba6e9beef1b6301ba6d5bc701bec29ba301beeebc0701c06aaba2fbaa6f1ba2fbba2fbbeefbacf01bef01beefb37174dd374dd974e1b74dd3765f76560378dd37d61b70dd374dd374de374e1b78e1b74df578dd374dd378dd374dab86dd35de1b78dd378e1b74dab78dd378e1b7d85f78df6145e386de386e1a17262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x2e8b56caacee8b56e8aeee8bead5acee8b56bb106e8b56fbae6e8b56e9b56d8ba2e8ba2bbba2faba2e8b56fbae701ba6d5ba2d5ba2e8ba2e8ba6e80fee9ba03eba2e8ba6e8b56e9b570dba6e8ba6e8ba6e801d4a5d1745d180dd16adf77457780dd16add1745f774d7780dd161e037de037ddd77de0359de57dd9e1edf77ddf76ddf77ddf77ddf77ddf77d9b8ba2e8ba2e8102e8b2ae80fee8ba2ebbeee9b3ee8af2e8ba2e8b2ae8b2ae8b2ae8ba6caba2cbba2e8ba6ebae6e9b2aeac3ae8b2ae8b2ae9baaebae6e9baee9b2ae8b2eebae6e8b2d1d60167e0161e0165e018060181e018007d806017387b8059765d538059765e015e60165dcf5ce0165e018060165e0165e0165e017460165e01805d18059780597805d1805d180230ba6e9bab00c02e9ba6f2ba700af2e9c02fbba6e8ba6e9baee9bc6f8ba2e9ba6e9ba6e8ba6d5ba2fbba6e8ba6d5bc6e9ba300ba2e8ba00e37174dd374de57ddd3745d36add3788797460174dd3745d3745d3805d374dd174dab74dd1805d3745f761dd3745d374603805ab745d1740766e300c0300c000ec03000ef00c0300b0eedaa300b0eebbef00c0300c0300c0300b2f00b5ae8c02cbc0300b2f00b2f00ba2cab2ae8b2aebaf300c02e8b56cab8700af2e8baeb9ba2d5c02cbba3004c5745ab655557458774579745f56ad55745ab76dc1745ab7ddab5e5c1745ab74dab5ddd1745d15ddd17d5d1745ab7dd7380dd36add16add1745d1745d21c86d74dd018dd1745d386dd174df774dd174df601a8a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x301c06c5c0701b9ee711af1bc701c06e7c06fbb1701bef01bef01c06fbb1700c06d6c0701bef01ba300c06d6b9ee8c0301b5b01ba300c06d6ba300c06d63d578e016dde3805ad78e0165e0180601805d3806078060178de378dcf74de380de3545e380db778e0378de380db778de378e037887b789aec02d6c02d6c02d6c0300c02cbc0300be300c0301bc700b5acbc02c3c02d6c06c5c02d6c02d6c02d6c0300c02c3c02e8c02d6c0300b2f00c02e8c0300c02e8c0445ba30043980e0380dcf78de380e0180dcf80df762e037de03806036b60380df7806036b5d1806036b5cf745d1806037460180d97805d18019ac02d6c0300c0300c02cbc0300be300c0301bc700b5ad6b1f00c0300b5ac311300ba300b5b00b5acbc02d6c0300c02d6c0700b5b00c02cbc0300ba300c0300ba300b2ee8c01136018060180597806016b601805ad80587805f780e0161d978058780601805ad61df7805878060165e0165e018060165dd18060180601805d18059774595805d17d88684b00b5b00c02d6c02d6c0300b2f00c02f8c0300c06f1c02d6b5ac7c02d6c02d6c02d6c0300c02d6b0c42c0300b5acbc02d6b0ec6c02d6c02c3c02d6c06d6b1700b5b00c02cbc0300ba2e7c0300ba3010c2e8c054a5d16add1745ab745f7745ab74dab6c05d745d1745ab745f5745d17de0374dab745ad7463574635745d174dd0205d38d5d181dd16add16add3795d16add3745d36add161dd36add004244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0xba6e9ba6e9ba2e9ba2aac06b3c02a90f174601745db745d1745d77460174579745d1805d176dd1745ab745d1745ab745d175df7745d36ae017459774601745d180601745d159e0174601745d1745d37d60174601746008c2e8ba2aaba2e8b2b00c02e8ba31aba2e8b2ae8c02e8ba2e8ba2e8ba2e8ba2e7ba300ba2cbba2e8b56e8ba2e8beee8ba2e8ba2e9ba2e8ba6cac02e8c02e8c00fa5d1745d1805d1745d1805557ddf78060359de225b00c02d6c0300af300c02f8c0300c06f1c02d6b2f00b5b00c0300b5b01c02d6c0300af2cbaf700c02f8c02c3c02e8bc44bc0300b2f00c02e8c0300c02e8c02cbba300425806015460180597806018060181e0180597806038060180601806018060173e01806018058780601805f7806018060165e0180601806001f601805d1806007d300aa2c3c004ab5ac6c0300c0049c0048c02e7c0300b2f00c02bcc0300c02cbc0300b2ee711ae7c02cbc0300c02e7c02cbc0300c02cbc02e8c02cbc0300ba3000c6e8c010e6017c5f023e017c6017c6018060181e01805e380607805f1805f1805f180601805978060178dd3805f181e016b6017c5e36de017c6017c6017c6016b601746017c601805d1805d180244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0xba2e8c02e8bb6e8ba2b3ba2e8baefbba2e9b5700ba2bcba300ba2e8ba2e8c02e8c02e8ba2e8ba300ba300bb6e8ba2b3c02e8c02fbba2e8ba6fbba2e9beb00ba2a8ba300c0700461745d1745db7456620567745d17de021add37d0b62d5d1545d02cdd1745db740b1745d17de0374df5745fd740a5745db7409f745d3545d17c5d161dd1555d361df7555d37ddd36ddd00fdf76ddd004a76b9ee8c02e8af301beeaaba301bec35ba2e8c06ebb1701ba2bc15f00c0701beeebc07011470013aa8bc700beefbacf00bef00beefbc06fbb6efbbef01bef01becff5d3746017c5d374e01805d1805db74dd174dd3745d3745d174dd359dd174dd175dd1748ad75dd378e1b745d3745d22add3745d3745f7745d3759ccba054ba2e8bb6e814ee8ba052ba2e8b9c51ba6e8ba2e8ba2cab284dba2e9baae8b5ae8bb6e8b2acaacee8af2e8b2ae9af2e7aaae8b5aedba2e8ba6e70d2e9baae8ba6e7ba6e8b9ee8b2d275d1745d176dd0285d17409f745d17389d74dab74579745956509b745db745d174d95745ad65099745db7459565567745977459574d9773d55745d174dce19dd36add5875d165dd373dd3655d165dcf715d165a94c02d6b5aa8c02d6c02d6c0300c02cbc0300be300c0301bc700b5acbc02d6b0ec6c02d6c02d6b0ec6c02d6c02d6c02d6c0300c02d6b0c4cc0300c02cbc0300ba2e7c0300ba3010cae8c05275d374dd574dd374dd38f5d374dd574dcf74dd378dd378dd9745d376dd374dcf74dd374dd174dab74dd3745d374de374dd174dd1745d3741b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x2e8ba2caba300bb6e8ba2caba300bb700ba2e8acee8c02cbba300aaae8ba2e8ba068ba2e8ba2e8ba2e7ba2e8ba2e8ba2e8196e8ba700ba2cbba2e8ba2e8ba2e9ba700ba2cb0e6e9c01225d1745d174601745d159e29745d37d601745d18d5d1745d1805d174601745d033e01745db745d18d5d1745d38d601745f1745d155601745db745d1745d3745d354601745f1805d1806297460178e009dae7ba2e8ba300aab14c0700ba066c0064aa2f1aab00aa2f1acef11a574595745d176dd16add1740cf745d1738cd74dd174595745db655c1745d174595745d37459574dd5745ad745db745955dd93745db7459574d7973d55745ad76dd1745d37387174dd5745d3745d3745cf74596a52e8ba2e8bb6e8196e8ba31aba2e8b9c64ba6d5ba2bcba2cab2b1fba2edba2e8ba2e8b2ae9ba2caba6caba2d6b2842ba2edba2cab2ab3ba2edba2caba6cbba2caba2e8ba6e8b2ae9b56eac3ae8b2ee9b9ee9b56e8b2ee9b2ae8b2d685d174601745d02e5d1740b22bdd174dab805d1740a9805d1745d1805d16b601745db745d031dd1745d0315d1745d773dd174dab805d165e01745d159e01746015506f745d37d6017460180e0098ae8ba2caba2e8ba2e8102e8ba2caba2ebbeee8ba6d5ba2e8ba2bcba2e8baee8c02e8b2ee8ba2e8ba300ba2e8ba03fba2e8ba6fbbeee8ba6a9c02e8c02fbc00fa5d0308c02fdd176dd176dd02f56759dd02ed79685d15ddf75e603555d3655d9740b9745d1740b1745d1715f75ce0374d9574595745d1740a1745d374597745d174df61b5d2165d174df774dd17ddd005280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x2e8ba2e8c02e8ba2b3ba2e8ba6fac02e8ba2e8c02e8ba300ba2e81b300ba2edba6e8ba2e9b5700ba2f8ba300ba2edba2e8ba2e8ba6a8c0300ba300ba2e8c02e8c01045d1745d1805d1745d1800d7805f778e0154567788a0ba2caba2e8bb6e8b56e8ba06cba2e8b9c6bba6e8ba2caba2edb2ae0ba2e8ba2cab2ae8ba6e8b2ae9baae8b5ae8bb6e8b2abbb26e8bb6e8b2ae9be2e7aaae8b5aedba2e8ba6e8b2ae9baae8ba6e8ba6e8b2ee9ba2cb55174dd375601805d374d6774e017c5d3805d374e017c5d174dab74dd174dd375dd3745d374dd174dd174dd3745d36ade374dd1745d3745d0349c2c02e9ba6b3ba6e9ba2e9b56e9bc46aba300ba6e9ba2e9ba2e9c02e8ba6e9ba300ba700beee9c02f8ba2e9b56e9ba2e9ba301ba2e9ba6faba2e8c70eb60180601800d3806018e6018060161e0161dd77de0165e01806018060180597805ad7460165e0180597805db805d16add97459575e01805d16ad9570e015e5d180597745ab805977460175d8b805969dae8ba300ba2e81a2e8ba31aba2e8ba6d5c02e8ba2e8aef00ba2edba2e8b2ae8ba2e8b56e8ba2ebb9ee8ba6d5c02e8b2ee8ba2aac02e8ba2e8c02e8b5b00ba2e8acf00ba300ba2e8ba2e9beb00ba300ba30051574601745d174601745d165601745d174601745ad805d176dd174595745d174595745d174dcf745d36ae0174597805d174567805d1805cf73dd174df5805d18060380212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0xba2e8c02e8ba2e8c0071aa320bc6f2bc4415d1745d176dd0395d174635745d1738e374dab74579745956563f745db745d1745d1655d37459574d95745ad65089745db74595655e5745db7459574d9774595745d174dd1655d36add5875d165dd373dd36add165dd3655d165ad0c02fbba2fbbeeebbeefbb9f00ba2e8baecabeef1c06ebb9f01ba300af2e8baebbc02ebbaeb3c02ebc02ebba2ebba2bbba2e8beee9aeeebba2cbc06ebbeeebb16ebc06fbbaefbbad1d5d17459580601745d159dd1805db745d1805db745d16ae01745d1745d1745d1655d1745d16adcf745d1745d17460174597745d1745d374dd1748e174e017458780208c02e8ba2b3ba2e8ba2e8ba6d5c0300ba2e8ba2e8ba300ba2e8aab00ba2e8ba2e8c02e8b5ae8c02edba2e8c02edba2e8be700ba2e9ba300ba022ba46fba2e9beb00ba2c3ba300461805d1745d1745d1746015560359e01805f38084236e037d8bec00701bc6eba2eb1b6fbbaee7b9eaac02e8ba2e7b2ae7bc6e7b9f01b9c43c02e7b9eb3ba300af2e8b9ecab9f00b2ee7c02e9b9eeaba2e8ba6e7baafbb9ee2b9ee7ba2caba2fbba6cab9ee8b2ef1b9efbb9ee7082fbbc6eab9d635d1745957460176dd17459580601745d159dd1805db74601745d1745d1745d1745d173dd1745d1745d3745d3745d1745d174e01745d3801b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x2e8b56caaaae8bb6e8bb6e8bead5acee8b56edb82e8b56fbaf2e8b56e9b56ecba2e8ba2e8beae8ba2d5beeb9c06e9b56e8b56e8ba2e8ba2e9ba056ba6e8b2ee8ba2e9ba2d5ba70dba2e9ba2e9ba2e9ba00e515745d1745db745ab745d16add1745d77ddd36add161dd179dd176dd1745d1745d3740ab74de7745ad745db745ab6ad67745db7457774d7974577745d174dd15ddd36adb0175d15e5d3745d36add15e5d35ddd00ca9ec02fbbeee8b9eecbeeebbc6fbbeeaac02e8ba2ebaa301c02ebbaeb3c02ebba700af2e8beed5c02e8baebbba6e8baebbbaefbbac2fbaee9ba2fbbaefbba6bbbaee8b2efbba6d5bad1d5d174595745d1745d18d5d174595745cf745d174dd1745d1745d173dd1745d1745d3805d1745d16add1745d239e0174597745d3801a4ba2e8ba2e8beee8ba300c82a8acefbbc6a911973dd17ddce39e2973d5175dd1745cf655cf73dcf90dcf7ddcf73dcf545cf73dd1655cf74577745cf74577745d173dd35ddcf745ad73dcf73d6773dcf7ddcf61dcf73dcf73d5373df773dcf73dcf7ddc4a0300b5b00b5b00b5b00c0300b2f00c02f8c0300c06f1c02d6b2f00b5ac3b1f00b5b00b0f00b5b01b1700b5b00b5b00b5b00c0300b0f00ba300b5b00c02cbc0300ba300c0300ba300b2ee8c012c5d1745957460176dd17459580601745d18d5d17459574601745d1745d1745db745d1745cf7460174597745d1745d0395d174dd1745d3745d17460174597745d174d95805d1805d180244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0xc0301beeb3bef01bac7fc047ec0301bec7dbaf01bef01baec5c0720c02fbba6e8beed5c8af1c02fbc02fbba700be2e8beed5ba6e8bec7ac06fbc06fbc06e9beafbba077439745d1745db740f9650f7745d03d5d1745d77ddd36adf1545d15e5d1655d176dd1745d1745d373d7374d95745ad745db7459565567745db7459574d7975d73745d174dd15cdd36add5875d165dd7745d36add165dd762dd165ac6c0300c02edc0079b2c78c03001df00c0300b0eedaa300b0eebbef00b2f00bb700c0300c0300b2f00b5ae8c02cbc02edc02cbb2eb3c02edc02cbba2d5bb2e8b2aebae700c02e8b56cab8700af2e8c02b9ba2d5c02cbba300baec5c02cb5c974601745d174601555e3805f380e0380d6778896c06f1c06aac06fb1daf1ba301c02fbb0ef1ba2faba301bc6e9b56f1c06fec02f1c06fbbc6f1aab00c06c8ba700c0700c06f1c06f1c04d75d1805d1745d18055578e003ae0380e0359de225ae8c02c3ba301b5701aaaaac0300bc701acf01c02c3c0701c02c3c0701ba2e8ba2e8bc6e8beae8ba301ba6d5ba2f1c0701bef01c0701b9f01c07013ad745d180dab805e380d6780e0378df63a5e3745d1805d161de3745f5745d178dd36ade3745ad805e380df778de35560180d5174e0180e0180de380de3809ea = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x300ba2e8acee8ba2e9beb00ba2e8c02e81fae8c02e8ba2aac02e8ba2e8c02e8be300ba2edba2e8222e8ba2e921ee8ba6fac02e8c0f00ba300ba2e8c02e8c00fa5d176dd17d5f559dd17d555555d176dd17d5db91dd17d60361dd17d5d37d5d9745d1745d180dd17d5d37d61a435d1745d1745d17d6023ede374df5745f5745d174dd02c5d37459774dd174dd174dd008280ba2e8ba2edba2d5ba2e8b56e8ba2ecbaefbba6d5ba2e8b2ad5aaae8bb6e8ba2e8ba2e9ba2caba6e8b5ae8bb6e8aeebbacee8aeeedb82e8aeee9af2e8aeee9b56ecba2e8ba6e8aeee9b62e8ba6e8ba6d5ba2bbba6e8b2d595d1745d176dd16add1745ab745d175df774dab7458774595745db745d1745d174dd1655d3655d16b5d176dd15dd7759dd176dd15ddd35e5d15ddd1745d37457774dab6c5c37457974dd174dab7457974d7774596a7b00beefbba2fbbeeebbeefbb9f00ba2e8ba6ebbaae7c0700baeebacee8c02bcba2ebaeeebc02bcbaf00ba6ebb62e8ba2ebaeeebbeeebb16ebba2e8beee9aeeebba2cbba6fbbaeeb08efbbc6d8bad36420fd7de41746038010b7ddcf74dd17ddf759e01745d180dd17460036afbc82aac0300c06fbacefbc02bcbef00beefbba084beeebc06fb1f6ebbef01beefbbaeb9beefbba6e8beed5b9efbba6e8beed5beee9ba2fb1f2fbba6fbba0793fd06415f775df640dd6405f775df75cdd75cd9775df773dcf75dcf5cdd773d7373dce235d775dd775d7375dd75cdd75cdd775dd775dd7655723ddd775dd775d9575dd75cd943c22e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0xba2e8b2b00c02e8ba2b3ba300bb6e8c02e8ba2e8ba2e8ba2e8212e8ba2e8ba300ba2bcba2e8ba2faba2e8ba491ba700ba090ba2e9c00d75d1745d176dd16add1745ab745d175df774dab745d1655d176dd1745d1745d37459574dd16b5d176dd15dd7764dd176dd15ddd35e5d15ddd36add9745d174dd15ddd36adb170dd174dd174dd174dd165a80c02fbba2fbbeeebbeefbb9f00ba2e8baee7c06e8c02bcba2ebaef00baeebacf00baf00baee8baee8aeee8ba2fbba6bbbaee8af301baefbbaec5baefbbaefbbacff5d1745d1745ab745ab745f5745d17de0374dab745ad745d1745ab745f5745d174dd16add36add16b5d16add15ddab925d1745d3745d161dab745ab745ab74e1b7457774dab86dc3745876ad8f74dd174dab7458774dab7d91eb1b00c06fbacee8bef01bac8dc0700c0701beee8c0701c9700beee9ba2fbb5725bc700bef00beee9c02f8ba2fbb56e9ba301bef01bef01ba6fabeee8238f05d17d5d17d5d16add17d5ab925d16add17d60246dd16add1745d1745f5745d180de374df5745f1745d1745d174dd17d5d37d5d17c5d1745d3745d16b5f574dd174df5745ad74df58091893ae9ba6e9bb2e9c36e9ba6ebbeef1c36e9b56f1ba6d5ba6f4ba6ecba6e9bc6e916ef1bd2e9beaf1ba6e9b62e9b62f1ac6e9b62e9b570dacef1ba6f1b62e9aeef1ba6f1b62e906ef1bac8b49d7d5f56adaa435ab7d0fe3a61b7d5b979df56adf4355f42d61b7d5775d8795ddab67e496c04d86dab869144495e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0xc02d6c02c3c0300c02bcc0090c0300c0f00c02fbc0700b2f00b5b00af2c3c02cbb0ec7c02c3c02c3c02cbbeec5c02cbc02cbc02c3c0300c0300ba300b2f00af300b2ecbacf00af300b2ee8b2b00b2f00c02e8c02cbba300579745d174577745ab745d16add1745d77ddd35ddd161dd1655d1655d1745ab745d174dce4cdd3655d165dd15ddd15dd7759dd15ddd15ddd3755d15ddd1745d37457774d776c5537457974dd174d777457974d7774596aa2e8ba2e8bb6e8b56e8ba2d5ba2e8aeeebbeee9b56e8b0ee8b2ae8b2ae8ba2e8ba2e9ba2caba6caba2cbba2bcba2bbaec41ba2edba2bbba6bcba2bbba2e8aeee9ba2bbba6bbb62a9ba2bcba6ebba6d5ba2bcba6bbba2cb565745d16add1745d159dd174595745cf745d174dd1745d1745d174107745d1745d1745d174dd174e0174095745d1745f5745d17493174e0174597745d3801eaba2bbba2fab56b3ba2d5aec95ba2d5bec93ba2d5ba6d5b62e8ba2e8ba2faba2e8b56fb20b01ba6d5ba2d5ba2e8beae8ba2e925c96ba6e812ae8ba2e9ba2d5ba70dba2e9ba2e9ba2e9ba0154b1745f5745d17d5d180dd17d5d37d61a435d17d56759dd17d5d17d5aa4a5d17d603795d17d5d37d61b745d1745d17d60240de374df5745f5745d174dd02f5d37409374dd174dd174dd00a24eba2d5b2895ba2c3ba2bcba2fab5494beebcba2d5ba6d5bb2e8ba2e8ba2faba2e8b56fb20301ba6d5ba2d5ba2e8ba2e8ba6e8176e9ba048ba2e8b56e9ba2d5ba70dba2e9beee9ba2e9ba0134b17ddce49e01806037dde57de015e5f7745f76adf7746037ddd780df775d73745f77ddf774dd17d92573dd17ddab74dd17ddab7ddd3745d37ddd37ddd0071ea = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x300c030026f00c0300c02fbc0300c02fbc0300c0300af2fbba09eba2abba025ba316ba316ba316baf1729580601806004de0180603805ad806018060180601745e36de01806016b601745f7806016b60380e03805aa4edab55849555ab545ab53d8b531c2c0300c0300c0700c009bc0300c0300c0700c0300ba300ba2e8272e8b3ee8b3ee8acee8b3ae8b3efbb38a5601801378060180601806017de018060161e01806018060180601805797ddf77459f7459f74135745677459f7459f75d9c61ae8ba2e8ba2e826ae8b56e8ba2bbbaefbba6e8af2e8ba2e8b2ae8b2ae8ba2e9b9eb9ba6e8ba2caba2bbba2caba2e9baed8ba2d6bb6e9b62e8b2aebb2aeaba6e8b2aebba2cb44d745db745ab745d1745d0445d17410a3add35ddd15e5d165595555d176dd176dd1655ab59dd1655db785d16add35e5d1655d35ddd9745d1745d1655d37459574d95745796557b745d174dd1655d35ddd564dd165dd3745d35ddd165dd3655d165b02ba2e8b56e8ba2e8bb6e8beae8ba2fbc06e9beae8b5ae8ba2e8bb6e8bead5acee8ba2e9ba2d5ba6fab62e1ba2d6ba2caba2edba2e8ba6e8b2ae9b2ae8be2e8bb6e8b56e9b0ee8b56e9ba2e9beae8b0ee9b56e8b2d4f5d17ddf78012243dcf80dd7745cf74595805d15e5cf74595745cf745ab745d180dd3655cf7459773dcf5560173dd773dcf78dce25e0173dcf59e0173e0173dcf80dcf77dcf75e0373e0373a58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x3012c301b0efb2befbc04aebef01beee2c06fbb2301b6ee7b47012b6fbaf301b0efbb8ab92b301b8afbb9ca4beee7beee7becabb9ec8beefbbeec5beec5beefbb8afbb8afbb8ae22aafbb8ae2b4d366016b601805ad8060180601806018060378e0180601805d18a94d8060180e01746036a9536ad9f8d59f6ad556ad9f6759c61b00c06fbbc700b5afbc0300c06fbbc701bef01beecebeecfb3ecfbeca3beeaabeecfbeece2458060375e038add775e0175e0175e015e5d775e0375dd775dd77ddf775d9f67dce545cf67dce515cf555cf67dcf67172a7c06fbc04a6bef01bef01beec5c06ebc06ebbaeeb296ebbeefbbeefbbeefbbeefbb16cfb3ca4b46b9286b9aaab9b3eb9b38c75956ad776ad776ad7251db16ad5365595655957514450db1655775dd735dd775ed7b6c5736c5775c94164954c0300ba2e8ba09eba2e8c02edc0300c0300ba2e8baee8c02e8b0ee8ba2e8ba2e9baed8c0300ba2e8baee8ba6d5c02e8ba6d5c02e8b2ee8ba6e8c02e8b2efbbacff5d1745d1745d16ad764edd17d5d1745f57de03745ad76dd1745d16add17d5d1745d380d8b74dd17458b745777458b745d375db174dd04fdd386dd16adf76ae1b74dd17ddf762a30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x2f1bc6ebba6f1bc6f1b6ef1c06f1bc701c0af1bc701bc6f1baef1bc6ebbc701b230130b012fee7ac701aa701a9f01a98be6037160361df660df7809817de037ddc580df7656036ddcf68e025fdf75e60361df75ce03715f761d7980dc580db761df7739517ddcf7ddcf7d97d73d977ddf77dd8b7dd877ddf7715f76adf7715c45edf761d86a7af1bc4baba6f12e2f1bc4b6bc6f1c06fbbacbcc06e9bc704c06f1bc701b6ef129ef1c06c8c04b0c06c80ded0c06a9c06a7c06a633580dd65dde380de38094d80e036de0380e036de025d60380df778e0380df762dd659e0380e037d9737dd9057da37d86d7dd537dd4f7dd4c6e2e9ba701bc4a6bc6e9ba4b8ba6f1bc6f1ba6f1c12e9c56e9bc4b2ba6f1c06f1c06f1bc704b6cb7b6ec82bb0b0d6d0b6ea7b6ea63356d80e038add778dd775dd658dd775e0375df762e0375e0375dd76459173da3738697396b73d5373d4f73d4c572f1bc6ebba6f1c06f1bc701c0af1bc6ebbc6f1baef1c06c8c04b4c04adb9ed0c06a9c06a7c06a626d78de38096780de25960378e03815e37596378e0378e037594b80dd780dd780e0380e0381591645c456067685c554dc5855c55319a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0xc0300c0300c0300c0300c02c3c0300c02f8c0300ba2f1c0300bc700ba2c8ba2c8ba2abba2aaba2a9ba2a7c06a62d18060161e0180601806018060180601805d780601805d774563745917418f74557746257454f73d4c502e8ba2e8ba0c7ba2e8c6ae8ba2fbc06e9b2ae8b0ee8b2acaba2e8ba2e8ba2caba70130ae8b2ecaba2e8b2ae8ba2fbba2e8b2ecaba2e8ba6bbba2c3ba6fbba6d5ba2bcb2abdba6bbbecc649d80601806018064d806018060161e01806015e601806017c6018060378e01805e3805d174591745917455774555745537454f80d4c692ebc02ebbc715bc6f1c02ebc0300bacc5b20c1b2039aa6a7a98645d3805d374e2b805d3935d374dd374e2b805d3805f174e2b74de374dd378dd37898978d917898178d918a55578d4f78d4c61aebc0301c56ebbc6ebc02f1baedbbaeebbaf00c06ebc02c3c02ebc06ebb22c8b9ec8b9c38b9cc3b9ea9b9ea7b9ea62e58060380e2b7de0175e015e5d780dd77dd8b80dd780dd775d91645cf68dcf555cf645cf54dcf53dcf5314a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 8 0x34efbbaefb34aebbecd1baefbbaeb9beeebb56fbb16e7342e7baefbb9ccfb9ee7aa2e7b5aebbaeb9baebcbaeebb2ebcbaeebc0abcbaeebbaeebae6ebb56b9c3aebae6ebbaeb9baecabaecbbaecbb2d3a6016b6016b6016b6018060165e01805f18060180de380597805ad805ad61d8f805ad80587805ad80dab805ad806016b6018060161e0180e016b601805978060174601806017460165dd180a58c0300c0300c0300c0300c0300c02e8bc700c02f1c02e8b22e8b22e8b22e8aaae8aa6e8a9f01a989b6018060180601805ad806017de03806015e601805ad80601745d66760180587806017de0180601745f75dd91655915dd555dd535dd4f5354c70ae8ba2e8af2cbba2e8b2ae8b56e8ba2bcbaecbbeee8b0ebcba2e8ac6e8ba2e8ba2e9314b9ba6bbba2cbaeccdba2e8aeee8ba2ebba2bbba2bcaf2e8ba2e9aeed8aa6e8af2e9baee9b56e8af2bbaf6e9b56eb332bb32d545f57d5776adab7d58b6ddf56e5c379de76adf5869885be1b7d5ab5dd8b5ddb15d99586d8b86dab6299370954c0300c0700c06a6b22c8aaac8aa6a7a98415d7806038add7805e375db775dd780dd775e0180dd780587805d775de375d91645cf645ce645cf555cf54dcf53dcf5317c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_176 : wideChunk book at3 at4 0 176 8 0xc00dc36f15baeebbaf28c02ebbaed6c02ebbaca5c0300baf01bc6e8baeebaa2d2b9cd7b9ccfb9eaab9ea9b9f0ab9ea62f9b5805d06c9b18a5cf73df773dcf68dd173dab73dcf68dcf8060173dce6bdcf745cf73949745d173dd36adcf73d5173df780dd373dcf73d5173dd775dcf73dcf739ad73dcf5422eba2e8ba2e8ba300ba2e8b9ee8c02e8b5ae8ba2e8b2ae8ba2e8b56e8ba2ebb9ee8ba6d5c02e8b2ee8c0300c0300c02e8ba2e9beb00c02e8c0300c00eb5d1745d1745d1745d77ddd174d77805d16b5d1745d1745d1805f774601746018060180601745d174df580601746018060061ae8b56e8ba2e8beae8b56bcc9ee8beec3af2e8ba6d5ba2c3ba2e8ba2e8beae8ba2d5beeb9c06e9b56e8b56e8ba2e8ba2fb350d2ba6e8b2ee8ba2e9ba2d5ba70dba2e9beec3ba6e8bec0eb552c5d1745d1745ab745d17ddd16add37d5b06add16b5d1745d1745f5745d17de0374df5745ad745d1745d17de2868dd38d5d17c5d161dd17ddab61dd17458761dd37de1b74df5745877d8776aa58ba2fbc02ebaf2e8ba301ba2d5ba2fbc06e9b5701beec3c0701beeebc0701beee2beefbaa2f1bef00bef00bc700bef01beedbbeefbc06fbbeefb399745f773df66a62973dd175dcf73d95745d1745cf7459573dcf74d95805cf6b5cf73dd77ddcf73dcf75dcf73d51805cf6b5cf80601805e3805cf745cf7d5cf73dd18060180226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_184 : wideChunk book at3 at4 0 184 8 0xbaf00c0715baf00c02ebb5aebbaf01baf00c0300baf00b0f00c02ebbc6ebc06a8aa2e7aa2e739ae7aaae7aa6e7a9ee7a98c35cf805d0729c98a5cf745f773dcf655d173dab73dcf8060173dcf73e0173df7805d173dce545d1745cf74dab805cf65dcf7de0374dcf805cf65dcf7460173dd173dce71dcf73a30e1baf1037b00c02ebbaf01beca7aa0daaa0d3aaaa9a9ea617980dd671601805e38094d80e015e60070de380df66e60380e037d9c17dda46cda37dd557dd537dd4f7dd4c55301baec3c02fbb5af1c0701b6ef1c06ebc02fbbc701bc6fbb6f0036f01c06f1beeaabef2a362d1becd2beea9beea7beea630d805e38094d80e0380e21805e378e038ae018ae2b8060178dd3746037d9bf7dd518a6177d9a37dd557dd4f7dd4c5a37b00c0715baeebbaeebca300bef00baefbb1700c02ebbc6ebbaea8b4ae7b46e7376e7aaae7aa6e7a9ee7a98ae60180e2b80e01805d7805ad75dd780de3745d780e5394dcf68dce685cf94dcf54dcf94dcf5312c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_192 : wideChunk book at3 at4 0 192 8 0x300c0300c0300c02d6c0300bef01c0300c0300b5b00c02e8bace2c0300b0f00c02e8c0300c02e8c02c3ba300aeea8b2aa8aeeaaaeea9aeea7a9aa63ad745d1745d1745d16add1745d765df7745875e5d1745d1745d1745d2739c174d77745ad5dd8f745d15ddd1745d7745d15e579745d174dd15ddd36adb170dd15e5d375dd36add15e5775edd6755769b300c0300c0300c02d6c0300b0f01bc700c0300c0300c0301bc6dbc0300b0f00c0300c02c3ba300b0ee8c06d5aef29b2b2caef27aeea9aef29b16a63ad745d1745f5745ab745d16add1745d77ddd161ddb745e7745f5745d1745d175e566fdd3745d16add15ddd36c5d15e5f474dd15ddd175d776c5d37457974dd76c5d3745d3759d08c300c0301c0301a9aa8aa2a8aaaa9a9ea6105745d1745d1655d1745f5745d17de0374dab745ad74595745d1745d1745ab7ddd16add16b5ab745d1655d1745d3745d165dab745d174dd1655d36add161dd37ddd36add161dab63df765d96962ebc0300c0315c0300c00e7aa0e5aa2aaaa6a7a9850601805e3805e38060180555541c9541a954d4f530a0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_200 : wideChunk book at3 at4 0 200 8 0x2e8ba2e8ba2d5ba2e8beee8b56e9beae8b5ae8ba2e8ba2e8ba2fbc06e9beae8b5ae8ba2e8ba2e9ba0f1ba6d5ba2f8b56dcba2fabb6e8ba6e8ba2f8bb6e9ba2e8b0ed5ba6faba0f0475745d1745d174603745ab745d180dd36ae037458780df775e0380df77dde37ddb77de03805e3805f780df77ddf780df65f2e8ba2e8ba2e8ba0f1ba2e8baefbba6d5ba2bcba2e8ba2e8ba2caba2e9b2ae8b5acab1ae8ba2caba2d5af2e8ba6ebba2cbaf2e8ba2e9baeb9ba6d5ba2cbba6ebba2cbb2ae9b2ae8b2d226018060180601801e180601805878058775df780601806018060180597805ad65d8d7460165e01805978059765e0174595805ad745d75e601805d16ae015e5d175d73745ab80597745d765a58c0300ba700c02e9c02f8ba2e8c0300ba6e9ba2e9aeee9ba2e9b2ae9ba2ebba300baee9ba2e9aeee9bc6eaba2e9ba2e9ba2e9b2afbbaee9ba4ef39974dd374dd374dd37de0378e1b74dab74d777c5d374dd374de374d8b78e1b74df562dc378dd374dd375d776c5e3749dd78dd378e1b74dab78dd37ddf762de386de362e1a76a26ba2e8c06e8c02e8ba300ba2d6c02e8ba300ba4ecba6cfba6cfba6f2ba6cfbeeceba6ce23174dd374dd374dd375df778dd574dab78dd35ddd374dd374de374dd578dd574d957559378dd374dd375d776c5d36557978dd378db174d9578dd375dd3655e3755d475a12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_208 : wideChunk book at3 at4 0 208 8 0x2e8ba2e8beae8b56e8ba2e8ba2ebbeee8b0eedba0f6b54f5ba2faba2e8ba2e8ba6e83cee9ba2e9b16e8aeee9b62e8beae8beafaba6e8ba6e8af2e9ba2e9ba2e9bacf74258060180601806018060180601806018060174601806018060174601805d07b5d1545d1545d1545d1555d153d4d53172c0300c0300c02a6aa2a8aa2aaaa6a7a984160180601805ad8060180e016b60180601806018060378e0180601805d1801e9805f1805d1805d1805aa7adab54551545ab555ab53d4d531b8c0300c0300c02f1c02d6c0300bc701bef01bc6f1c06fba9afbaa2a8aa2fbaaafbaa6fba9efba989b6018060180601801e9806017de038060180601805798060180579805ad805f77de01805d17dd8b7ddf7545a56565b65555655536554f5cd4c70b00c0300c0700c0300c03003cb00c02e8c0300c02e83cee8aa2e8c2ee83c6e8aaae8a9efba98966018060180601801e5806017de03806018060180579805d180579806015e6016b601745f780601745f762dd17dd516959596d955559554d9553d73531e0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_216 : wideChunk book at3 at4 0 216 8 0x5d1655d16add1655d1745d1745d173a1574dd15e5d1655d16add3755d1655d36c5d1655d17459574595655d37459574dd1745d174dd1745f176dd3745d3745d37459684ae9ba6e9ba6e9ba6ebbeef1baae9b56f1ba6bbba6e9ba6e9b9ecabaaf1ba6e9ba6f1baef1baae9aeee9beaf8bc6e9bc6d8ba6cabc6e9bc6e9b2af1b62e9b2aca425045d0845d16add083dd15ddd1745d1745ce835d3745797459574595745956520b7459574db1745957459574595745957459573d95755d3755d1655d1745d373dd17c5db74dcf74dd173dd165a5882577652076558b5ca0480d7754d9565594805957559565595755736559b785d55cdd565573651f04fee9ba6e9ba6e9ba6ebbeef1ba6d5bc6d8ba6d5ba6e9ba6e9bc6e9baae9b2acaba6e9bc6e9ba6bbb62e9aeed8ac6f1ba6f1ba6f1b62e9aeef1ba6cabc6d8ba6ca3fd741ff745ab74595745d1745d1745ce7f5d37457974595745ab745777459574dd574595745d1655d1655d174dd1655d365595745d174dd1745f176dd3745d3745d374596872e8ba2e8ba2e8ba2e83f6e8b56ebbeee93f2e8af2e8ba2e8ba2e8b2ae8b2ae9ba2caba6caba2cbba2e8ba6eaba2bbba6ebaeee8b2ecaba6d8ba2caba6e8ba6caba2cbbaecab2d185975e5967dd975e1f55e5535c9f365d9765d9765d97655967c59765d9565db5655735ed9565d9565940 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_224 : wideChunk book at3 at4 0 224 8 0xba2e8ba2e8ba2d5bb2ebbeee9ba2c3ba2e8ba2e8ba2caba2caba6e8b2ae9ba2e8aeee8ba2bbba2bbba6e8ba2d6bb6e9ba2e9ba2bbba6d8bad1bba6d8ba2bcaed1aba6e8b2d13466fbbaefbae6ebbeefbcbab9baefbaa6e7b9ee7b9eebb9eb9baeeab9ecaae6c9baee7baeebbaeebbaeeabaebbae6c9baf02af2ebbaeebb62ebb2ab9462ebbaeebbaeb9baed8baeb9b29174af16b2b01b56fbaef01b56fbaef01b56fbb6301aa6d5aa515c06fbc06fbc06fbcbab9bef01aa5124390c42afb41902becfebeefbbeefbbef0db0efbbeefbbeefbbecf942374dd374dd374dd375df774dab7c5d374dd374de374a0378dd378db174d9574dd378dd374df5765d35ddb08a5e374de374de36c5d35dde3749f978db175a267d2e8b2ae8b56e8aeee8b56e8aeee8b56fbae6e8b56e8ba2e8ba2d5ba2e8bef01ba6d5be2e8ba2e8ba2e9ba2bbba6d5ba2bcba2e8ba6e8ba2c3b56e9ba2e9b56e8b0ee9b56e8af1185d1655d1745d174595745ab745d173a2574dd15e5d16559574595745d37459574dd1745d174dd174597655d15ddd1655d3755ce88dd165d94885d3745d3745d37459684ae8b2ae8b56e8ba2e8ba10fba2e8b9d0eba6e8af2e8b2aca436e8b56e9baae8b2ae9b62e8b56e8b2acaba2e8b2ae9ba2caba6e8b2ae8b2ae8ba6e8ba2f8bb6e9ba2e9ba2e9ba2cb475745d1745d1745d15ddd1655d16adce865d37457974595745d16559574dd1655d37459574595745d15ddd1655d3745d16b5db74dd5745d37459574db173a1774db17457774dd165a3a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_232 : wideChunk book at3 at4 0 232 8 0xba2d5ba2d5ba2e8ba2e8ba2e8bef01ba6e8b5ae8b56bb492e8b56e9baae8b56e9b56d8ba2e8ba2e8ba6e8b2ae9b56e8b56e8ba2e9ba2e8be2edba6e8ba6e8ba6e8b2d095d1745d1655d091dd1745d1745d77ddd367dd15e5d1655d1655d1745d1655d174d9574597745957459574dd575d73745d174dd7745976558d74dd774d957459775d737459689b00b3f00b0f00b2f00c0300c0f00c0300c02e748b00b2ecbc02cbc02c3c02bcc02cbba2cac02cbc02cbc02c3c0300b2f00b2f00ba300b2f00c02e8c02cbc0300ba300ba30044d74dd374dd374dd375df778dd574dab78dd35ddd374dd374de374dd578dd574d957559378dd374dd378dd75dde3755d35ddd36557978dd378db174d9578dd375d9774d9574d956514091300c0300b2f0048700c0300c0300b3f00b0eebbef00b2f00b2f00c0300c0300b2f00b2ee8c02cbc02cbc02cbba2cab2ae8b2aebaf2b9af700c02e8b2b00af2e8baebcba2bbc02cbba30049d745ab6add1745d1742328add37457974595745d17459574dd083dd374595745957459565241745957459574dd573a3f74db1745976523d745d174dd1745f176dd3745d3745d374596912e8aeee8b56e8aeee8b56fbae6e8b56e9b62e8b56e8b56d5ba2e8ba2e8bef01ba6e8b5ae8ba2e8ba2e9ba2bbba6e8ba2e8ba6e8ba2f8bb6e9ba2e9ba2e9ba2bc3fd745ab6523b745ab745ab5da39745ab7dd73745ab74db1745ad6adb9745d1745ab6add1745ab7dd7380dd3745ad6ad53745d087dd1745d37420774dd1745d174dd16add161dab74dd174dd174dd07da76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_240 : wideChunk book at3 at4 0 240 8 0x2ebc0300bc70129b00c0700c0131bc701bed2fc0701beecebeecf4b2d1bed02beeb3beecfbeece26d80601806009860180601805d697e015e6018057980601805d17594b80601745d7745d767d9f6525765201655676559f6759c642e84bae8aeee8ba12dba2e8ba2e8b9d2cba6caba32fba2caba2caba2caba2caba2cab292bba2caba2e8ba6e7292e9b2ae8b2ee8ba2e9b9ee9b2ae8b2ee9b9ee9b2ae8b2eca4aae7b3ecab3d2c5d17460374601745d1805d16b601746017460174a5374d9f74d9f74d6774d9f7dd9d74d9c48ae8ba2e8ba2bbba2e8baefbba6f8ba2c3ba2caba2d5ba2e8ba2e8ba6e8b2ae9ba2e8aeee8aeee8aeee8aeee9baaeb4a2e8b0ed5aa6e8ba2e9ba2e8be2edba6e8ba6e8ba6e8b2d185d16ad9564dd16add16ad7693dd16adf75cdd16add36adb1745d1745d1745d17de0374dab745ad6ad53745d1745d174dd091dd36add181dd1745d3745d161dab74dd174dab7458774dab7424298ae8ba2fbba2bbc06e8b56e8ba2e8ba2fbba6bbc06e8b0efbc06fbbaefbc0526c06fbbed22beefbbeefbbeefbb6efbbeefbbecc85d1655d174595745ab745d1745d173a4d74dd15e5d17459574595745d37459574db1745977459574577745777459574dd573a4b74597655d1745d3745d165d9574dd174dd174dd165a44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_248 : wideChunk book at3 at4 0 248 8 0xc0300c0300c0315c0300c9b00c0300c0300c0300c9b00c0300c0300c02e8ba141ba2cfba13eba2cfba2b3ba2cfc52ce2f975e01806018ae00a059d67a7b67a0d59d9f67096c0300c0300c9b00c0300c02eb50300af300c02bcc0300c02bcba300af300c02e8c02bcc0300ba300ba2ebb3ecfb2acfb2905b2ab3b2acfb3ace3997427f74577745d09f5d1745d1745ce9edd3655d161dd1655d1655d1655d1655d1655d1655cf65d97745957459765dd1745d37395174d9574579745d174dcf74d957459774dcf74d95745976527973d9765a8ac0300c03004db004c700c0300c0300c03004ef00c03004eb00c02fbbaca7ba2cfba12eba2cfba104ba2b3ba2cfb3ace2f9806015e601806015e6017de038060180601806018060174603742737459f745a374247745677459f7dd9c553004e300c0137c0301bc4a6c0136c0300c0300c0301bc700c03004c300c0300ba301ba3014d534b3ecf4b70b102b3b3ecfb3ace335806015e6018060180267806015e6017de038060180601806017de018060380dd0995d167dd168dd081dd01fdd167df767186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_256 : wideChunk book at3 at4 0 256 8 0x180601806018060180601806018060180601805d17428d7428f7459f7459f745677459f7459f6759c50300c0300c0144b3acfb3d0cacecfb3ece1054651700bed44baeebc0300baebcbaee9baf00c02ebba2ebaef00c02ebba2ebc02bcc02e9baecfb3ee7b3ee742ee7acee7b3ae7b3ee7b38dbe0180601806018060180601805d18060180601805d0a1dd167dd167dd167dd159dd167e296712cc0300c0300b3acfb3ecf42ab3b3ece0f1745d1745d1805d16b5d180601745d1805d1805d2a15d367dd367dd359dd367df7675d367922c0300c0300c9b00c0300c0300b0f00c0300b5b00c0300af300c02fbbaf00c0300c0300ba2cfba2cfba2cfba108ba2b3ba2cfb3ace3498060180601806018060180579806018057980601745d775dd167dd09fdd167dd083dd159dd167dcf6714a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_264 : wideChunk book at3 at4 0 264 8 0xc0300c0300b5b00c0300c02fbc0700b5b00c0300c0300ba300af300c02e8c02c3c0300ba300ba300aeecfb2acfaed24aeeb3aeecfb3ace371745d1745d16add1745d1745d77ddd35ddd161dd1655ab745d1745d1745d374595745975ddd1745d374577745795ddd1745d3745d15e577635d3745d35ddd15e5775edd35ddd165a3ac0300c0301b3acfb3d12acecfb3ece0f175e2b8060375e01805d75e5d775de375e01805d761de375e0180601805d378d9f67dcf67dce88dcea5dcf59dcf67dcf67186c0300af300c0300c0300c02bcc0300c0300c02ebc0300c0300c0300c02e8bcae8b3ee8526e8b3ee843ee8b3eceb38b960180600a559d67a9167a1d7959f67078c0300c0300c9b00c0300c02eb52b00af300c02bcc0300c02bcba300af300c02e8c02bcc0300ba300ba2ebb3ecfb2acfb290db2af2b2acfb3ace399745d1745d18d5d174293745d173a9174d957458774595745d165595745d17459574dd1655d165d95745d174dd1655d35ddd15e5d1655d174dd174597655d3745d3655d15e5955edd35ddd165a62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_272 : wideChunk book at3 at4 0 272 8 0xc0701c0552c06fbbc701c06e8c0301b5ae8c0301b5ae8c0301542fb546fbb3ecfb3efbacefbb3efbb3afbb3caf60180601802a1806015e601805f780e018060180601805d175d8b806017460162e01805d17ddf78059f67d9567d948c59559d9567d73671b8c0300bc6ceb3ecfb3d16acecfb38375e378e0178e038060178de380de380a9f80d9d80d9f67d9f80d5580d9f80d9c3eb00c02f153aceb3ecfb3d15acecfb383c601805e36b5e378de378e018060180601805e380de380a9b80d9d80d9f67d9f80d6780d9f80d9c4db00c0300c06ceb3ecf49acfacecfb383c5d7806038add78060175d7975e0375dd780dd7805d780587806018060180dd780d9f67dcf67dcea65ce92dcf59dcf67dcf67190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_280 : wideChunk book at3 at4 0 280 8 0x2bf6ad776ad776aaa2a6dab54abd79de6a3a86a12829a5b179abb5dd76765775dab9555b04e5b15dab76c2b4ac967c0300c0300b5b00c0300c02fbc0700c02d6c0300af300c02e8bad58c0300ba300b0f00c02e8c02e8c02bbb3ecab3ebb476bbacebbb3eceb38e16016b601805ad80603805ad80601806018060180de380601806017460099e01805d1805d1805aaabdab67e3567dab59dab67d9d671a4c0300c0300b5b00c0300c02c3bef01c0300c0300af300c02e8c02bcc0300b0ee8c02c3c0300ba300b0ee8beebbb3ecab3ebb472bb106bbb3eceb38eb5d1745d176dd16add15dddb745d1745db75d977ddd161ddb745d1745d1795d1745d37426574d77745975daad745d174dd15ddd35ddb170dd15e5d1745d374577745795ddd3745d35ddd15e5775edd35ddd6aaa94c0300c0300b5b00c0300c02fbc0700b5b00c0300c0300ba300af300b0f00ba300b0f00c02e8c02e8c02bbb3ecab3ebb552bbacebbb3eceb38e16038060380df780601745f75de01805f761df77de01805f774601805d175d9f73d9f75a3775d6775d9d75d9f75d9c5caa580602a9dd774601806018059f67d9e8cd6767d9d678b3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_288 : wideChunk book at3 at4 0 288 8 0x300c0701bef00c02fbc02fbc02c3c0300c0300c06fbbaecfb9ecfbaecebad28baeb3baecfbaece26d80601806016b60180601805f780e018060180601805d1805798060161dd1805878060174601745f75dd9f6559f5da4f5dd675dd9f6759c6e2e8ba2e8aeeedba2d5ba2e8ba2e8baefbba2c3bb6e8bcee8b56e8ba2e8ba2e9ba139ba6bbba2cbaed6dba2bbba2bbba529ba2bbba2bcaeee8ba2e9ba2e8af2bb5b2e9ba2e9aeee8af2bbaf6e9aeeeb5ad406016b60180e016b60180601806018060378e0180601805d18aad58060174601746016aacd6ad9f8d59f6ad676ad9f6759c61b00b5b00c0700b5b00c0300c0300c0301bc700c0300c02e8c0137c0300ba300ba301b5565b56cfc6acfb56b3b56cfb3ace30d80e03806036b5e380e0180dd180602b4e0174601746017dac97dd9f92d9f7dd677dd9f7dd9d7dd9c50300c0300c030054b00c0300c0300c0168c0300ba167ba15fba2cfba2cfba2cfba2b3ba2cfb3ace26d745ab79acd745ab745ab5dacb745ab7dac9745ab745d1745d1745d17de03745ad6ad53745d1745d174dd09add36add181daab1dd1745d3745d161daab15d3745d36add161daab0dd36adf6b0262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_296 : wideChunk book at3 at4 0 296 8 0xba2e8ba2e8ba2bbba2d5ba2e8baefbba6e8b0ee8ba2e8ba2e9ba2caba6e8b5ae8aeee8aeee8ba2e9ba2e8b5aedba2bbba2bbba6d8bad71ba2bcaeee9ba2e9ba2e9ba2cb439745ab745ab745d1745d1745d17de0374dd16b5d176d77745ab74577745ab74dd5745ab74dab6c5d16add1745d1745d37459574dab745ab745d174dd1745f176dd3745d3745d374596912e8ba2e8ba2e8b2ae85c2e8ba2ebbeee9b56e8af2e8ba2e8b2ae8b2ae8b2ae8ba6caba2d6ba2cabb6e8b2ae8ba2e9baee8b5aedba2caba2caba6eabaeb9ba2cbb2ae9baee9b2ae8b2eebb16e8b2d366016b6016b6016b60180601806017c6018060378e0165e016b6016b587805ad80587805ad745ab805ad806016b6016b6016b60161e01746016b60180597806017460180601746016b5d180258c0300c0300c02cbc016fc0300c02c3c02c3baefbc0300c02cbc02cbc0300c02cbc02d6ba300b2f00b2f00b2f00c02e8b2b00b5ae8baebcc02cbc02cbba2d5b2b00af2cbba2cabaebcae6bdba2d5c02cbba300529806016b60180601806018060378e016b601805ad805d1805ad8060180601746015e601805d1805d1805ab67daab759567dab59dab67d9d671c2c0300c0300c03005a300c015353b00af300c02c3c02bcc02bcc02e8c0300af300c0300af2e8c02bcc0300ba300af2e8c02cfb3ecaacecab3eca482cab3eceb38ff60180e02b3dd7805d780579805d7805ad806018060175dd775df775dd77dd9f67dcf675cf67dce8fdcf59dcf67dcf6717c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_304 : wideChunk book at3 at4 0 304 8 0xbaf00c0715baf00c02ebb5aebbaf01baf01baf00c0300baf00b0f00c02ebbaf01aa2a8b9ea8b9d75b9eaab9ea9b9ea7b9ea632180e0180df778e01805f75e5d37de01805f761dd37de0180601805d375d9f73d9f75ae375d6775d9d75d9f75d9c5a2e8ba2e8ba2d5ba2e8ba2e8baefbba6bbba2c3ba2cab56e8ba2e8ba2e8ba6e8b2ae8b0eedba2e8ba6e8aeee9aeee8af2bbba2e8ba6e8ba6bbba2bcb56c6ba6e8ba6bbba2bcba6bbba2cb49d806015e601806015e60180e03806018060180601806018060174603742e9745a5745a374567745537454f7dd4c5a300c0300c02f8c03004cf00c0300c0300bef01c0300c0300c0300c0300c02e8c06e85cee8aa2e8b46e85c2e8acee8a9efba98c85d1745d1745d1745d77ddd374587745d174577745ab745d174dd1655d3745d15ddd15ddd1745d3745d16b5db745777457774db175ae5745795de6174dd174dd174dd165a1cba2caba2d5ba2edaeee8b56e8aeee8b56fbae6e8b56e9bead8ba2d6b56e8ba2e8ba2e8ba2fbc06e9beae8b5ad5aa6e8ba2e8ba2e9ba170ba6d5ba2f8ba2e8ba6e8ba2f8bb6e9ba2e9beae8b0ee9beae85bd455d1745d1745f77457780dd16add17460374dab80dd161df780df775e0380df780df77dde37de017dde3805f77ddf77ddf77de037de037d9b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_312 : wideChunk book at3 at4 0 312 8 0x2e8b56e8b0ee8ba2caba2e8beae8ba2fbc06e9ba2e8af2e8b0ee8b56bbb26e8b0ee9b56d8ba2e8b2ae8ba2e9b9ee9b56e8b56e8ba2e9becadba6e8ba6fbba6e8b0ed55e2fbaaed54755db015ddaabfd776ad72bf5b16ad776525765595751af6c2fb655775ddb15c9596c577755735dd7b64d735ed7a5a2e8b56e8ba2e8b2ae8ba2faba2e8bef01ba6d5ba2d6b56c6ba2d5ba2d5ba2e8ba2d5aed7dba2e8b5ad5ba2e8b2ae8ba2e9b9ee8ba2e9becabba6d5ba2c3b5731ba6fbba6d5ba2c3b56c6beea8b56a84ed6b2f96b586bdd876b2f561dad712f365dacbc5876b5876357b61d969559765d946b58761dab71155655c4552e8ba2e8ba2e8aeee8b56e8ba2ebbeee8b0eedba2e8ba2bbba2d5ba2e8ba6e85d2e9aeee8b5abbb1ee8aeee8aeee8ba2e9ba2e8b5aedba2bbba2bbba6d8ba2bbba2bcaeee9ba2e9b56e8af2bbaf6e9b56eb5dd4a603806037de01805f7806017dd8774df7806018060175d9f73d9f75ae575d6775d9d75d9f75d9c4dae8ba2e8beaedba2d5ba2e8ba2e8baefbba2c3bb6e8bcee8beae8ba2e8ba2e9ba173ba6bbba2cbba2d5ba2bbba6c5ba2bbba6bbb62e8af2faba2e8ba6e8ba6bbba2bcb556cba6e8ba6bbba2bcba6bbbad765158060180e0180d4d545515455554d4f53082 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_320 : wideChunk book at3 at4 0 320 8 0x300c02bcc0300c03004c300c02bcc030137300c0300c0300baf00c0300c00db2cee862ee8b4ae8602e8142e8aa6e8c2aa6a98c860180601802618060178dd2596017c601806018060178dd38031380601805d18add178df4c55f5545f4bf89f685f58554d53190bc700c00dcc02e9bc4b2c0300bc6e9bc7016212fbc6f1c06a6c06d2c057e13ad0c06a9c070ac06a6281806018060180600c4e01805d6c460180579806016b5d175dad806015e60180579745d794601805d175963745d7545a56509b6530f65553656155354c782e8ba183ba2e8bead560ae8ba2fbc0581ba6d8ba2d6ba2bcba2bb61985ba2bcba2fab0f34ba2bbba2c3beebcc06e2ba2d6b0ee8ba12eba2e8ba4daba6d5ba2e8ba2e9becb0ba6e8ba6fbba6e8b0ed55f2fbaaed553d745d0c260174587745d17425b745d1655d17d9b3745d36ae0174551745d0c1e01745d1745d173dd1805d199dd1745d165601805d174301745d06c5d174d958015f7460174601742f7545d154262ba2faba2d6ba2e84b6e8ba301bc4aeba6faba2f8ba2fabe982ba2d6ba2e8ba2e8c06f1ba6faba2f8beb32ba30bba2faba2fab557fba2faba2e8ba714ba6faba2a8ba701ba6faba2d6be97ac06a8beaa850180e037160174587741b3745e38095d745d180dd36ade380db780e02c0e0178e037de0378e036dda380e01806037dafd80a5980d5180e0380e0380e0380af380e0354212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_328 : wideChunk book at3 at4 0 328 8 0xc0300386e9bc4b8c56f1bc6fbba6f1c0531bc6f1c06a6c0581c073515ed0c0735c06a7c06a62598060180601803278ae0180601805798060175e0180601801bc5b5d1545d1545d02a5d0c7dd154dd153d4d5315ec0300af300c0300c0300c0191c0300af300c0701c0300c0300c02fbc0300c0301c06e8652e8b4ae8b46e814ee8aa6e8a9efba98cd6018060180601803238ae0180327806018060180600c4e2b806017462b743257455174617740a57431d7454f8a54c5caebc0301c571562301a9ad2b4451636a9a9ea612d8060180600c8e0180601805f780e0180601806015e601806015e601805d17dd8b80601745f7745f764591655a365321655676554f5ce126e2e863ee8ba2e8ba2e863ae8ba2e7636e9b56e8af2e8ba2edb2ae8ba2e8b2aca61ee8ba6cabaae8ba2caba2e8ba6e7ca6e9b56ecba2e8ba6e72d6e9b56eac3ae8b2ee9b9ee9b2ae8b2ee7b16e8b2d365d1745d174595745d17d5d1745f780dd36add16b5d16ad95745d1745d16add16add16b5ab745d1655d1745d373dd165dab745d174df65a5d36add161dd37ddd36add161dab635f6c65ab63a58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_336 : wideChunk book at3 at4 0 336 8 0x2e8ba1aaba2e8ba2e86a6e8ba1a8ba2ebbeee8ba2e8ba2e8baf00ba2cbba2e8ba300ba1a7ba2fbc02e8b2efbba2e9aa700ba300ba1a6beefb3857434b745d176ddb745d174337745d15e5d765df77457976dd1745db745d174317745d3545d16b348d1dd174265745d174dd7555d16b5db745d174dd65cdd36ab45875d1545d375dd3655d165b42d05d762dd6cfa9eba2d5ba2e8ba2e8b56edba2faba2e8bef01ba2d6bb6e8ba2e8b56e8beae8b56e8ba6d5ba2d6ba2d5ba173ba2e8ba6ebba6caba2d6ba2d5ba2d5ba70dbeec5ba2c3b56e9beee9b56e8b0efbb16fbb153b6018033d8060180609805e378e0180601806018060378e01805d0cedd0cd5d1545d185dd159dd153e0353154c0300c03004db00c02f1ba4b8c0193c0300be300be300c02c3c0300bc6e9c0300ba310ba2f1be999be982beaa8166d0beaa7a9aa6349806018026780600ce601806018260178de38060178e0180601806038060178dd0cddd0cc5d1545d185dd02c5d153e0353186ba2faba2faba2d5ba19aba2d5ba2fac06c5bc6dbba2faba2e8ba2e8ba301bc6e8be2fab36e8ba2e8beae8ba6faba2f8ba2e8ba6fbba6a8ba2f8ba701ba6faba2d6c06dbc06db4617d3337d5aacc5ab7d58b6ddf56d646c95f56ab157d61b7d58a79d8a6fb2f7d32d62d8b86dab62d8aca94a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_344 : wideChunk book at3 at4 0 344 8 0x300c0300c02f8c0300c0300bc6e9c0300c0300c02f8c0300c02bcc0300ba2e9c3700c02e8beee8bc6faaa2fab46fa6cacab42faa9f02a98dc60180600d6e0180579805f780e0180601806017de018060180e0180e0374355745a574363740c3745537454f7dd4c5cb00c0300c0300c0300c0300c0300c02bcc0300c0300b0f00c03006c300c02bcc0301baf00baeebba2d2ba184ba1afba060ba2a9ba2a7b9ea6385806018060180600ce601805f780e0180579806015e6015e6017ddd6716018057980601745f761e01805d17d977745f7545a56535d650bf655536554f5354c7d300c02f1c03006b700c03006af00c06f1c0300c0300c0700c02f1ba1acba1a9ba2cfba30bba05eba2cfc06ce2bd806015e601806018035780e038060180601805f7806018060380603745d0d45d1695d168dd02edd154dd1545f753172c0300c0300c0300c1300c02bcc06f1c0300c0300c02bcc0300c02bcc0300ba2fbb6f00c02bcba301b6ee8c06bbb16d2b2ad1b2ad0b2aa9b2aa8b16a63c180601806009b60070e01806018060180601805f7805d65d5d0d2dd0c1dd18b5d02e5d18b5d18b62f8b94a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_352 : wideChunk book at3 at4 0 352 8 0xc0701b5700ba2c3ba0e5ba2f1c04c0ba2e8c06e9b56f1c06d6c0700bc701bef01bc701b6ed1c0700c02fbc0701c0301bc7004f701aa301c0701c0701c07016e701c05095d16add161dd174595745d17d5d1745f780dd3745d15e5d161dd16ad7764dd161df765d79745ab74dab6c5d161dd174595745d174dcf74dab745ab745d174df65fdd3745d37ddd3745876ab717dd9765a80ba2d5ba2e8ba2caba2e8beae8ba2fbc06e9b56e8b5ad5b1ee8ba2d5ba2e8ba2bbba2e9ba2d5ba2d6b56e8ba2caba2e8ba6e7ba2e8ba6fb2fae9b56e8b0ed5b1ee9ba2e9b56e8b0ed5b1afbaa2d54d96b58d6b586ddd876b37561dad7137365dacdc5876b5875edad6adad6358765a7965d97651c761d876adc45ed9561972c0300c0300c0300c02bcc0300c03004ef00c02bcc0301baf00c0300c0300c0300c013ac0300ba2ebbaee8b4ae86dee861ae818ee8aa6e8a9ee7a98eb6018060180601805ad806017de0380579806018036d8036b805f775e018060161e0161e01805d17d979745f75de6cda5a15db0b5de255dd4f5354c75b00c02f8c0300c0300c0300bc6e9c0300c03004ef00c02f1ba704c0300c02f8c0300c02e8c06e8bc6faaa2fa6cefacd062b42faa9edba98dc5d16adab745d1745d1745f5745d17de03745ad6add1745d1745d16add1745ad6add174595745d174dd774dab74597745d174df762dd36add161dd37ddd36add161dab635f762dab63a44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_360 : wideChunk book at3 at4 0 360 8 0xc0300b0f00c0300c0300c01bdc0300c0701c0300c0300c02fbc0300c06e8aa2e8aa2e8b46e8aaae8aa6e8a9efba98b96018060180600dee2b8060193601806018060188e01805d18add0df5d1545d185dd1555d1545d153e2953154baf00c0715c0310c06a6aa2d1aaaa8aa6a7a984b601806018037b80601806017de03806018060180579806018057980601745f762e01805d17ddd17dd515459568d94de5955559553d73849b8ba2e8ba2e8b2ae8ba2faba2e8bef01ba6d5ba2d6ba2d5b2ae8ba2e8ba2d5ba2d5ba6d5ba2d6b56e8ba2caba2e8ba6e7ba2cbb56e8ba2e9becc2ba6d5ba2c3ba6fbba6d5ba2c3b56c6ba6d5bed8cb56c7501745d1745d17d5d1745f780dd3745ad74579745776559374579745f561e1d74577745877dd7980dc5745ad61dd17427f745d174dcf74dab745d1745d37ddc574dd174df774dd161dab635f761d869b2e8ba2cac02e8b0ee8ba2e84fae8ba2caba2fb396e8ba6d5c02e8b0ee8c02e8ba2e8ba2e7ba300ba2c3ba2e8ba2cac0300ba2e8c0300ba300c02e8392e8ba6cac00c1ba300ba300ba1bbc03004c5745f5745ad745d09f5d1746037898174df5745f1745f5745ad745d1745d180de374df5745f17d5b974617745f5745ab745f580dad61dd17d5d17c5ad745d174e2974df57460774e0374df5745ad7d37580dad6b29e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_368 : wideChunk book at3 at4 0 368 8 0xc0300c0300c0326c0300c0301c0300bc700c02e8ba2a6ba335ba2abba2aaba335ba2a7c06a62598060180601806016b62b806018060180601806017c60180601806017462b743877455174551740cf743857454f8a54c5f300c0301c56f1c06a6aa2a8199c1aa6a7a98465d1655d1745d1745d0e15d1745cee0dd36add161dd1745db655d1745d1655d174dd1655d3655d5745ad745d1655d1745d373d9574dab765d1745d37398774dab755c37457974dd174dab7459773d7774596a2b00c02bcc0300c0300c9b00c02d6c0301c0300c0300c02ebc0300c0300c0300c0300ba1c0ba2a8ba2abba065ba2a9ba2a8a9aa6335806018060193601805e3805f180601806018060178dd38062380601805f1746017c601805d1805d178df4dfdf5545f555e35555f55454d531c2c0300c0300c02e9c02f8c0300ba6f1c0710bc6f1502f1bc701a9b01aa301aac64aab01aa701aa301a98a5601806018060193601806018060161e01805d780601801bd805d1545d1545d1555d1545d154dd153d4d53154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_376 : wideChunk book at3 at4 0 376 8 0xbaf00c0715baf00c02ebb5aebbaf01baf00c0300baf00b0f00c02ebbc6ebc06a8aa2e7aa2e772ee7aaae7aa6e7a9ee7a98c3601805d38060174dd174601805d174dd3745d3655d375dd3745d35ddd1805d374dd174d7774de386dd174dd174dd174d9574dd774dd36add374b9475ae9ba6e9ba6e9ba6fbc06f1c36e9beae9beaf8ba6e9ba6e9c06fac36f1ba6e9ba6f1baef1c36e9aeef1ba5c9bc6e9bc70dba6d5bc6e9bc6fbb16f1c36f1c370d721046018060180601805ad806017de0380579806018057980587805f78060180601805877de0161e01805d180579745f75dd51655555dd575de255dd4f5354c7ab00c0300c0326c0300c0300c0300c02fbc0300c0300c0300c02e871ee8c5ae8aaee81a2e8c5ae8c5b17c5caa5d17438f745d174601805d1806018060174601745db745d1745d0e05d1745d35de01745ad74601745db745d1745d1745d3745d354601745ad745558060062dd174df5805d1805d165e02e3258c0300c0300c9b00c02f1c0326c0300be300c02c3c0300bc6e9c0326c0300c02f8bc700be300c02e8c02e8bc6fa716faaa2faaaf1aaaafaa9ea6a98eb5d17d5f4e2dd17d5d17d5d17d5d1745d17460378dd17c5db74387745f5745f56ab7f745f574e1b745f57437d745f5745ab745f580df586dd386dd17d5d1745d395dd3745f174e0374dd180e02e226c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_384 : wideChunk book at3 at4 0 384 8 0x146bc700ba2f1bb2f1c05d2c02e9ba5d1c0300bc6f8bc6e9bc700c02f1ba2f1c02f8c02e9bc70175301aa301aac6faab01a9b01a9f01a98dbf4ef1c05d2bc6f1c0737c0300c06d6c070151700c0301b5b01c0300c06d6c0700c0700b5b01c0701beafbaa2fbaac6eaaafbaa6fbaa2fba9efba98eadd1745d3745d978e037d5e374dd378e0374ba178de2a25e378e035360354603558db5560354e035360353954e8e6f7dba175e0175dd175e0175d7975dd775b9f745d75ddd78057974dd75455173d5573d5173d5373d4d73d4f73d4c5eee8ba2e8c0300ba300c0300c02e8ba2e8ba2e9ba2e8ba6bbc02e8b5b00ba2edba2e8ba2e8c02e8b5ae8ba300c02e8ba2e9beb00ba300ba2cbba1ce3ad745f5745f5745f5745d1745d17460378dd17c5db74399745f574e1b745f574e1b745f5745d17d5d17d5ab74dd17d5d3745f5745d174dd174dd17c5d3745d3745d380b9a87300c0300c0300c02d6c0300c0300c0300c0300c02f8c0300c0300c0300c02e8c56e8732e8aa2e8aa2e81b2e8aa2e8aa314a98c860180603805e380d4d5455035d5154d515308c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_392 : wideChunk book at3 at4 0 392 8 0x1806018060180601806018060180601805aceddd0e8dd0ee5d1545d1555d1545d153dd15454d53136c0300c0301742a6aa2aaaa2a9a9ea8a984176efbbaeebc02ebbaf00baf00af2ebbaeebc06ebbaefbbaeeb73ea8b4ae776ae7aaae7aa6e7a9ee7aa2e7a98aee0180601805ad806018060180601805d7806018060180601805d17cdd1545d155dd0ec5d154dd153d4d53154c0300c0300c0300c0300c02d6c0300c0300c0300c02f8c02e8c0300c02e8766e8aa2e8aaee875ee8be6e8a9ea6a98b96018060180de35355155bad7cd5353d4c20ae8ba2e8ba1d8ba2e875ee8ba2e775ae9b56e8b0ee8b2acaba2e8ba2e8ba2caba6e8b2ae9aeee8b5acaba2e8b2ae8b2aedba2e9ba2e8b5aedba2e8ba6e8b2ae9b56e8af2e9ba2e9b56e8af2caba6d5ba2cb51575a8d80e0180dd0e9dd780601745d1803ab54556385535354f530d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_400 : wideChunk book at3 at4 0 400 8 0x2e8ba2e8ba31aba2e8c06e8c6ae9beae8be2e8ba2e8ba2caba2e8c06f1ba6faba2f8ba2face6e8ba2e8beae9ba2faba2f8beae8ba2e9ba2e8c0efaba6e8ba6faba2d6beadcba6faba1e049d73dcef160380df77de037ddcf7ddf774dd17ddab80df773dd3745f76adcf7ddf774dd17ddab7ddf774dd17ddab7ddf77dd8b7ddf77ddd36adf774586782e8ba2e8ba2e8bc6e8c6ae8ba301ba6d5bc6e8b5ae7bc701bef01bc701ce301c06f1c0548aa301c0701c0701c0701b6f01c04c85d1745d174595745d17d5d1745f780dd36add16b5d16ad95745d1745d1745ab74dd16add16b5ab745d1655d1745d3745d165dab745d174dd1655d36add161dd3745d36add165a30c0300c030078700c01e0c0300c02c3c02d6bef01c02cbc0300c0300c02cbba2d5c02d6b2ee8c06d6632c7c0300b2f00c02e8b2b00b2ee8b9ecbc0300ba2d5c02c3ba2fb31ae8b5700b0ee8c01315d1745d1745ab745d16add1745d77ddd36add161dd15ddd1745d16add1745d37459574d77745ad745db74577745db745d3745d16b5db745d174dd15ddd36adb17457974dd174dab7457974d77745969db00c02e8ba300bb6e8ba2e8aef00c0300ba300ba2e8ba2e8c02e8b0ee8ba2e8ba2e8be6e8c0300ba2e8ba2e8ba6d5c02e9ba300ba2cbba5d5ba2e9b5700ba1dfba1de425745d1745d1745d17d5d16add17d5f780dd16b5db743b9745d17d5ab74dd16add3745d16add1745ab743b374dd174dd16b5d386dd174dd174e1b7dba974e1b745ab74df6eea26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_408 : wideChunk book at3 at4 0 408 8 0x1eabade97a2ebbaee8baeebbaeebbaeebc02ebaf1e7ac6e778ae7aaee7c5ae7c5ae7c5ee7c5895e0180579806018060193601805ad806038060180601805d780601806018060180601743cd7455174557740e574553745515354c66b00c0300c0326c0300bc700be300c0300c0300c02f1ba700c4700c0300be2e8c02f8c0300ba300ba2f1be9e5beaa8beaabc6ab1beaa8a9aa63858060180601805d3805f18060174de380e2178de2a55e378e035360354603558e358e0354e03546035314aba2e8ba2e8b2ae8ba2faba2e8bef01ba6d5ba2d6ba2d5b2ae8ba2e8ba2e8b56e9ba2d5ba2d6b5444ba2e8b2ae8ba2e9ba2e8b2ed5ba2e8ba6e8b2ae9b56e8b0ee9beee8b0ed5b1ee9b56e8b2d316016b6016b6018060180597806017c6018060378e0161e016b6016b587635d1656016b6016b59780601806016b5d1805ad8060165e01805d180601805d1805977460084ae8ba2caba2e8ba2e8c6ae8ba2caba2fbba2e8ba6d5c02e8b0ee8ba2e8ba2e7ba300ba2c3ba2e8ba2e8ba300ba2e8ba2e8526e8ba2e9ba300ba2e8ba300ba300ba2c3ba30044d746756add1745d0f25d0f1dd173dd174d9574577745d1745d1655d17459573bc573dd3655d1655d1745d17459574dd1655d165d95745d174dd063dd3745d3745d37459574dd0f0a3a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_416 : wideChunk book at3 at4 0 416 8 0xc02f1beee9bc700c0300c0300ba700be300c02ebbc6f1bc6ebbc6f1c06a8c06a6c06abb9eaac06a9c06a7c06a62d17460176dd180601745d18060180601745d1745d0f35d174dd1745d35de01745ad745d1745d174601745ad805d1745e5745d1805d180601745d174df5805d1805d165dd0f9a26c0300af300c0300c0168c0300b0f00bef00c0300c03007ab00c0300c0300c0300c02e87bae8aa2e87cae8aaee8c4ae8a9ea6a98cd6018057980601806018060175e0180601803e3805d17cdd1545d19d5d1545d1895d153d4d5312cc0300c0300c03005a300c0300c01efc0300c01e9c0300c0300ba1f0ba2f2ba2cfba1e4ba2cfba2cfb3ace2a98060161e0180601803df8060180601803d18060180601806017456374551743c77455774625745515354c552e8ba1eec02e8ba2f9c0300ba2e8bcae8ba2b1ba300ba2e8ba2e8ba1e7c02e8b2ee8ba2e8c02e8b2ee8ba2e8c02e8b2ee8ba2e9b2b00ba300ba1edba1ec3d5745f5745f5745d1745d1655d17460378dd17c5db745f56abcb745f574d8b745f574e1b745f5745f59cdd1745f574dd17d5d3745d1745d3745d3745f174dd174dd174e02f5a26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_424 : wideChunk book at3 at4 0 424 8 0x301c02c3c0300c0300bc700b5b01c02d6c0301bc701bef01c0701bee02beea8aa2a8beeaabeea9beea7beea62bd75e018062b75dd7805d7806018040354550fd0e754d4f530bec5700c0315b5b15c571580300bc73dc0300c56f8cfddbbc715c0300c0300ba6f1c51ffaa2a8c52a8c51f9c52aaaa2a7c52a63219f60375dd79edd775dd780dd775dd778dd775e0375e059e55173d5173bf173d5573d5373d4f73d50502ebbc701c5700baef1c06a6aa2a87deaaaa6a7a98505d78ae0180dd7805d775d8b75dd778dd775dd78060175dd375d91645cf645ceff5cefe5cf555cf53dcf84954b9ee77f714b9ea8baee7b9ee7376e7b9eebb9ee7b9ea8b9ee7b9ee7b9ee77f2e7b9ee7c06e7b9ee7b9ee7aa6e7b9ee7b9ee7b9ee234973bf775dcefd5cf8a3f373dd773bf0fbbed6add762dcf73e7773dcf73bb573dcf65dce6edcf653eb73dad73dcea5dcf73dcf61dcf73dab73d7973dcf73dce645cf6abe970dcf5e5cf73d9773dab73d9773d9765a9e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_432 : wideChunk book at3 at4 0 432 8 0xc0300c0300c0300c0300c0300b5b00c0300c0300c0300ba300c02e8822e8aa2e8aa2e8aa2e8aaae8aa2a6a98af60180601806035355154551555535454c20b00c0300c0607aa2a8aaaa8aa6a7a983c5d7806038add7805d780601545515440b5555353d4c2aaebc5700c06ebc0300baebcbaeebbc6ebc0300baec3baef1baf00c0300c02e9bc6a8aa2e7aa2e781ae7812e7aaae7a9ee7c24c85cf73c0b8a5cf745d773dcf73e0173dd173d95805cf805d1805cf73dcf025cf73e0173d8773dcf73e0573dd173d958060174601806006bb018033ebaeeb38aebbaeebbaf01baf00baf00baef1baf01aa2a8b9ea8b9dfbb9eaab9ea9b9ea7b9ea629575e2b75e0175e0380c0754550fed5554d4f53096 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_440 : wideChunk book at3 at4 0 440 8 0x2f1c0300bc60ea9ac8b22aab22a7a983c6038060353551545555455353d4c1bb00bc700c02f1836a6aa2a8aaaa8a9ea6105806018060384d51544195555153e121e2e8b2ae8ba2e8ba2caba2d5ba2e8b9e0cba6e8af2e8b2acaba2caba2e9ba2caba6e8ba2e8ba6e8ba6e8b2ee8aeee8b2ae9baae781ae8b2ecab6ae9ba2e9ba2e9ba2cb425805ad80601805ad8060180e016b60180601806018060378e0180601805d18037b8060174601746016ac176ad518d5516ad556ad4f84e126e300c0300bc700b5b00c0300c02f1c06fbc0701c06fbc26fbaa2a8aa2fb82afbaaafba9efbc24965956ad776ad776ad73055b16ad53655956559575594de5b1655775ddd55ddb15ddb56c5956c5776c59504954 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_448 : wideChunk book at3 at4 0 448 8 0xba2e8c02e8af2e8ba301ba2d5ba2e8c06e9b5701ba2c3c02ebc06fbbeeebc06fbc02fbbeef1beedbbeefbbc700bef01beedbbef01beefb85f01beefb858f55e37d5e37d6035de036ae036ade37d60386de3825f56e5e378e0380e0378e036dd8b78e096dc1b78e0378e0378db780de380df780df77dde30ae0380e0380e0380db76dc2889b00c0612bef00baeeb38aebc02ebbaeebbaeebbeea8aa2e7a9ae7aaae7aa2e7aa6e7a9ee7a98965d174601745d17460180601805d1745d1745d1805d165dd174601745d1745d15ddd1745d300e0174587745d174d95805d1805d165dd1099b8c0300c0300c0300b5b00c02fbc0700c02bcc0300b5b00c02e8bace2c0300b0f00c02e8c0300c02e8c02c3ba300aeea8b2aa8aeeaaaeea9aeea7a9aa63c180601806018062180601806016b60109601005d108dd1545d1545d1555d1545d153d4d53122ba211ba2e8ba2e8b56e8b56e8ba338836e8af2edba2face6e8772e8ba6e86fae9ba2f3ba2e8ba6e8ba6e8b7ae8b56e8822e9c372b7fee9b62e8b7ad5842e9ba2e9ba2e9d020f46180e0180d4d545515555154d4f5306e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_456 : wideChunk book at3 at4 0 456 8 0xc0300c0301c02f1a9aa8aa2a8aaaa9a9ea61198060380601805e3805ad8060178e037dde380e0380df7535f754551545f7555f754df753df753136ba2fbc02ebaf2e8ba301ba2d5ba2fbc06fbb0f01beeebc06fbb8afbbeef1beedbbeef1c02fbc06fbb6efbc06fbbee1dbeefb858cd5e37d5e36de0362e036ae036ade36dde3825b76e5e378e0380e0378e036dd8b78e096dd53075e380de380de36de0378e037de037ddf77dc3980e0380e0380db76dc2884b00c0300c0300c06f1bc54ea9aa886eab1d6a9a9ea61558060180601805e3805ad8060178e037dc310d60380e0380df7535f754433555f755df7895f753df75314ac0300c0301c0301bc6a6aa2a8aa2aaaa6a7a984b60180e018060178e016b601805e380df70c5e380e0380df7535f754551545f7555f754df753df753140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_464 : wideChunk book at3 at4 0 464 8 0x6018056380601806018060165e018059773e011860180597806018060165e017c60165dcf71597806018060165e018059773c5f73e0180601805db65c4373e0165dd173dd573d9517244a95e3885e378e0178df716c5980dd378e0178df178de380c5380d5780d503f55580d4f80d4d80d504fef1c0701d062bc0701b6f01c0701c06ebc0701c06e8c0700c0620bee2abee28aa2abbec7dbeea7beea6beea82bd80c5380df77dc517dd7380e036dd8b80db762e7180df780df780d8b7de1b80df562dc37de037ddd77ddd77de1b75d7762dc375e0313df77ddf786df76ad8b0fdf77ddf77dd8b7dd8b62c4c96300c02bcc0300c030054300c02d6c0301c0300c0300c0300c030088300c02fbc0300c0700c0700ba225ba2a8ba2abba07cba2a9ba2a7beea638580579806018044980447805f780601805798060180601745d762e018057980601745f762e01805d18058b7de011144365557650f76562d6562d5ce2e78300c0300c0150c0300bc700be300c0300c0220c02d6c02f1ba700c0300c02e8ba704c0300ba301bc700bea1fbeaa8beaab1eaaabeaa7b6ea6385806018060180de378d4d5443d55df354d4f53096 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_472 : wideChunk book at3 at4 0 472 8 0x17ddf780df715e037de2b80e857dd8b746017dd877ddd1805f761df7746017dd87746017dd7975d519c55175d5575d5375d4f75d4d75d506e2a4f560375e018047d55e2c4262d8b62f8b08b8fb00c0300baee7beeeb8aae7c02fbbaefbc0300baee9ba2ebaeeebc06ebb16ebbaee9ba2ebaef01c02ebba6e8baebbbeeebb16ebba6e8bae25beeebbaeb9beeebbaeeb8f51347575bd580dd78046d8b62c41e2d8b62f8b08cc06fb8e6fbbee3cc063bbeec5beefbbeee8beefbbef00beebcbae35c5b16bac82baf16baf16baf17baf162a980e0380e031d47380df71be02f4e0380e037460380603125f71c5f71a59f67df640df767df7675f76794abef01bee37bede8beefbbeefbba2fbbeefbbeefbc02fb88eeb8cf16aaeeb202ebc5aebc5aebc5eebc58a55d71b46b805cf7ddd71a5d773c678060175bcf75dd775dcf75c6575dd774dd775dd75cdd775dd775e2d75dd175c4575dd775d7375dd775dd7189cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_480 : wideChunk book at3 at4 0 480 8 0x5d1745d16add17d5d1745ab745d180de3745f17d5d16add17d5d1745d1745d3745f574df5745f1745ab745f580d8b745f5745d174dd174df57c5d3745d37d5d16b5d35de0324230be2f8b5af8b72d6b0e4db5af889e15b5af8b7af8b5af8726f865ad6be24cbe0e9af2bc3babcaec9f28180e037ddf77de037dd8b80df57de036de036dd8ba06037de037de1b80df57de0362df762e0325df775dd7256037d5f775dd724e03245f786df76adf77ddf762df762df762e1a8c247b6ec591ac5b6ec5b6edcb16db8520f7addd736c5916c571195b14f7912433a6c53a2c5b16c5b14a06018060180601805ad806017de03806015e601805ad80601745d721601805ad805ad805d180601805d180587746015dd51655515dd555dd535dd4f5354c7aae8ba2e8bb6e8ba2e8b56e8ba2edbaefbba6d5ba2c3ba2e8bb6e8ba2e8ba2e9ba2caba6bbba2d6aeec7ba2e8aeee8b56edba2e9ba2bbba2d6bb6e8ba2e9ba2bbba6d5b62e1ba2bcba6e8ba6d5ba2bcaeee9b56e8b2d545f6f545b7de0380dd180600a9dd1806018055120d5642d5353d4d540dcf560380df7166037de2b205f7746017dd877ddf7746017dd877ddd1805f761dd1805f761dd75447f555d755dd7895d753dd7535d7541ad = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_488 : wideChunk book at3 at4 0 488 8 0xc0701beefbbef01bef01b6efbb1701beb01b6ec5d0301bef01bef01b16fbc3701beac5b86fbc06fbbaefbbaefbc36ebaeeebc0658beefbbef0dbeed5beefbbef0dbeec5beec5b14c9489805f17c6017c6017c601806078060178e017c6017c6017c601805f1806018060178dd380607805f1805ad805f1745f5805f18060780601805f1746017c601805d1805d180226c02f8c02f8c02d6b5b00b5b00b5ac358b00b5b00be2f196300b0f00c0300b5b00be300c02d6c0300bc6e9c02d6c02f8c0300c0300ba300be300b5b00be2f1b6f00be300c02e8c02e8c01275e32bde36de032b6032ae0362de36de036dd8b80d8b78df16ddb978de380e0380de380db778df180de38262978e0378e037d5e37c60378db780df77dd5178df180df780df580dad80e0293ae8beafaba2e8ba2e8c0629bc6e8be2edba211ba2e8ba2faba6e8beae9ba2e8b56e8aee5494ee8b56e8beae9c36f194ae8be2fa946e8ba2e9ba2e9ba2f8ba6e8ba6e8ba70191d185d16aca127dd17d5d16adab70dd16adf762dd16add36c5d16b5f56e5d1745d16adab745d16adf714603745ad6add174595745d174dd0cc5d3745d1745d3745ab74dd161dab26dd3745d3745d37dc8c9dae8beae8beae8ba2faba2e8ba2e8c06f1ba2f8bb6e8bcee8beae8b56e8beae9c36e8beae8bcee8ba2e8beae9ba2faba6fac36e8ba2e9ba2e9ba2f8ba6e8ba6e8ba70192d0e5d374dd374dd374dd77ddd36add974dab6c63374dd374dd378dd2cbde374de36c5d37d5d374de374dd37d5f178dd378dd378e1b74d7778dd724de386dd7271f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_496 : wideChunk book at3 at4 0 496 8 0x300c0168c0300c0300c0700b5b00c0300c0300c03018b2f1c025fc0300b5b00ba300c0300b5ae8c02d6ba300b5653b56a8986aab56abb56a7a9aa63ad8060174df0b3dd374e0174df174dd374de3805d3805f18060180601095d374dd374de3295e3545e3535e35590f555e353de35319ac0300c0300c02d6c0300c0300c0300d0700c0300c0300ba300c0300c02d6c0300ba260ba250ba2a8ba2a8ba2a8ba2aaba2a7a9aa6349806016b601805ad8060180e016b60180601806018060315de3806012fe01805d12f4bb8060174601746016ac9f6ad51545516ad556ad4f5354c732e8ba2e8bb6e8b56e8ba2fbba2d5ba6fab62e1ba2d6ba2e8ba2edb56e8ba2e8b56fb8ab01ba2d6b56e8ba2edba2e8ba6e866ee9b56e8be2d5b72e8ba2e9ba2d5ba2f8bb6e9ba2e9beae8b0ed5972e9beafb96d4a5d1745f5745f5745f5745d1745d180de3745f176dd179dd1745d17d5d3745f574e1b745f1745ab745e7745ab745f574e1b78cb5745f17d5d1745d3745d3745f174dd174dd174e032ba44ba2e8ba2e8b56e8b56e8beae8ba2fbc06e8b5aedba2e8ba2d5ba2faba2e8ba6e8b56e9ba2e8ba2e9ba2e9be2e8b5ae8b56e8beae9c36e8aeee8b5afa572e9ba2e9ba2e9bee56461745ab79cb3745f5745ab6adc3745ab7dd8b745ab74dab6c5d1745d1745d1745f780dd16b5ab745d1745d174dd0cd5d36add181dd1745d3745d36add161daab15d3745d36add161dd36adf72aa62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_504 : wideChunk book at3 at4 0 504 8 0xc0300c02c3c02d6c0300b0f00b5b00be300c0301bc700b0f00b5b00c0300b5b00be300c02e8c02d6c02d6b0f00be2d6c02c3c02d6c06c5c02d6c02d6c02bcb0d6cc0300ba300c02d6c02d6ba2fac02bcba30052980e037ddf77dd8b80db77de037dd8b80dad7de036de5780df762e036ddf780df76ae036b5f780d8b7dd8b75aed7ddd775d9580dad7ddd77dd8b7dd8b7ddab62df761d8b7dd8b7dd8762d8f7ddab7dd877ddf6a5300c02e9be2e9ba715ba6e9c02e9be2e9ba6e9c02e9c02f8c0300c0300c56e9ba6e9ba6f196af1aa2f199ef1aaf14aaaf1a9ef1a98d25d1745d1745f56add174603745ab74df58685d745d1745d17d5d17460378dd37d5d17c5d1745d1745d3745f574df5745f1745d174dd174dab7c5d3745d37d5d16b5d36add16b230c0300b5b00c02d6c0300c0700b5b00c0300c0300c0301bc700c0300c02e8c5666c0300ba300ba300b5659b56a8c6aa8b56aab56a7a9aa6371745e7745ab745db5ddd16add15ddd16adf731dd16add16b5ab745d1745d1745d17de03745ad6ad53745d1745d174dd0cedd36add17c5ab6e5d1745d3745d17c5db74dd174df5745876accb74df57dcc8a0301c0701bc701c0301ba300c06d6ba300ba300bee63beecfc96cfbeeb3beecfbeecebeecf24580601805ad80601802d180601806018045b806016b601806017c60174601806018060180601805d1805d12a5d1545d1315d155dd0445d153d4d531d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_512 : wideChunk book at3 at4 0 512 8 0xb5ad6b0ec3b0ed6b72c3b5ac5b6ecbb5ac3b1ed6b0ed6b16d668ec3af156af2bcb2abcb0ec3b56bc336bbb0caf5d374dd3765d974dd374dd975c5f7ddd36add974dab6c4e974dd3765d374de374b4578db174df56c5c378dd36c5d374de374db174df5765d35ddb159de374de36c5d35ddb1385e374db178db175cdb78dd739db1392a8ba2e8ba2bbbb6e8ba2e8b56e8ba2edbaecbbeee8b0eedba2e8d0ee8ba2e8ba2e9ba1a1ba6bbba2deaee71ba2e8aeee8ba2e9ba2bbba2bcaeee8aeee8ba6e8aeee9aeed89c2e8af2e9ba2e9aeeeb9b13b59761d7961d7961cb95e5875cc2f65d975e58765d9765596d05795e57b5e579655795e57b5e5775e57b5dd9657aebbaefbbaeebb9ecbba2e7beefbbaeb1ba6e8bada4baeeb9beeb9baebba6e8baeedba2ebaeeebbaee9baed8ba2e8baebbbaeeb9b6ebba6e8baeebbae6cbaee9b55044d77ddd77ddd77dcb775df775d8b755f761dd7755f70b426f9dd77dbbce75d7654d56b4d2d1dd6e333f75dd6aadd775dd7655d76b5d775d7975dd775dab345c375d7975dd75e19865dd76add765dd775a80ba2e8ba2edba2e8ba2d5ba2e8baefbba6d5ba2c3ba2e8bb6e8ba2e8ba2e9ba2caba6bbba2d6ba2edba2bbba2e8ba6e8aeee8b5aedba2e8ba6e8aeee9b56d8b86e8af2e9ba2e9b56e8af2e9b56e8b2d3b6016b6016b601805ad80601806017c6018060378e0165e016b6016b587805ad80587805ad745ab805ad80597806016b6016b601805ad746016b60180597806017460180601746016b5d180258 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_520 : wideChunk book at3 at4 0 520 8 0x300c02cbc03009fb00c02d6c0300c0303c0300b2f00c0700c0300c0300c0300c0300b9f00c0300b2f00c02c3c0300c02e8c0300c0300b2f00c0300c02e8c0300c0300425805873f55180587805ad61cfb805875e4f9805877dd8b80587806018058761e01805ad8060161df7196038060165e0161e018060174600d3e0180587806017460161e01805d1805877460096300b0ecb9ef00b0f00af300b5ac39eb00b0ebcb1efbae700b0f00c0300b0ec3c0300b5b00c02c3beeb9c0700c01edc0300c0300ba30069b00c02c3c0300ba300b0f00b0f00ba300b0ee8c012c5f73ccf17ddd780df73bdf775ced7ddf775d8b75e017dd877ddf780df77ddd75ce0175e02f65d1805f6d3df77ddd1805f761e017dd87745f76ae01805f761dd180208ba2e8c0300ba3008fb00c02e8c02e8ba2e8c02e8b5ae8ba2e87bae8ba2e8b56e8ba2e99d700ba2cbba2e8c0300ba2e8ba6fac02e8c02e8b2ee89aceb5d1745d174601805d1746018060174601745db745d15ddd1745d174dd174601745db745d1745d174dd1745d36add174601805d1745d37d60174601745bd744de7fb00b5b00b5b00b5b00b5b00c0300c02f8c0300c06f1c02cbc02d6c02d6b0ec7c02d6c02c3c02d6ba2d5c02d6c02cbc02d6c02c3c02d6c02c3c02d6ba2cac02d6c0300b2f00c02e8c0300c02e8c02cbba300515745d1745db76dd1745d16add17457775c617ddd161ddb745d176dd15ddd1745d174dd0d25d174577745d174dd15ddd16b5db745d174dd15ddd36adb170dd15e5d3745d35ddd15e57738dd35ddd737276 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_528 : wideChunk book at3 at4 0 528 8 0x301c0700c06d6bc701c0301ba300c0684c0301ba300c06d6ba300bee85beecfc96cfbeef2beecfbeecebeece2bd806015e6018060180509806015e60180e038060180601805f7806018060180e03744ff745a5745a374125745537454f7dd4c64300c02eb59ef1bc700baf00c03009d6a8a9aab246a9a9ea617d745d1745d174601746011b601805d1745d17cdd1745d1745d3745d174d77805d13f5d1745d0f75d1745d16add1745d341e01745ad745d1805d1745d174d95805d1805d165dd13ca3aba2e8ba2bbbb6e8ba2e8b56e8ba2edbae35beee8b0eedba2e8a0ae8ba2d5ba2e8ba681a02e89fabbb1ee8ba2bbba2e8ba6e8aeee8af2bbba2e8ba6e8aeee9aeed8aa6e8af2e9ba2e9aeee8af2bb9eee9aeeeb9e14f5d16add1745ab745f7745ab74dab6c5c3745d1745ab6add1745d16adf71a603745ad6add1745e5745d174dd0d4dd36add181dab3edd1745d3745ab745876add3745d36add161dab3d5d36adf73ba6cba2e8ba2edbb6e8ba2e8b56e8ba2bbbae33beee8b0eedba2e8ac6e8ba2e8ba2e9ba1a8ba6bbba2cbaee7cba2e8aeee8ba2e9ba2bbba2d6bb6e8ba2bbba6e8aeee9aeed8aa6e8af2e9baee8af2bbaf6e9b56eb9d94f601805f7806017ddd780597745f78060175dd3745d73fdd780dd762dd7745d75ddd3745d75de03805d175d7774dd175d777ddd762dd774dd17ddd775d737ddd36add775dd675230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_536 : wideChunk book at3 at4 0 536 8 0x300c06ebc065ed0b00c0300baf00b5aebc02bcc02ebbaeeba5afbbaf01a56ebbaefbbeeebbaefbaa2a8b9e94b9ea8b9eaab9ea9b9ea7b9ea638549e037de037de032edf780df762e0375dd77de03495d748dd77ddf6ac5f77ddf77ddf77ddf77d99d7ddf762d5169521479335555354d5153d4d531d6c0300c0300c0300c03008eb00c0300c0300ba300c0300c0168c0300ba28eba28aba2cfba2cfba2cfba2b3ba2cfb3ace2f9805ad80603805ad80601806018060180c7378e018051b806017451945e01805d1805d1805ab44dab67d9f67dab59dab67d9d6719aba2d5a2a89ba2d5ba2d5aee86ba2d5bee85ba2d5ba2d6b56dcba2e8ba2d5b56e8ba2d5bee38c06e8b5ad5aa6e8ba1f0ba2e8ba6e86b2e9ba2d5ba2e8ba6e8b56e8b0ed5936e9ba2e9ba2d5ba6fba213b6018060180601805ad8060161df780e0180579806016b601805d175d0f8060161e01805d1805878060161dd180587745f75dd51655515d92b5dd535dd515354c7fb00b5b00c0700b5b00c0300c0300c02d6c0637bc700c01efc0300ba3006af00c02e8c02d6ba301b5686b56cfb3ecfb5494b56cfb3ace35d80e037de0175e0375df762dd1805f75e5f7805f7746017dd87805f761dd1805f761dd1805d7545cf545d649dd754dd753dd7535d7531ae = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_544 : wideChunk book at3 at4 0 544 8 0x300c02ebc068ebaeebc02ebc0300c0300c01f1a0ea8a8aa8262a9a9ea61cd806018051b806015e60175e0180601806011e60180601806015060174505745517454374551746257454f5354c5a300c028cbaeebc023bc0300c02a0bc681aa29faa097aa6a7a986460175d7980df778e0345e037dd0f80e037dd8b80d3d80e0378e0380df762d3b78d3980e0380e037dd017dda54dd357d92d7dd537dd4f7dd4c70b00c02d6c0300c0300c0300c06f1c02d6c0300c02d6c0300ba300b5b00c0300c02e8c02bcc0300ba300ba300b56a8b5699b2aa8b56aab56a7c27093ad8060375e03305d775e0161dd7805ad80601805d7805ad75e016b60175dd77de0375dd77ddf775dd775df75455173d3173d5173d5573d5373d4f73d4c78300c0300c0300c025fc0300c5618c0300af300af300ba300c0300af300c02bcba2eba5b00c02e8c02bcba300aa2a8b2aaab2aa8b2b12b2aa7a9aa63ad806016b60180601806018060378e01805ad80601746016b6018057980601745d74ae01805d1805d1805ab545ab4bd95545ab555ab53e13849c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_552 : wideChunk book at3 at4 0 552 6 0xba2e8ba2edba1f2ba2e898ae8ba24186ee9b56e8b0ee8b2acaba2edba2e8ba2e8b2ae9ba2caba6bbba2d6b2ae8bb6e8b2acaacee8bb6e8b2ae9baae8b2ae8b5aedba2e8ba6e8b2ae9b56eab86e8af2e9ba2e9b56e8af2caaf6e9aeee8b2d77601802d18060180601806012043580579806015e601746015e6015e60180579805d18060180579746015e5d18059f67d9552d9559d9567d9567d9d671e0c0300c0300c0300b5b00c02c3bef01c02bcc0300c02bcba300af300c0300c02c3ba300af300c02c3ba300b0ee8beed5aeea8b2ab1aeeabaef12aeea8a9aa63e9745db743e5745d1745d130dd17447f0cdd35ddd15e5d165595555d176dd176dd16559559dd1655db58dd1655d3755d1655d1745d17459574dd1655d3655d15e5955edd1745d37459574d77755937459774dd174d77745976554974d9574596be2fabead5b56d5beac5b6f0dbeadcb2afab56fac36fac3b0dbead5aeeeaaeed8beadac36d5c36d5c36d5b18aa5f57d5ab6adab7d58b6de1b7d5b9655f56adf586df4d961b7d5ab5ddd55ddb17d5b586dab86dab86dab51954 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 558 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168)) (appendSafe (wideChunkSafe sound4 g3_176) (wideChunkSafe sound4 g3_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_192) (wideChunkSafe sound4 g3_200)) (appendSafe (wideChunkSafe sound4 g3_208) (wideChunkSafe sound4 g3_216))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_224) (wideChunkSafe sound4 g3_232)) (appendSafe (wideChunkSafe sound4 g3_240) (wideChunkSafe sound4 g3_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_256) (wideChunkSafe sound4 g3_264)) (appendSafe (wideChunkSafe sound4 g3_272) (wideChunkSafe sound4 g3_280))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_288) (wideChunkSafe sound4 g3_296)) (appendSafe (wideChunkSafe sound4 g3_304) (wideChunkSafe sound4 g3_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_320) (wideChunkSafe sound4 g3_328)) (appendSafe (wideChunkSafe sound4 g3_336) (wideChunkSafe sound4 g3_344))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_352) (wideChunkSafe sound4 g3_360)) (appendSafe (wideChunkSafe sound4 g3_368) (wideChunkSafe sound4 g3_376))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_384) (wideChunkSafe sound4 g3_392)) (appendSafe (wideChunkSafe sound4 g3_400) (wideChunkSafe sound4 g3_408))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_416) (wideChunkSafe sound4 g3_424)) (appendSafe (wideChunkSafe sound4 g3_432) (wideChunkSafe sound4 g3_440)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_448) (wideChunkSafe sound4 g3_456)) (appendSafe (wideChunkSafe sound4 g3_464) (wideChunkSafe sound4 g3_472))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_480) (wideChunkSafe sound4 g3_488)) (appendSafe (wideChunkSafe sound4 g3_496) (wideChunkSafe sound4 g3_504))))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_512) (wideChunkSafe sound4 g3_520)) (appendSafe (wideChunkSafe sound4 g3_528) (wideChunkSafe sound4 g3_536))) (appendSafe (wideChunkSafe sound4 g3_544) (wideChunkSafe sound4 g3_552))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 558
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0xafebbb2abb0c2caad2bb0becaaeebe0baeab3ebbaf6bfaeebfacebfbcabfafeccafc2db32cfafc2cb2acab32caad2eaad2e6b96caad2caad2ccbcacaad2eaafeeaad2cab06eaad2bf00d275d374dd365dd215dd37485574dd373dd778d9974d7778d7374d9574d9974d9974dd374dd378dd3665e3665d35fd995a5e3665d35fdd365dd366599795d365dd3665cf6557d60dd374de373d7d78dd574d956656978d9971d7574d7f78dd378dd574d7f78d9974d7f73d736056974d7f74d7f5f852e8abfaeecaaaabb0a2caaec27b2abbaf826baac8aeea9afeaaafeb1afebbafebfb3025092ccb22bf08ecab06caad2b4aaacabc2caad2beb06caad2cab2aeaad2e6aa6cab06eaafaeab26cab06eaad2be005405996c5d5735b0115d56c57c10dde105b164ddf6c03f66555665636659971d980f5c754d980eddf665d55a5d5735c75a5d5735d55a5cd59ddf665df735d55a5df755df7359806ddf5f03893ae8ba2e8b2ee806ee8ba01aba019ba2bbba2e8b2ae7baee9ae6e8b2ee8afee8afee8ba2e8afee8afee8ba2e9bbabeba6bfba2c0ba2edba2bfafeb3ba2bfb2ec1ba2caafeb4ba2bfb2ec1ba2bfba6cbb9eeaafae6ba2caba2caba2e8ba6e7afae9aeeccadee8b02e9afeeaad2e8b02bf002e7afeccba6bfba2c0afc13b9eb9b02e6ba2c08356057965d7965d780c5975ed795ed960bd795f02d6058165d7960551605896002b6057f6002965d9760d975ed8d65d8d65d835fd9765d7b60d5d65d8365d976559760d955a5800059560026962e8ba2e8afee804ae8ba011ba2e8ba010bb00fba2bbb9eebba40eba2cbba2bfba2bfba2e8ba2e8ba2bfba2bfba6e8afee9afee8b02e8afee8afebfacee8afee8afee9b32ccb06e9b32e7b2abead2e8ba2e9baaccb9ae8b2ae9b9ebeba6bfb300dba2c0ba6eaba2bfba6e8ba6bfba2c0b9ebeb02b4745605976001805d8005013605960455003d5165d7b5f00d605816058160581605516000b5fd800258160007605696057f5d5cd5fdcd5f583605815fd92015cb605835fd7c00d7f64d800057f60262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x5d1745d176dd02e5d1740b7745d1655d15fdd15dddc2d5d35ddd165dd15fd7f555d176dd1745d15fd7f74dd15fdd35fdd161d7e195d176dd15fd7f59dd15fddb7add15fdd1655db785d15fd7f7cdd3605d15fdd1745d1655d1655d37457f74d776656f7458174d99745d35ddd16057e0add3755dc2cdd35dd995bdd16059560dd35fdd160424ba2bfba2bbba2bfba2e8bb6e8162e8ba057ba2e8bb856ba6d5ba2cbba2bfafc55ba2edaeee0ba2caba2bbba6ccba2bfba6bfbaab4ba2d6afec4ba2bfba2edafeb1ba2e8ba2bfafee9ba2bfba6bfb32a8ba2d6ba2edba2bfafeb3ba2edba2bfba6c0ba2bfba2e8ba6e8afee9b56ccbdae8b02e9ba2e9b56e8b02e9afee8b01f95d374dd37c5d22a5d3748a774dd373dd778d9974d7778db174d9574d9974d9974dd374dd37757f665e3665d35fdd37c5d36659959dd37c5d3665e365dcf5f5e3665ad725d3655995a5d374de374d9978dd574d956656978db171def74d7f78dd378dd574d7f78db174d7f73d7374d7f78db17559374d7f5f8a4f2ae8146e8aeee8142e8b2ae8bb6e813ee8ba04eba2e8bb84dba6d5ba2cbba2bfafc4cba2edafeaaba2caba2bbba2bfafc4bba2bfba6bfb32a8ba2d6afc05ba2bfafeaaba2edafeb1ba2bfba2bfba2bfba2bfbbabfb32e9afeccaa2e8b5abf0c6e8bb6e8afebfacee8b02e8afee9b02eeaaae8ba2e9bb825ba6d5b32f6ba2c0ba6eeba6bfba2c0bbac2ba2c08ad2acaafed012448afc4711abfae6be11444aa2caaa6bf10ebfb42bfafebf10abfb32a8afc41afef5afc2daceb3afec1afeaab32c1afaaaafebfb32be092ccadc1eaa6bfaa2ccafaccaeabf052beaeabf01143dd374dd3665d2205d374de974dd37707f78d5174d9578d9974d7774d996655574d9974dd374dd3665e374d9974d7f6656f74d9974d996656774d9974d9978dc774d9974d7f6656374dd378dd3665e3665c754dd35fde3755d3655e374de3665d35fde3665d3655e3665d35fde3755d35fb84ba03eba2bbba2bfba2e8bb6e80f6e8ba2f3ba2e8bb83cba6d5ba2cbba2bfafeaaba2bfb2ab4ba2bbba2caba2bfbbabeba2bfba2bfba2edafeb1ba2e8ba2bfba2e9ba2bfba6bfb32b7ba2edba2bfafeb3ba2bfba2bfba6ccba2bfba2e8ba6e8afee9b56cc076e8b02e9ba2e9afee8b02e9afee8b01d15ad545ad63dac1ddad618741cd876b07161dac1b86d60555545861ad7b575ad63d875edad620695d5ac02d81555ac19d876b586195ad5fdac18d8760059605815fd8161d876ad8011d7f60258 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x2e8ba2e8bb6e8aeee8ba2bbba2bbbb2e7baee9aeee8af2e8afee8bb6e8ba2e8ba2e8afee8afee9ba2bfba6bfba2c3ba2edba2cab2ab3ba2cabb6f0ba2caba2cabb6f0ba2cab2875ba6cbba2caba2e8ba2caba2cab2874ba6e8b2ae9aeeeab26e8b2ee9ba2e9aeee8b2eca05ee9baae71cee9aeeeab26e8b2ecab06e9b2ae8b01fe72baee7b2eeb1c6be1c2e7bac6fb9eebbaefdafae7ae6c0aa2ebae6eeaaaeeac6e7baeeebbae7bbabeb9eccbbabfafab4bbaa8bb837b9ecbb9ebeafab3b9ecbb9ebeb9ecbb9ebeb9eccb2ee4b9ecaafab4b9ee7b9ee7afae7baae7b2abead2e7ae6beaeae7afae7b9ee7baae7afebe1bae7ae6e7afae7ae6e7afae7ae6eab26e7afabf1b610ecafefbaeeebaf2caad2fbaaabbaaaebb2afb1aebb09eebb2afbaeeebb16eaaa2fbaa6bbaf46abeeebaf2fb1a6ebbec68baefbbaefdafaebb16fbaa463aa85fac6ebbec5a15aeb134450fea80f036baebcbac2eaceb3baebcbaeaabaebcbaeaabaeebbaeeb09aebb1421aa6ebaa2ebbaeebb16eb05aebb16eb019e8dd374dd3765f1725d36c5d374db174dd37c5cf605d774d777c5e174d5574dd974dd374dd378dd2225e3545d36ade3665d35fdd3765d3755d559dd3765d3755e3655d3755d35ddb033dd374de374dd578db17784174d9578dd574d95750cd78dd378db174d9578dd574d9578dd57481d78dd5738cae8ae8afee8ba2bfba064ba2bfba2bbba2e8bcee8ba2ee18ee9aa2e8b2ee8afebfbf2e8ba2e8afee8ba6e8afee9afeccaa2e8b02e8afee8afebfacee8afee8afee9b32e8afee8b2ae8afecaad2e8b2ae8afee9b32ee18ae8b02bf186e8ba2e9ba2bfba6bfb32a9ba2c0ba6e8ba6bfba2c0ba6bfba2c07457457f74577745d1745db740c1745d179dd1745dc2fdd36add165dd1655d15ddd15fd7e2f5d15ddd3665d15fdd35fd99545d15fd7f7e5d1745d17457f74dd15fdd35fdd16b57e19dd176dd15fd7f795d15fdd15fdd3665d15fdd1745d37457f74dab665537458174dd174d7f7458174d7f74580e62e8ba2e8bb6e8aeee8ba2bbba2caba2bbba2e8b9eebba6bbba2bcba2bfba2edba2bbbeae8ba2e9ba2bfba6bfba2c3ba2edba2cab2ab3ba2cabb6f0ba2cab2af2ba2edba2caba6cbba2caba2e8ba6e8afee9aeeeab26e8b2ee8b2ae8b2ae9baae7176e9aeeeab26e8b2ecab06e9ba2e9aeee8b2ee9b2ae8b01e05d15ddd15ddd1745d176dd16add1745ab745d175df774dab745877457765569745db5ddc1745957457774d997457774d7775553745ad5dd8f7457f745db745777d5d1745d37457f74d7f745ad745db745775dd67745db7457774d7974577745d174dd15ddd36adb17b5d15e5d3745d36add15e5d35ddd1603c0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x300c0300c008dc0300c008cc02c3c0300af2ebbef00c0300c0300b2f00b2f00c02e8b9eb9c02cbc02bcc02cbc02e8baeb9c02cbc02bcc02cbc02e8baebbbaecbb2acfb3ebfb3ebf22ebfacebfb3abfb3ebeb394a5d15dd77745db740ff745d03bdd1740e4355d36add165dd15fd7f555d176dd1745d17457f74dd0285d35fdd16b57e1ddd176d7f7add15fd7e455d1655d15fd7644dd15fdd15fdd3665dc445d36ad995bdd16057e43dd176dd15fd7f59dd176dd15fdd3665d1555d1745d37457f74dab665ed7458174dd174dab7458174d517458101ae8aeecaad2e8bb6bbb82e8b2ae8aeee8b2ae8aeeebafae8aeee9aeeeaaa2e8b5abbb1ee8aeebbba2edba2d5ba2e8b56e8ba2ebbeee9b56e8b0ee8b2ae8bb6e8ba2e8ba2e9ba2caba6caba2d6ba2edba2bbaeeb3ba2edba2bbba6bcba2aaba2e8ba6e8aeee9b56d8b86e8af2e9ba2e9b56e8af2e9b16e8b2de05d15dd7e435d15ddd1655d16ad76185d15dd9442dd15ddd75f5d15ddd35ddd564dd1745d15dd95785d1745ab745d15ddd75f5f774d77745875dd71740c9740c1745d1745d174dd024dd3545d01d5d15ddd15dd7617dd15ddd15ddd215dd15ddd1745d37457774d776c5537457974dd174d777457974d7774018f2a1083aaaaab56e0aeef0b5482aceb3aec81bc2b1b56c9202c1b56aab62b7bfc7fb56bbb5476aeed5adc711c069b62b7b56b7aeed5170581504f120400f439aeebbb62bb0a2d808abbb601bb62bbb601202d445d1745d176dd15ddd15dd95745d173dd774d77745797457f745db745d17459574577745d174dd15fdd35fdd161dd176dd16559559dd1655db785d1655943f5d176dd1655d365dd1655d1745d37459574d777559374597745957459574dd5738fb74d7775593745976558374dd174d777459774d9574580edae8afee8aeee8bb6caad2e8b56bbacee8b2ae8aeeebafae8aeee9b56ea1f2e8b0ebbaf6e8ba2e8bb6e8b56e8aeecaba2e8baefbba6d5ba2c3ba2f3ba2edba2bbba2d5ba2e8ba6e811ee9bcee8b5ae8aeeedb82e8aeebbacee8bb6e8aeee9af2e8aeee8aeee8aeee9b62e8aeee9b56d8b86e8af2bbaa2e9ba2e9b56e8af2e9aeee802a085e76ad77555ab5986159d776a8f76a84f6c0f43c8f16ad503bdab5ddc16a8ed5ddaa378d16c5c36adfd79d5579d622d8ae2989c235e9545e61c577705775505558d77555b00d5b170d760c5b15402204a80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0xc02cbc0300c0300b0f00b0f00c0303c0300b9ca9c02cbb2f00c0300b2f00ba2e728300c02cbc0300b9f00c02c3c02cbaf2bdc02c3c02cbba2d5b9ca8c0300ba2e7b22c8afec8afeaaafec8afea9afea7a9aa65298014f80587806018060053601806078060180de380579805ad8059761d8d8058780d8b805978059765e018060180597745e24fe01805978060180e018060174603645915f94b5fd575fd635fd535fd4f5354ca52f1292f1b6ef1bbef1b6f0128f01bc4a2c06f1c06efbc6e7286f1b2f01b16f1b5b01bbec3b1af1bbee7282f127f01b16f1b6f01b8af1bbf01c0ac5c06e725301b9f01b9f01c0701c06efb22c8b089eb0ac8096aab0aa9b0aa7b0aa65b53b6dd8a4e58b6d93762db762da76d9344cd8b6ddc44c5df62d7249d8b5cd8b5cd8b62d8b62da7645904bda2125a15d5535d54f5d54c6b2cbb0ebcb0c96af2c3af2c3ae495b2ec3b2ecbb2ecbb289424ebcaf2bcaf2b9af2bbae6cfb3ecfb3eb424ab4aaab4b3eceb38c860180597806018060046e018058b8060161e018058b805f77de01806018060047e018060165dd780601805f78060180601745f76ae01805f7805d174123745517455774037745537454d7454f75d4c9db00c0300c008dc02d6c02f8c0300c06f1b6f00c0300c0300b5ac323b00be300c02f8c06f1c0300c02d6c02f8c0300ba2f1b6f00b6f00b0f00b6f00ba2fbb5701b5afab5490b56a8b56ab06aaab56a6b56a7b16a653d806018060047e01805ad6191d806016b5f17de0361e01806018060161e016b601805d180d8b806004660161e015e60161e01745d7805878058761d8f806017460161e0161e0161d87635f762df762df78057754577558335557754d775457753d7353316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x300b5b00b5b00c0300c02cbc0300be300c0301bc700b0f00b5b00b5ac3b1b00b5b00b2f00c0300c0300b5b01c02d6c0300b2f00c02e8c0300c02e8c02cbba301b56a8b54c2b56abafeaab56a9b56a7a9aa6515805f773df7801826060b73dcf7397f806016b5cf73d9780601805cf8059773dcf73d97805cf6b5cf73dd77ddcf73dcf75e0173dce4a601805cf80de3745cf73d51545dc5f5dd545dc585dd555dd54ddd53ddd5329ebdbeeebb5afb2f2ebbecbbbaefb2eaebbeeebae6fbb9cb9b9ed6b9cb8b9eebbeee72dee7baec3baeb9ae493baecbbaecbbaeebae6ebb16ebbaeefb2aebbaeebbaeb9baeebae6a8b48b6b46be2bebeaaabeaa6bea9ebea995d5a9696557659d955d965655775f163755935dd535fd7f655775fd7f5f16057d995457e5759565569655836557d5a5836559560d8365595755955a5d564dcd72d9560dd55f5cd75593655835f0535a274c0300c02c3b0f00c02c3c0300bef01c0300c02c3c00adc0300c0300ba301b1700c02bcc0300bef00c02bcc02bcb5adac02c3c02d6ba2d5c0702c0300ba2fbb2ac8b22abb2aaab2ac8b2aa9b2aa7ae6a650180587659598058780579805ad6192d8058761d8f805877dd8762d8f80587806018058761e015e6016b601805877dd7380e018014d8060180601741464e60180587806017de0161e01805d17dd7655d776459155d761457754d7753d4d532eebe2f8b0ed625ad6be2f8be2c3b5ad6be2dbc1303c0ed6be2fa2889bb5ac3b6ec3beadbb84aab86c8b22ab09eaab86a7a9aa632178dad78db780d8b80d8780d8b78e096b5b980d8778db778de380e0380d8b78e0980de380db76295378e0378e0378e0378db780df64ae037de037de0380e0380d8b5358b645915584d5558b54d8b53d8b5328a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x2e8ba2e8ba0c9ba2e8ba2e8baefbba6caba2c3ba2e8ba2e8ba2e8ba6e8b2ae9b2ae8b2ecaaf6e8ba2e9baeb9ba2e8baebcaeee9ba2e9aeee8b2ecfb3eccb3ecc322ccbcaccb3ebeb3accb392c6018060180601806018059780601805cf806016b60180597806018059780601805878060175dcf80601805978060180601805d1805d17455174557745517416b74555745537454f7754c93b00c02cbc0300b5b00c0300c0300c02ebbef00c0300c0300c0300c02fbc0300c02c3c0300c0300c02e8c02e8ba2a8ba2a8ba2a8ba0b4ba2aaba2a9ba2a7baea63fd805876598f805ad80587805ad6192d8058761d8f805878060180601806016b601805f75ce03806018060180601741825e60180587806017de01806017460161dd17dd76635775455155d775557754d7753d4d5329ec02c3c0300b0ebcb1f00c0300b5b00b0ebc31700beec3b1700c0300c02c3af300c0300b5b00c02c3beeb9c0700c02cbc0300c0300becc02ef00c02c3c0300c0300ba300b0ee8beed5aeeaaaeea8aa2abaecb3aeea9aeea7a9aa65a180601805f1805ad6192d8060161e01805f78058780601805f1805ad806016b601805f780e0181e017c60180601805f782975805ad8058780587805f761dab745f76ad7662577545e755d76595775557753d4d5329ec02fbbc6ebc0b01c02c3c06ebaf300c0301c02c3c02fbbc6ebc0b01c0701beeeb30ef1beefbc06fbbec95c06fbbef01bef01beefbbaea6baea8aa2abbacb1baeaabaea9baea7baea648980597806016b60161e01806018060780601739878060165e018060165e01745cf65e0165e015e60161e0165d795ee0161e0165dd16adce5fe01805978060174601806017460165dd1805515457f5457f5457f5557f54d7f53d4d532da = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x300c02f1c02bcc0700b0f00c0300c0700b0f00c02f1c0701beeeb3570134ef1bef01bef01beefbbc6e9beeeba9aebaa2a8aaeeb33aebaaaebaa6eba9eeba98fa60165e0161e016b60161e0180601801ad80601739ab8059780597805798058780597805977459580597805978059780587805798058780597745ab805978060165e016b60174601806017460165dd1805515457f5457f5457f5557f54d7f53d4d5330cb2ec3af2c3af2c3352bcb0eb934ecbb2ebcb0ecbb2ecab2cd2af2c3b1abcb1ec3b2abcaf2bcaeebcaf6bbb2ea8aa2a8aa2b4aaab4aa6b4a9ea6a98eb601806016b6015e60180601801a38060175df780597659a1805ad8060180601805978060161e0165dd16560165e0180597805ad7c5d175e01805d175d73745d7545a55fda35f99b5fd555fd535fd4f5f54ca2abfaeecaaeecaaeccfb2abbaf8cebaac9aeea9afebfb2abbafebfb32bf336eaad2bfb12b4abacab2ab4b2ac9bc2cab32cab2ac6bc2cab2aeab2ab4baac9b2ac1baabfb2ac1ad2eab26bf3312c5d174595745d1745d064dd174595745f77ddd1745d1745d7745d36ae01745d17460174587746017ddf77460174587746017499774d5174d577485774d5374d4f75d4d74d4c89ae8ba2e8ba0c9ba2e8c06f1b6ee9beae8be2dbb72e8ba2e8ba2e8ba301bc6e9beae8b5ae8ba2e8ba2e9ba2dbba6faba2f8b6edcba2e8beec3b56e9ba2e9beae8b5ac532ac5aa2a8aac2aac6c5a9ec5a9ac5a994a6016b6016b6015e60161e0161e016b5ad6e60161e016b60362de36de018060161e01806016b6018058780d8b78e018060180601805d1805b78060161e01805d17dd8780601746036ddd180577535775455155d7758d7754d7753d8b532e4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0xc02cbc02c3c02cbc0300c0104c0300c0300b9d03c02cbc02c3c02cbc02c3ba2cac02cbc0300c0300b2f00b2ecbba300b2f00c02e8c02cbc0300ba300ba300b3ecfafecfafecfafcdfafeb3afecfb3ace501745d1745d0815d1745d1745d77ddd3655d161dd1745d1745d1745cf65d95745d174dd1655d3655d15e5955edd1745d375dd3655d15e5d3745d35ddd165d9f67d9967d986f59959d9967d7d6759967a76c0101c02c3c0100c02bcc03003ff00c0300c02e73fb00b2f00b0f00b2f00b2f00b2ecb3f700b2f00b2f00b2f00b2f00b2f00b2f00b2ee7b2ecac0300ba2e725300c02e8b9ee8b9ecfb3ebf3f2bfb3ebf376bfacebfb3eceb39637dd79659f47cd967c59762d727bd9765d9765d967b59765d976557249d9765d955cd955cd9f679eb689dc6e05b59d9f67d9d67198ba2e8ba2e83d2e8ba2e8ba2ebbeee9b2ae8b0ee8ba2e8ba2e8ba2e9ba2caba6caba2cbb2abdba2e8baebcae6e8ba2e9baebcba6caba2bcba6e8ba6bbba2cbb3ecfb32cfb30ecb32b3b32cfafaceb32ce5015fd77651e75d9e565577655775f1e37559f5dd535f9e15d9df5fd7f5fd7f6657e775d567d7e76d955a5955a598765955a595655996559560d69575d55fdd55a59560dd55a57e75a3aea3a6b43a0e7b24e6394e438ea9388e1380df378dd370db36ab4ad0c8ad2b4c1f06b988bb9ab4b98d9360a9601806017c6016b60180587806017de0161e01806017c6016b60180601805f780e006b5ac6a6017c60180601805d1801a3745b780587805f17c5d1805d1805766bd775455155d7667d775557753d4d53280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x300c0300c02c3c0300c02c3bb6ebbef00c0300c0300c0300b2f00b2ee8c02cbc02bcc0300af300af2bc46ae8c02bcc02bcc0300af300af2e8c02e8c02e8aeeeb466cab3ebfb3eca39ecaacecab3ecab3eceb394a462fbbaefb45eebbeeb9baefbbef08ae6e7beee7b9ee7b9eebb9eb9baecab9ecbae6bdbaeebbaeebae6ebb2aebaf2b9af6ebbaeebbaeebb2aebaf2b9af6ebbaeebaeeebb2eb945acfb3ecfb3ebe39abeacebeb3ebeb3abeb3d62c56cbc06c3beebcc0514b0c96beebcc06c3beebcc06c344f01bef0144afbc06fbc06fbc22b9447014350a41903becfe3defbbeefbbec95beefbbeefbbeefbb3aceb3ecfb3ecf3c4e50bab3b3ecfb3ace4ff8059780601806078059780587806018060173a23805976b6018059780597805d180597806017460165e0165e015e6015e60165dd1655ce88601805d1805d18059f67d7f67d7e7857f67d7f59d7f67d9d6728ac02c3c02c3c0300c0300b5b00c0300c02fbc0700b0ebc43f00b0ee8b2b00b0f00b2ed6c0300c0300ba300b2f00c02e8c02c3c0300ba300ba300aeecfaed0eafecfaecefaeeb3aeecfb3ace4b18059780601806078060180597805878060173a1b806018059765e0165e017460165e01805d180597806017460180579805977459573a197460167d9f5fd9f5f9c55fd675fd9f5fd9f6759c96300b2f00b0f00c0300c0303c030042f00c02e742b00af300b0f00b2ecb42700b0ee8b2b00b2f00b2f00c02cbb2f00c02cbba300b2f00c02e8c02cbc02cbc02e8c02e8c02cfb3ebf422bfb3ebf386bfbcabfb3eceb3954601806018020f80601806015e60165e0161dce8360165e01805978060165d977460165e0165e0180579805797460165e0165e0180579805977460174595805d15ddce82d9f67d7f67d7e7057f59d7f67d7f67d9d672a8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0xc0300c02d6c0134c0300c02cbc0133c0300baefbc02cbc02d6c0300c02cbc02cbc02cbc0300b2f00b2ee8b2aebae700b2ec3c0300ba2ebc02cbc02cbba2cabaeb9ba2ebaa2d2afed1afd2dafeb3afea9afea7afaa65515fd7765577652655da63655775f261755935dd535fd7f6525f5da5d5fd7f6657e96dd55457e965955a5e16556965595665956558d785955a5955a5d5735955a59560d697557f7559365583755935fa56a0300b0ec3c030048700c0300c011844f00b2f00c02cbc0300c02cbba30040300b2f00b2ec34ab00b2f00b2ecb4a700b2f00b2ee8b2ae74a300c02e8c02cbc0300ba300ba300b3ecfafecfafecfafceaafeb3afecfb3ace5658057980587805798058780579805877dd73805878058761e01805ad80601806017de03806018060180601746015e601805d1805878060174601746015dd9f5dd9f6559f5d9d35dd675dd9f6759c9b300c0300b0ebcc0300af300c02ebbef00c0300b2f00b0f00c0300c02e8c02cbc0300ba300af300af300af300af300af2e8b2aeb49f00c02e8c02e8c02cab3ebfb3eca3cecab3ecaacecab3eceb393660161d975ee0161e0161d789360161df75ce0161e018060161d7980601806017de0380607805ad8060180601746007d60161e0161dd07a60161e01805d1805d18057692d7767de767d767957759d7767d9d67294c0d24b5ac348ed648ad625921b5ac3b5ac3b591744b03c0d07411023fcf9b0ec3326c3b548d4811fb3ecfb3ecf0c2b3b3ecfb3ace3498058765a3d8058780579805ad61a3b805875e239805877dd73805878060180579805ad805876b601805877dd7380e01806018021780601746007c601805d180587806017460161dd1805768dd7767d9f67d767457617d7767d9d672da = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0xb5543b56d1aed42aeed5506bbb56d9502d8aa2d5aa6bfb46d54febbad2d5adebbadeb44fad5adebbafcf5afebfb30b6b613dafea8aeebbb62d925ed8adebbae2ccb66d8adebbae2b74f2d9aa2b7aa13b60161d975ee016b60161d8763e0161df762e0161e01806018060161e016b601805f780e018060161e016b601805d180269805878058780601746018058780587745ab80587746015da775dd5179d575dd675dd535dd4f5354cb1b00c0300c02c3c0300c0300baefbc0300c0300c02bcc02c3c0300ba300b2f00c02e8c02bcc02bcc02bcc0300ba300c02bcc02bcba2bbbad3aba300b2acfafecfb2932b2ab3b2acfb2acfb3ace4c58059780587805f15e5b5805ad61a3b805ad5e60161e015e60161df75ce0161e01806017c579805ad80601806017de0380607805f180601806017460099e016b60161dd16de0161e01805d1805d1805769cd77545e755d7698d7759d7753d4d53302c0300bc700af301c02c3c0300bef00af301c02c3c0300bc701bef01beeeb4e2f1bef01bef01bef01beefbc06fbbeefbbeeeba9aebaa2a8aaeeb4c2ebaceebaa6eba9eeba991360165e01805ad80587806018060181e01805ce9c601805978060165d8780597805d180597805978057980587805975e57b8058780597745ab73a6f8060165e01805d180601805d18059774601545515fd515fd515fd555fd535fd4f5354cbbb00c0300c02c3c0300c02bcc02c3c0300baefbc0300b5b00c0300c02e8c02cbc0300ba300af300af300af300c02e8c0300af300af2e8aeeeb4dae8c02cab3ebfb3eca4becaacecab3ecab3eceb393660161e0161e0180601805ad80601806017de03805875e57b80587805ad5e60161e015e60161dd16560161e0165dad8060180601805d180597806017460161e01805d1805d180577545769ad7f545769757759d7753e1384abc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x300c0300b2ecbc0300b5b00c02fbc0700c0300b0f00b5b00c0300b0f00c0300b2f00c02e8baf00b0f00b5ad657f00b0f00b5ae8b5701c0b00c02e8beec5ba2fbaeea8aeed1afed0aeea8aeea9aeea7ae6a6515802bcaeab9805ad80587802b69a1f3802b565ab3805797dd8b80979802b18060165d9780600a9601805c57dd7380e0180597806018028f80601801f180601745f65de01805d17d939745f6abaad545a4a15a22489154d535454f5354cb9300b5b00b5b00b0f004d300b0f00b5b01b16f1b6f00b5b00c0300c02d6b0f00c0301bc700c0300b5b00be300b5b00c02d6c0133c0300ba2fbc02d6c02d6ba2fac06dbba301b5555b56a8b56d111ed0b56a9b56a7b16a65657c5f16b2a87cdad7c5b7821377c2a77c5aca95ad7c5b7822997c5aca35f16d9a36d9756ddb6a8aa154550a0e16235a15454f5354c692f1bbef1b5b01b2f012f301b0ef1c12db26f01b2ef1af2f153ef1c0701c06f1c1301bc701b6ec552ef1c06f1c0545bc701becf7c06fbc06fbc0701c0701b6f01c06dbb16a6b16d2502d1116d0b16a9b16a7b16a653d8029d806018060161e00a6e01802998060173a97805ad65e018060165d96a26018060165e01805d173971805878059765a958059780597745957397380601745ce4d5d173d516957f68d7e21d7ea4d7f54d7f53d4d532b2c02d6c02d6c0300c0300b2f00c02f8c0300c06f1c02c3c02d6c02d6b0ec6c02d6c02d6b2f00c0300b5b00b5b00c02cbc0300ba2e7c0300ba301266e8c06d5b4ad5522d54febfb42d5aa6d5a9ea6a993b5ad6b586a3d876b28d61dad7128b65a896b5876b587659ed65d976516f61d876adc44c595715516956e9f0856856f54d6f8554d531a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 8 0xbc6f1bbef1c02d6bc6f1b5af1c02d6c00c1c02e9bc4a2c0300bc6f15def1bc6f1ba6f1c0575bc701bc6f1c0571bc56dbc701bc701bc6f1c04febc6f1c06a6c06a8c0567c06a8136aac06a9c06a7c06a650180597806018060161e0161e01802ed8060173aeb806016b59780597805ad65d8f8060180597805d1805978060165e01805d173d9780587805975e57b8058780597745957397f80601745ce50dd1805515457f5457e2657eba57f54d7f53d4d53302b5ad6b0d73b0ed65cac3b5ae25c6cbc32d6b0ed6b0ed6b1ad5b5ac6b0ecb3f6c3b2ecab2ec3b0ed5b0ec6b56e2aa2a8adeab12eaaadea9adea8a9aa63c1802e1806018060161e00b7e01802dd8060173adb8060165e018060165d97866018060165e01805d173e0161e0165d96b660161e0165dd16adce5ce01805d173941745cf545515fda35fd555fd515fd535fd4f5354caa300b5b00b5b00c0300c02cbc0300be300c0301bc700b5ad6b1f00b5b00b0f00b5b00b5ac3b1b00b5b01b5acac02d6c02d6b2f00c0300c02d6c02d6c0300b2f00c02e8b9f00c02e8c049fba301b56d2b556bb5566afeb1b56a9b56a7a9aa65dd6aad56ada35dad35ddaab45776adb2b3db1545ab63d7f68daab35775a5ab5bd775a5ab5bdb35c5836ad6f6ad895c5775f9f95fd7f6617d6c2cb5fd515dd776c5b24f5b164d775ed996cdb15bd775c56eb25b35c570aa300b5ad6c030056300c02f8b5953c0300c06f153f0053b00c0300c02d6c02d6c02c3c02bc58d62c02c3c02f8b5961c02c3c02d6c06c5bc6efc03003ef00c02e82f700c02e8c049dba301b56a8b5543b56a812ad0b56a9b56a7a9aa65b580597805ad80587805ad805ad61d8d805ad805ad6b60180601805f18060180de38060180601805ad806018057980601745f780601746036ddd180daab05ab695ab68d95685ab54dab53d8b53262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_112 : wideChunk book at2 at3 0 112 8 0xc02d6c0300c0300c02cbc0300be300c0301bc700b5ad6b1f00c0300c02d6b0ec6c02e8c02d6c02d6b2f00c0300ba300b5b00c02cbc0300ba300c0300ba300b2ee8c02d5aa2d5b46d5aaebfac6d5aa6d5aa2a6a994f5d174595745d1745d0815d1745ab745f7745d174dab805d161dd1745d1745d77460174601745d17ddd1805d161dd174601745877460174afd74d5174d57748a974d5374d4f75d4d74d5093ae8ba2e8ba102ba2e8c06e8beae9beae8be2fab72e8ba2e8ba2e8ba301bc6e9beae8be2e8ba2e8ba2f1be2faba2e8ba6fbba6faba2c3ba6e8ba6faba2d6c357dc36a8c36ab14eaac36a7b16a6c36a84ed806016b5ad80600bde01805f16b2f38060180de2bbe016b6016b5ad63e0161e015e596be60161e017c5ad6e60161e016b60362de377e00b860180601806016b603805ad8060080e01805d180601805d180149746036ad516ad516ad5628d556ad536ad4f5354ccd300c02d6c0300c0300be300c0301bc700b2f00c0300c02d6c02d6c02c3c02bcb2ebdc02c3c02f8b5acdc02c3c02d6c06d5bc6efc030040300c02e8b9f00c02e8c06efba301b56a8b556ab56a8142d0b56a9b56a7b0aa6565805ad6b58f805ad80597805ad80587805ad80587805ad80dad62e016b6016b5ad8060180601805f18060180de38060180601805ad806018057980601745f780601746036ddd180dab545ab545ab68d95555ab54dab53d8b532c6c0300b2f00c02d6c0300b2f00c02d6c0300c00ffc0300b2f00c04c1c03005ef00c0300c0300c0300b9f00c0300b2f00c0300c0173c0300c0300b2f00c0300c0300ba300300a3ba17aba2a8ba169ba2a8ba04fba2a9ba2a7a9aa65a1805f1805f1805f1805f1806007fe01805e374945805f17c2f3805f1805f1805f1806018060178dd3802ed805f1805f16b2e5805f1802dd805f1805ad805f178df17d601805d182dd178df4bc5f5545f4b45f55409d555f553d4d532da = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_120 : wideChunk book at2 at3 0 120 8 0x300c0300c0300c018fc0300af300b2f00b9d8ec0300b2f00b2f00c0300b2ec3ba300c0300b2f00c02cbb2f00c02cbb2ebdba2e763700c0300c02e8c02cbba2cac02e8b9d84aa2a8afeaaafea8afea9afea7afea8a9aa656580601805ad8058780600c6601803178060173b158059765d7b805ad8059765e01806018060165dd18059780587805798059761d8d8057974595805978060165e0165d87805d180601805d18059774601545515fd575fb135fdf35fd535fd4f5354cc3301c06fb622fbc0587bed86c06d6bef01c0afbc0585b9d84c06fbc06fbb0f01b5ae2b1afbc06e2bef0dc06e2beee7416fbb2ee7b2efbb8ae7beee7b2afbb0efbb0efbbeefbbeed5b8b0ebeee2b0ec6beec3bef0db8afbaa2a8b66ab166aab66a9b66a6b66a7b66a667d806016b60180601805f18060176e0378e016b6016b60161e0161e0161e017c5ad6e60161e016b5d16ade36de018060180601805d1805ad8060165e01805d180601805d1805ad746016ad516ad516ad575fd556ad536ad4f62d4cb4300c02cbc0300b5b00c02cbc0300c030041300c02d6c0301c0300c0300c0300c0300b9f00c0300c02e8c0300c02cbc0300c0300c0300ba183ba2a8ba2a8ba2a8ba058ba2a9ba2a8a9aa649d805f1805f1805f180601802098060178e017c6017c6017c6017c601806018060178dd380303805f1745f5805f1806017c6017c5ad746017c601805d1805d1805f4c15f5545f5545f5540af555f55454d5328abc700b5af1c02d6bc700b5b00c0300c02e9c02f8c0300bc6f1bc6e9bc701602f1c06f1c06f1bc6f1c06f140ef1c06a6c06a8c06a8c06a815aaac06a9c06a8c06a641180597806018060161e0161e01803038060173b01806016b59780597805ad65d8f806018059765e017460165e01805978060176dd18059780587805975e57b8058780597745ab73aff806017460165dd1805515457f5457e2ad7f5457f54d7f5454d53316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_128 : wideChunk book at2 at3 0 128 8 0x2e8b56e8b56e8ba2e8ba2bfba2e8beae8ba2fbc06e9b56e8b5ae8aeee8b56e8b56bb66ee8b56e9b32e8b56e8b56bfba2e8ba2e8b56e9ba2d5ba2d6b5433ba2e8afee8ba2e9ba2e8b02d5aa2e8ba2e9ba2bfba6d5ba2c3ba6e8ba6d5ba2c3b559aba6d5ba2c06556adab5db32cc5776ab2f5ddaacb32b6c5516ad8f5fe1f87dab5ddab5ddab68d996aad76a8c368d775fa115fd7f6657f5fd51555775ddb15f94b6c5935dd7b6657f6c56f5dd7aca55d6c5935fb269b300c0300b5b00b0f00c02c3c0300b0f00c02ebbef00b2f00b5b00af300c0300b0f00c02e8c02cbc02c3c02bcaf2bdc02c3c02bcba2cac02bcc02c3c02bcc02c3c02e8c0300c02e8c02bcba300b2aa8afeabb2992b2af2b2aa9b2aa7a9aa65dd80e037ddf77dd8780db77de036ddf780df762e0373e037dd8780dad62d8d7de036de1b7de037ddb780d8b7dd9775d797ddd69b5f775df775df761df762d8763df761df761df77ddf76ddf762df77ddb75cd516cd562ed555cd535cd535cd4f5cd4cc32d5b56bbaeebbb56e1aeed5ae6c5b62c9b56c7afed5aeec9bc2d5aeed5b62d5aded5b1ee0aeeca4d6bbb2accb2ad8b26caaa6bbaeed8aeec9aeebdb26d8aeed8b26bbaf6d8b26bbae12260180597806018060083e018058780601805878060161df780601806018060165e018060161dcf8060180601806018060180600c660180601805d174311743237455174557740b9745537454f745515354ca2b00c0300c0107c0300c02d6c02f8c0700b5b00c0300c0300c02f8c02d6c02f8c06f1c018fc0300be2d6ba300b5b00b5b00c02d6c018bba300ba2fac02e8beb0161ed5642d5aa2d5aac5baaad5a9ed5aa2a6a994a601806018060178e016b60380587806038058778e016b5e378e0378e037db1d78e0380a0d80e02c560380e0380e0380e02c2df7535f7545f7558b5555f754df753df7545f753230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_136 : wideChunk book at2 at3 0 136 8 0x300c02d6c0300af2d6c0300be300c0301bc700b5b00b5b00b0f00af2cbaf700b0f00be2d6b7300b0f00b5ae8b56f169f00b2f00c0300c0300b5ae8c02d6c0300b2f00c02e8c0300c02e8c00a7ba300b56a8b56a8b56abafeaab56a9b56a7a9aa66058060165e01805ad8060165e0180601806078060165e0180e01806016b601806018060173e01806018033d805d18060180601806018060085e01805d1806017434d745517433374557740c1745537454f5354ca5300696c3af700c01a4b5b00c030068f0068b00b9f00c02bcaf300c0300c0300b2f00c02cbb9d9fb9f00c0300b2f00ba300b2f00c0300c02cbba300b2f00c02e8c00a6ba300686b1afea8afd98afeabaff12afea7a9aa6565805f1805f1806018060181e01805e380607805f1805f1806018060165e01805e374e017c5accee017c5d16de017c6017c623806017c5d1805f18060174601746017d3417d5517d32f7d55779d637d54f5354ca5301c06e7b9d9fbc6f1c06fbc0701beee2c06fbc06e8beed5c0301b5b01b9f01c06e8c0301b5ae7ba300c06d6c06e8c0301b5ae8c0301b5afbaa2fb65afbaaeeeac6fbaa6fba9efba9afbaa12c5e38059778e016b601806018060174e0181e01805e378dcf74de380e0378de380b3978e0378de3885e378a1578e035360354602cae03558bf58e0354e0353e0353208c02d6c02d6c0300c0300b2f00c02f8c0300c06f1c02c3c02d6ba2cac02d6c02d6b2f00c0300c02d6ba300b5b00c02cbc0300ba300c0300ba300b2ee8c06d5aa2d566ed5aaebfac6d5aa6d5aa2a6a993b5ad6b586cf5876b33b61dad7133965e196b5876b5876b58d6adad6358765a1361d976559761d876ad87635ab715515456f558bd58d6f54d6f5454d531e0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_144 : wideChunk book at2 at3 0 144 8 0x60181e018060181e016b6016b606dd60180629806078038580601806016b6016b60180620dee017c6238031f805d1802dd8060174601805ad8036f745f582b5b7460179b835455179d5179d5579d515454f5354ca7b15b9efbbeee7ae710c16e7c06e7b9ee7ba300b9ecbb9ee8c02e7b2efbb9eebae6fbb9efbb9ee76b2e8beed5c02e7b2ee7ba300b9ecbba300b9ecbc52a8bbaa8bbaaabbaa8bbaa9bbaa7bbaa6bbaa84edc0c02cbc0300c0301c02c3c05b56bf006ff00c0f00c01bec07016f705b9ef1c418e5b50dc05bcbedb9c05b6c05ab2a6a6a9aa8aa2a8aa063aaaa8aa2a9aa6a8a9ea6a990de0165e018060181e018060165e0161e01805cede6018060165d9780597805d1805978060165e01805d180597806017460180579805977459573b6774601545515fd515fb775fd555fd515fd4f84e129dacbb0ebcb0dbaaf2c3af2c3ae5b9b2ec3b2ecbb2ecbb2acb5b2bcaf2bdaf2bcb2abcaf6bcaf2caaf2bbb2ea8aa2a8aa2b46e2b4aaab4a9f09c24e660165e01805ad805878060180600dbe01805cedb60165d975ee016b60180597806018059765e017460165e0165e015e60161e015e5d16ae0165e0180597805ad805d180601805d18059774601545515fd515fd515fd555fd535fd515354cbbae7c01b5b9db4c16e7c0300b9ecbb9ee7b9efbb9f00c0300b9f00b2f00c02e7beee7b9ee76cee7b9efbb9edbb9efbaa2a8bbaa8bb9b2bbaaabbaa8bbaa9bbaa7bbaa642573b6375dcf6b360d7dced75cf82b5b73dd773b58d5dcf65dcf6b173635cf73e2773dcf73b1b73dcf715ce5cdcf65dcf5e5cf61dced55795edcf61dcf65dcf73a1973dcf73db773dcf73dcf7395173dcf715515455154352d40c55555354d5153d4d53316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_152 : wideChunk book at2 at3 0 152 8 0xba6e9c06f1452f1ba6e9be2e9c12f1b6ef1b5af1b5ae9c12e9ba6f1bc6f1ba6f1c12db6fee9bc6e9bc6e9c12f1c06f1c06f1bc6db732dba9adbb22c8aac6baaadba9edba991360178e016b6018060174e017c601805e378dd378e02df5e378e037db96e560374de38260378e0378a2778e03536035460355e03540d55560354e0353e03531f4c02f1b0f00c06c3c05c9722f1c06f1c0512c0701b6f01c0701b6f01c0300c0700b0f00c02f1c02d6c0300c06fbbc701c06fbb9f01c0701c06fb71efba9afbaa2a8aaefb1a6fbaa6fba9efba99315d37c5d37c6096e5d374de378a2578dd378e0974e0974df174df178d8778dad78dad74df174dd378de378dd378e096db7b74de374de374e0978e0378e0378de36db8d6dd4d6dd5154556345556dd4f6dd4ca2b00c0300c02c3b2f00c01c2c0300c55bec0300b2ecbc0300b2ecb70f00c02cbc02cbc02e8b9dc5c0300b2f00c02e8c0300c02cbc0300b2ee8b9db1c0300ba300b2ee8c02a8aa2bfaa2bfaaabfaa2bfaa6bfa9ea6a995460180597806018060181e0180597805cf8060180601806018060173e018060180601806018060161e01805d0d7601743897455174551740c974551745537454f5354c84b00c02cbc0300c0300c0300c0f00c02e76d700c02cbc0300c02c3c0300b9f00c0300c0300c0300c02c3c0300ba1b4c02e8aa2e8aa2e8aa2e8aaae8aa2e8aa6e8a9ea6a990e60161d96e1e016b6015e60161e0161e016b586dd60161e0161df762e02d7e0161d978060161e01806016b601805877dd7380e0180597806018060174600b7e01805878060174601806017460161dd1805775457754551545775557754d7753d4d5330c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_160 : wideChunk book at2 at3 0 160 8 0x60380df77ddf780db77dd8780db77de036ddf762e0373e037de037dd8780dad7de037de037d58b875f775a337dd9775d797dd8b75df775d777dd877dd8762d8f7ddf77ddf762df761df761df76adf75cd516cd5639d555cd535cd4d5cd4f5cd4cc0b01c05debc70175af1c0715c0701ba300c06d6beeeb785e0beef1c06dbbef01beef1c06efba2fbb5700c06d6462e8c0301b5b01ba300c06d6ba300c06d6beea8beeabbeea81caaabeea9beea7beea6beea85157de20efe037de037da2f7ddf762df77ddf6ef5f77ddd775e037dbab75df780df773df7746017dd877ddf7746017dd877ddd1805f761dd1805f6e9dd6eedd75455155dd638dd754dd753dd7535d754276ee3b77ddd77dbb575bb37ddd77dd7373dcecfdd77ddcf73dd773d7375dcf5cdd775d7375dd775dd75cdd76add75cdd775dd775d7375dd75cdd775dd775d975cba4ec3af8b5575f0e15f62d5f62d5f62f5f62ca4ef1bc701c0517c06f1c06f1b6ef175af1c070175701b16f1bc704b6f10bc701bc701bc6dbc06fabc6f8b6edcc06fbc06fbc06fabeec3b6edcc0701c06fac06d6b6dd1b15d4b16a8aa2ab1beaab16a7b16a6b16a853d6b5ad61ba6e95876b3a361dad62db765dad61dad61dad6addf69d8765a2d61d976557361d876ad8769d8b61d515456f558dd5556f54d6f53d75531d6bc6f1b5b00c0300ba700be300c02f1bc6f1ba6f1c05c0bc6f1c05d0c06e9bc704c06f1c06f1456f1c06a6c06a8c06abc06a81b2aac06a9c06a7c06a63c180b9ee75e380de380a2980e036de038060380df761e0178e016b60180de380df780e0380df6e6df7535f75455155df7555f754df753df7531c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_168 : wideChunk book at2 at3 0 168 8 0x1805ad81bf7805f1805ad6b5b9805ad80db7805ad80607805ad805ad61e0161e016b602fce016b60180601806018060378e0180601805d1802a98060174601746016abf56abe16ad518d5576ad676ad4f5354ca52f1bc701c05f9c06f1bc6f8b6ef1bc701c0701bc701bc704c06dbbc6f8c52f1c06f1c06f1b6f01beaf1be2dbb7301bef01bef01beafbb0f01c0701beb01b5ac57bec5aa2a8aac7baaac5a9ec5a9ac5a994060180601802438060178e017c6017c5f1806018060178bad74e00e1601806017c5d1805f1805ad80586fc3ef805ad805f1745f574bed8060174601746017d3d77d5517d5577d5503bd557d54f5354c9db00be300b5ad647700b59f57d300be300b5ad6b7300b5b01b6f00b5b00c0300b5b00b5b00c0301c02d6c0300c02d6b5b00c02d6c05d5bc700c02cbc0300ba30054b00c02e8c02d6ba300b55f3b55eab56a8aa2abb5476b56a7a9aa65b57d3e57d5c36abe36abe16ad937d5c362bdf7d5c37d5f56adab6adf562db77d5b970d5379df56adf586df4a8e1b70df4f75ab5dd8b5ddb1545f4f6e1b6ae1b70dab63e1b70d8af623af5dc364bd564dc2ea38d70d538cb82d0320c12fabc2a18c3d3649ae65188f43cef36304863164e30f2bc854f00c0300b5b00b0f00b0f00c0300b0f00c02edbaefbc02cbb0de3c02d6c0300b5b00c0300c02e8c02cbc02c3c02bcaf11ac02bcb0ec7c02bcba2cac02bcc0300af300b5af8c02e8c02bcc0300ba300af2e8c02caaa2bfaaeca78aca1d6caaa6caa9ea6a99905ad6b58761d876b5b961dad62db765dad61dad61dad6adad635875e23561d796557961d876ad8763dab61d935456f558e95559354d9353d4d531cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_176 : wideChunk book at2 at3 0 176 8 0xc0300b2f00c0300c0121c0300b5b00c0700c0300c0300c030077b00c0300c0300c030069700c0300b5b00c02e885700c0300ba20bba2a8ba2abba2a8ba07fba2a9ba2a7a9aa6461745770a4277457774595745ab5dc2574577654237457775c2174577745d1745775ddd1745ab745d15ddd6ec5f7745875dd71745d0d0dd1745d1745d3742af74d777441f5dc1d745d15ddd1745d374577745795dd71745d174dd15ddd35ddb154dd15e5d3745d35ddd15e57706dd35ddd70638e82ebbb2af0bd6bbb2abb7cecaaeef0775d771ebbaf6f0711a6ac6caaed9160d7e5e956baaa882a0982207b2aca46ecab28cbb2aaab2ac6bc2cab2aeab28abbaac981aa9b2aa8ba891baac9b2ac181604baac980e0255180601805ad805878058780601805878060175df780597805ad806016b60180601805d18059780587805795e57b80587805797459580579805878057980601746015e601805d18057974601655515fd5765403650fd655536554f5354cb9301c06fbbeefbb0f01b6efbc06dbbef01beec5c06e7c06fbb0f01b5afbc06fbc06fbc06c5beebcbaebcbeeeb4eafbbaefbbaefbb0efbb16c3b1efbb0efbb0efbbeefbb6efbb16fbbeeb9aa2d9aac7daaab9a9ab9aa6b9a9eb9a99685ab6ad775dd7764de16adc35ddab5cd8b6ad8f706376ad7764dab70d776adb16aaab6c5936ac015dd93652735dd955cd95755696abff5dd935dd936c6315dd935dd7b64db15ddb164d775edb164d72ff280c02f8be300c0303c0300bc700be300c02f8c02f8c02f8c0300c0300bc6e9c0303c0300c02f8ba300be300b5b00c0f00b5b00be2e8beae97f700c02e8c02e8c02fa7cafaaa2faaaefaaa2f3aaafaa9ea6a9945601806016b5878060180e0161e0180601805ad805ad805f18060180de380601805ad805f180601746016b601805d1806016b6017c5d17d60161dd1805aaf8dab545ab55d77555aafe5ab53d4d5326c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_184 : wideChunk book at2 at3 0 184 8 0x300c02c3c0300c021dc0300b2f00b9f00c0300c0300c0300c030077300c030069300c0300c02e8c0300c030069700c0300b5b00c02e889f00c0300ba214ba2a8ba2a8ba2a8ba084ba2a9ba2a7a9aa64ed80579805ad61c39805875e435805877dc3180587806018058761e01805ad8060161df6ede038060113601805ad806017444b1260180587806017460161e01805d180587746015dc275dd51545515d9075dd535dd4f5354caf300b2f00b0f00b5b00b0f00c0300c01f5c0300c41c9c02cbc02d6b2f00af300b0f00b2f00b2ee8b2b00b2f00b2f00b2ecbaf700b0f00b2ec388f00b0f00b2ee8b56e788b00c02cbc0300ba300c0300ba300b2ee8c02a8aa2bfaa2bfaa2bfaaabfaa6bfa9ea6a999a59761d7961d7961be95e586efb9165d9710d7961c4165d976543f0f5795e23d5e579655795e5795dd785657765d51545515410d5555354d5153d4d531e0c02d6c0300b5b00c0700b5b00b5a1d87300b5b00b5ac386700b5b0185f00b5b00c0300b5ad6c0300b5b0176af1c030068f00c02e8c015bc0300ba300b5ae8c02d586ed584ad5b3ecfb3ed520ad5b3eceb394560161d970d60161e015e6016b5870cdf762e0161e018060161d87806016b601805877dbb380e0180345806018060174600ad60180587806017460161e01805877460161dd17dd7708d775455155d7640d7754d775454d532bcb5ad6b0ec3b0ed6b72c3b5ac7b16dbb2ecbb0ed6b0ed6b56cb566bcaf11cb0ebcb2abc316c3b0ec7aeec3b1ed5b16c9aa2b7aac85ac6c9aa6c9aa2a6a98f55f773c3180df780df70bdf77dd8b7de017dd877ddf780df775e037ddd75ce0173df7746017dc2d7de017dd87746017dd87805f761dd1805f761dd1805d7085d75455155dd6405d754dd753dd7535d753280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_192 : wideChunk book at2 at3 0 192 7 0x6016b60161e01806015e600d2e01803f180600f0b978059765b87805ad805878059761a558059761d8d8058774595805978059765e0161e0180601805977460165e015e60165d9694e015e60165dd16560165e01805d18059774601545515fc5b5fd575f9155fd535fd4f5354cd9abc696bcb0ebcb0df7af2c3781cab2e21b0ebcb2e2caf22bb2ecab2ebcaf2bcaf2bdaeebcaf6bcaf2bbaf2bdaeebcaa2a88aaaaad2abad312ad2a7a9aa63d57c5f16e5f17c5ad6b5ad7c5b7825f17c5ad6b2556b5f17d5f16e5977c5ad7c5f57c59b6b587655877d5ad70d5170c537b55644d5570d4f5354c732f1b5af1b6ef1bc6dbc0615c06f17db01bc701bbef1bc6d6bc6efb5ac6c06cbb9ecbc06c3bc6eab5adcc06c3bc6d6b9dc5bc701bc701bc6efc0702bc6efc06e74a301b9f01b9f01c0701c06efc0701c0aa8aa2c2a9ac2aac88aaac2aa6c2a9ec2a99866016b6016b6016b601806015e601805f18060180de380579805ad80587805ad80587805ad745ab805ad805978060180601805ad746016b601805978060174601806017460056dd1805ab545ab545ab5457f555ab54dab53d4d532d0be2f8be2f8b72d6b0ed6be302c36f8be2cbbe2d6be2fabe15fb5abcaf6d6be2fabe2dab5abcb2abcbead6c3aa8aa2abc3a28ad2aac3aa7a9aa639978de378dad78db780df762e0378e1b80de380e0578de36b5e36b5cf78e0378e0378e036dde3816035e5d75e60361de36c5ad6d60361de36b60375d7380dd780db775e0380e0380e0580e03815c55455155dc55357d555c554dc553dc5532ee = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 199 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104)) (appendSafe (wideChunkSafe sound3 g2_112) (wideChunkSafe sound3 g2_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_128) (wideChunkSafe sound3 g2_136)) (appendSafe (wideChunkSafe sound3 g2_144) (wideChunkSafe sound3 g2_152))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_160) (wideChunkSafe sound3 g2_168)) (appendSafe (wideChunkSafe sound3 g2_176) (wideChunkSafe sound3 g2_184)))) (wideChunkSafe sound3 g2_192)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 199
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x2c0af2cbb1abc17acbaf2cb176bc172cbaf2be16ec016abcb1ec0b02cb166bc162c0b02bfb0057b2ebdb2ec1afebab2ec1b2ec1af6cbb2ebfb2ecbb06cbb06caad2cbb06cab02a8aa2a8aaeb015ab0aceb0aa6b0a9ea6a995e551505314851b045013ebd1384d1304b128491204711845112c1b0443b0423b06c10dec1ad01fb3ecfb3ecf1084101eb3b3ecfb3ace3576057965d8d5e57b65d7965d78205975e57c1fd801f5701ed7963d81605975e5816057f6007965d7b65d835fd7565d8365d9760d976359b5fd9765d976559760d95605515455155d601dd615556154d6153d4d5329eafecaafc3aafec50e6bfb2ab9b16ccadec50e2bfafebfafebfafeccafebab32b7afec4aeaaeafebf0debfafebeb06b4afebfb32b9aeaccb26bfaf6baabaccafeccb26bfae2a8aa2a8aac06ac6b5aa6b5a9eb5a9ab5a99596c1ad97635781a5975e06765d78195975e57c18d801858017d81605975e5816057c1705b65d7b65d836084765d7b65d8365d9760d9760d975f5835a59765d9565d836557d5a5515455155d60165615556154d6153d4d532b8b12c70ac2aaf6c70a6bdb1eba0a02709ab8b1eb8b12b709424b06c108ebdb06bab06bdaf6c9aeac8b22c8aac05aaaacaa6aca9ea6a98d758761d8011579618435e04161d8f5e5876357362d816057961d795c5876257961d77615755e5800fd815d58160d815d5815fd7d5a5795ed795ed795e5775cd755cd715bd515456d558075556d54d6d5356d53d6b532a8f03b585540e0360d0320c02f5a02c0a829545695482755025588220801e0701a060160555004811585655800f59d67585655855403563585555856157d6002d5f5600954d615455e01d5f565600155f5400200299 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x5ac47dad63dad6b5864711b61dac465876b116455875edad63d8644d70445ad63d7f5d5ac17d816edbb61dad61dac3bd7f6b0d761d8024d816057f6058761dab6004d5fd81545504390d545560956354d535454f5354cacac3b0ebcaf2bcb0ec7af2bdb0ec7af2c3ae6c5b02c3b0ec7b6abcb0ebbb0eb8af2cb166bcaf6cb216bcb2ebfb2ebcaf2bbaf2b8af2bdaf2bdaeec9ae484aeebcad2a8adaab046aaad2a9ad2a8ad2a7a9aa65156b58f6b58f6b5ad61d8761dad6e5876b58b6dd7960dad63d875edad63dab5bdad63d816b58763db561dad6adad625875e0b161d795fd7961d876ad8763dab61d935459241da9540215559354d9353d4d5328ab0ec3af082af2c3206bcb0ec6af2b8b0ec7b6480b007fb0ebcb0ec3b12b8aeec3ae2bcb0048af2b8b02bcaf6c01fabfb02bcaf2bcaf6bcaf6bbaf2b8aeeb7af2bbb26d91f6a8aa2b6aac0faaab6aa6b6a9eb6aa2a6a99595ac3e5ad63dad625ad618f761dac3d5876b5843cd803c5ad63d875edad63dab5bdad625816b0ef61dad61d895c5ab6b58961d8023d876057f6058761dab61d896ad87545516a5516a550075556a5536a5515354ca7ad5b56bb1dabbb5475aeed5ae6c5b62b7b56c7afebfaeed5aeed5b0ac4adebbafc46aeebfb32beb62b7afec1aeebbb62bbaded8b26bbaf6b7abad8aeed8b26bbae2a8aa2d7aac0daaad7aa6d7a9eb5a9ad7aa14a5ac3a5ad63dac39dac3958638d876b0e161dad610df600dd6b05f61d7b6b58f61d895c0db6b589600d96b0d761d716b58961d716b589615895bd876008b605815f85d61d876ad8412d7f61551545a8355a954019555a954da953d4d532e4d2340ce33570328c95c5a75d0c6310c35c5895c0c1625702b8895d0795d05b5c5715bd74125755d551690bf688176855354d5153d4d531b5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 8 0xbf2f8bd2f2c3b1ebcaf6c32ec5e146bc2eabd2e6c3af4b8aeac30d0b7b0ebcaf6bdaf2c32b2bcb0eb8294a42749a2388daf2c32087b1d87119abcaf050af2bc0eabc0cebcaf2bbaf02aaec222d8b5aa2a8aa2ab0701baa6a9aa2a7a9aa65d961d875e57961d8f5ed7961d7362d8161d7961d795ed8763d7961d7761d715e5962ed795ed965a57965d7f65d795e5775e57b5e57b5e57b5dd935c9675dd795a5515b5560d5555a5535a5515a54f5354ca02d6b12d6b1ec3b06c317ac3af6d6b1ec5aead6b1ed6b5ac3b0ec3b1ebdb0ed6b16dbb7ad6b0ec7b5adcb0ed6b56d6196c3b1ebc172c3af2c5af2c3b1ec3b1ed5b86c3b1ed5b0ec92cac9aa2a8aac19aaac9aa6c9a9ea6a995e58db85815e28d8f6e15d6e05256db96395963db8519384b918408f43a8e03258e20072195c2109565555154551558315555153d4d531acb0ec3af2bcaf2c3b1ec3b1ee0ae6c5b02c3af2c3af2c3af2b8b0ec4aeec3ae2bcb2c4faf2bdb2ebcaf6cb2a6bfb2ebcaf2bcaf6bcaf6bd2a2bbaf2bdaeebcaeec9ae4a7ad2a8adaab05eaaad2a9ad2a7ad2a8a9aa65514d62d72529495cd8a51d7362d8b6fd744b1175cd8b6cd855cd855d5735bd8562575575735f09d5cd7d5cd7d5cd6f5f5835d55d5cd735cd735d57364d735ed75575735cd7364d735c57451551545515582d5556b54d6b53d6b5356b542e2a1b12dbb1ec5b04a00d2c5af6db27ec70a6c5af6dbb1c9eb6ec5276c5b6c9cb16dbb16dfae89522ac5b6c801e6c51bc63b145b136c50fec50c6c5b16c5b1428b16c5a9aa6aa2a8aa2ab056aaaa6a9aa2a7a9aa65396013765d804d5815c1324c5816f12f605964b12b605bb6ed81605803fd815fd803658160095605815fd816057b60129609276057b601255fd6e48921605815fd8013d7f605515455154027555515455354d5153d4d532b2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_24 : wideChunk book at1 at2 0 24 3 0x5ad63d8d6196f61dac56d876b14c4f5804ddad61dad61dad625ab6b0e761d71605826318b61d7b6b5c96398961d716b5896ad6f7198761d802ad876057e1b58761dab61d896ad87545516a5576a5500f5556a5536a54f5354cb1abcb06d6b1ec3af6d6b1ec3af6d6b1ec5aead6b1ed6b1ec6b0ec3b0ed6b72c3b5ac5b6ecbb5ac3b5ac3b5ad5b5872b0ebc152c3af2ca0d6c3b0ed5b0ec7b56c3b26a8b26a8aa2a8076aab26a9b26a7a9aa651561d875e57b5ed7961d8f5e5875cd8b605875e571619855e5875e5875dd8633d7965d835e5975fd975e57b61d8d631835e57b61d8d5dd6f711815e5795dd9615d77605695455155d61555695456954d6953d4d5329e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 27 := (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (appendSafe (wideChunkSafe sound2 g1_16) (wideChunkSafe sound2 g1_24)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 27
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x340c8300b82c0a82809d5c090220801e0701a06016050120455a0380d5680a0200756d5b5655a0155800d5154551558015555354d5153d4d531c7 = true := by decide +kernel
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 512
    let tail := s >>> 9
    if code < 191 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-191]?.getD 0) && wideEdges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 128-1]?.getD 0 :: wideExtras dictionary k (v/128)
def wideDecodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 4 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0x1cb,0x147,0xcb,0xe7,0xc7,0x187,0x1c3,0x127,0x14b,0x67,0xd30400,0x1c30400,0x182092c,0x38a2000,0x60832c,0x22cb040,0x400184,0xeb,0xe3,0x383,0x1441820,0x183,0x143,0x303,0xc3,0x283,0x243,0x92c308,0x1d3,0x1141820,0x30ca208,0x921840,0x153,0xd3,0xab,0x193,0x18b,0x12b,0x6b,0x100430,0x13496d8,0xd7,0x197,0x32c920,0x1020a0,0x9b,0x10f,0x97,0xdb,0xcf,0x8f,0x117,0x4f,0x313,0x19e78a0,0x20b,0x113,0x10b,0x213,0x8b,0x30a2c8,0x293,0x93,0x4b,0x11b,0xa7,0x107,0x87,0x47,0x27,0x63,0x7,0xb,0x23,0x43,0x17,0x203,0x8d,0x83,0x33,0x37,0x2b,0x1669820,0x13,0x103,0x920400,0x1820400,0x38a2494,0xa3,0x89,0x22c9440,0x16ca084,0x38a2084,0x1820984,0x403,0x1440184,0x111,0x141820,0x92c348,0x1430c8,0x53,0x196d348,0x1b,0x3b,0x30c8608,0x73,0x123,0x1a3,0x223,0x1141430,0x57,0x3496d8,0x72c920,0xf,0xb1,0x1860a0,0x2f,0x5b,0x207,0x131,0x1de78a0,0x100420,0x5964a0,0x196c308,0x99,0x9a78a0,0x38e2c8,0x78e2c8,0x109,0x60a2c8,0x85,0x1d,0x13496c8,0x119,0x91,0x15,0x49,0x22cb0c4,0x228c32c,0x121,0x16cb084,0x61,0x221,0x5870c8,0x921868,0xd,0x9860a0,0xda78a0,0x5860a0,0x930400,0x1c30184,0xc1,0x35,0x3496c8,0x45,0x241,0x22cb084,0x1870c8,0xa1,0x1820184,0x25]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xf000f,0xff00ff,0xf0f0f0f,0x55555555,0xf0f0f0f0,0xfff0fff0,0xffffffff,0xff000000ff,0x555500005555,0x555500555555,0xff000000ff00,0xffff00000000,0xffff0000ffff,0xffff00ffffff,0xf000f000f000f,0x55555500555555,0xff000000ff0000,0xff00ff000f000f,0xff00ff00f000f0,0xff00ff00ff00ff,0xffffff00ffffff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5500550055005500,0x5500550055055505,0x5550555055505550,0x5555000055550000,0x5555000055555555,0x5555005555550055,0x5555555500000000,0x5555555500050005,0x5555555505050505,0x5555555550505050,0x5555555555005500,0x5555555555505550,0x5555555555555555,0xaaaaaaaaaaafaaaf,0xaaaaaaaaaaffaaff,0xaaaaaaaaafafafaf,0xaaaaaaaafafafafa,0xaaaaaaaafffafffa,0xaaaaaaaaffffffff,0xaaaaffaaaaaaffaa,0xaaaaffffaaaaaaaa,0xaaaaffffaaaaffff,0xaaafaaafaaafaaaf,0xaaffaaff00000000,0xaaffaaffaafaaafa,0xaaffaaffaaffaaff,0xff000000ff000000,0xff00ff00ff0fff0f,0xff00ff00fff0fff0,0xff00ffffff00ffff,0xffaaaaaaffaaaaaa,0xfff0fff0fff0fff0,0xffff0000ff000000,0xffff0000ffffffff,0xffff00ffffff00ff,0xffffaaaaffaaaaaa,0xffffaaaaffffaaaa,0xffffff00ffffff00,0xffffffff000f000f,0xffffffff0f0f0f0f,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xfffffffffff0fff0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 17 15 #[0x83df03fd97fbdff797edfbc3ff077e1bfc36f8a7f14de2ddc5fd927f24fa,0x42ff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 105 22 #[0x7892e801bbe6e93b8018fe4837f5214fd8493ea0a4ea487be9924fa7a93e921bba6e93a9218fa4837e5214f9,0x2c1fb4b0ded2c53b6117f6825f9a017f6645fd9e97f6785ed9b97e68493fa0a4ee8093e801efe6493f9ea4fe,0xc7f8a07fd2837f6094ce805379e149e284779d14de625378014fd845bba016ee00ffb9916ee7a5bb9e16ae,0x8236ba00dbe1a32f9b8dae1a2ef9a8dbe00b6fa114de8253ba014fe645379e94de7852f8011fe00ebf9b94ce,0x7a1df9e073e721df9b876e0e15b95077e8437fa08dee8037f800cfe6436f9e8dbe6e37b800bfe00d7fa10dbe,0x82f2bc009be010fbe037ef78debc00fee841dfa0876e801df9907fe781ef8039fe6e1fb8005ee00abf99077e,0x38bf000bf8003ee0013fa032ff00dbfc015fe0023fa13cbf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 191 29 #[0x6e90dd500486baa12431b505218ea00c527cc24837e60a41bd290f0df97a906dcb74837a402417f309214d98290a74a43c53e521b297201d24f9,0x8090a7c803c53f592429baf1214b9006ca5e807493f401829ba01c24ba009117d004887a80242bf201208f98490ddd41486ea804349d4dd21eea,0xdcf773c6e92a8037375c0001aee00907f68084637804131dc00031fd84906fec14837b60241bf2f520dbd6e906f680482ff612429bb05214ed,0x78dcbd3007092f800045fc01202fd00010f700480fb603249f401b24fa0090afe804823f613c497505e24aa0108ddf00826eb804349dd01ba4ea,0x585f6c22c533601629da01f94ed7858a5680745bb40312dda0000fed00e0bdb002e0bd60322fec01b17f684f0bdb41785e980432fcd01b97e6,0xe0b57002c0bb401609db01916ee00d8b77002c57b401611db09e16ae64583f6bc2c1eb40392dda01516ed00001f6c22c37b60161bda00b0ced,0x17ec22837760141bfaf4a0d9d000047e80284f3a0bc291d00a11de00505eec162533802f28bc02114dd0104a76808053f403c297a0003afd,0x5027ec064537803629bd09e149e82f0a57008047f8043299d01b94ce78dca470084c77804163dc0002f7e78503de802817b40310ffa01514fd,0x3c6f68000aff80406bfc00682bd003425e805836f80431b5d01b8dae00ac6df406a36f80425b7c020adae00dd6d70070527800027dc00a03ed,0x1a770000a3b803755dc01b077e78dc397000e19b80340edc014076e6ea83b7001a0bf400d07da00684fd000167f406436f80361b7d01b8dee,0xdc4d700803fb80007ddc01e0fae000177700701cfa0320efc01b07fe84f039f41781cb80090f7a021876e80dc3b73c6e1eb80000ddc00787ed,0xeefc0001d7c00026fe00019f700009fb803209fc00010fe0100aff00780af803c075c02109be01044d7000007b803709dc021bcaf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 125 36 #[0x1324f900013a4e90001210f90001223ea010d21baa0001724e901098a4d901058a4e9009110df9009108de96e90f0de90091094e90001213e98490d94998290d94a9000121df9,0x20b1ed000110dfd000108ded80dd20de900015a4f900e12149d0001114dd0001094ed0001213ed00d9214d984f12149982f1214a90108d949d0104d94ad000001dfd0104c14cd,0x10fd00f1202b900f1203a90000d82bd0000d83ad0000023ee0001201ed010de24aa000219bae000002eed0000f0fed00f120fa90000d8fad0000c02dd0000c03ed0002131dd,0x12ed84f0b148d0109896cd00017966d000200fed0001e0fad0001d97b600f0b82b50000b81e5010de17a60001da4ba000120ebd0000026fd0000027ed00019a4ed0101215f9,0x13ed0109e149d0105e14ad0001d96ae0000b0ead0001316ed0000001ed00c8b04ed0000b10ed0100b15ed00f0b02ad00d8b07ed0001e03ad0000033ed0001616ed0001596ed,0x681ad00dc684ad00d4684bd0001682bd00021adae0001d949e0000030ee0001394ed00c8a04dd0000a10dd00f0a03ad010de148e0001883ed0001414ed0001e02bd0001814ce,0xdc487ad0000029ee00f0787ad0001707ed000150fed00008077d00014876e0001f076d00010076d000130dfd000138ded00c8684bd00dc684ed010078ded000130dbd0000e0dbd,0xabe0000a84fd0000482bd0000483ad0000025ee0001e01ae0002189ae0000784ed0001d873e0000807fd01084873d01044872d010de072e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 26 29 #[0x2c54276007806b4b100fd800b8ab5785c0d280002af400033da0199bad00012f6bc4806a401b035aed2149900c127480364eb402549d290d93a9,0x9035b0c4872d007c3b68f1a13b00251b5a01681ad005054e8032533400061da00b0aad]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ i t, at6 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x1068442613068303683c1a0d0783c1e0f068341e1218e0d068341a0f0783c1a0e146110984436130784c26121461109894220d068341e0e1460f068341e0f078303f8342213068341a0f07a505183c1a0d078382d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x3078341a0f078341a0f090a359a50128341a0d0683c1a0f06868518941e0d128941e0d09890518341a0d0683c1a1b06830518442225088441a0d06830518341a0d068302d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x20d069841a0d068341a0f120b4003068341a0d12890368341a0d0683c1e240fe0d068341a0f0686c1e0c1460d06834220d068341e2414611098942211068303f8341a0d0686c1a0f0683851 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 2 0x20f068341a0d1283c1e0f068386383c1e0f0783c4a0f0789051 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 26 := (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 26
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x1078941a0f078303684c1a110784c22950986c261b0686c1a0f098fc26130984c261233e250683c1e0c0b60d0984c1e1309a541a0f4a8441a1b0d8341a0f0d7f4261b0d84c262510868f383c1e0f078841e0f098444a0f0a83c1e0f07890020f1283c1e0f1283c1e09108941e250789442124ee0d0783c460f069841e0f0683c21fb0683c1e0f0783c1e0f078944a0f071d50683c1e230783c4801068341e0f068341e25068441a0f0683c1a25071c30989c221109834261b0d8341e1b038344e0f07834260f098841a0d07830ea = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x84c26250684c1e0d0686c120d0d8341a0d0686c120d0d8341a0d07838e184422130984c22130885426110e8fc22130884c221303844261b0d8442a1b0884c26130984c42204ee2745acc1e131389c1a270283c4e0d138341e0d1383c4e21068341e0c38611068341a0d0686b3e951986b361b1586c561a01145068341a0f1b83c6a0f1183c560d1483c6443c1a0d068341a0d06834121b098341a0d068341a0f028341a0d068342a0f0d8541a0d078343604fe277068341a0d028341a0d068341a0d3084c1a0d0683c1a0e2d20d06834120d0d8341a0d048341a0d068341a0d068341a0d06838cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x10984c2213088441e0f098844a0e0283c1e0f1283c26130783c4a0f1284c2407098944212482270684d16b3078344e611384c4df5138344e0efe8341e131283c1a271384c187e41e0efa8341a0f0788c1e0d0383c360d0783c1e0f0784c1e0f0783c1e0d128942482c1a0f0788c360f128841a0f0683c1e0d078341e0f0783c1a0d078941a0f0684c1882c1a0f0797c1e0d3083c1a0f07843f60d0783c1e0f0783c1e0f078941e0f06890fc8341e0f2f83c1e24028341a0f078341a0f0683c220d078341e0f078344a243ce131384422130684c360d098241e1b038344e0d07834260f098841a0d078341a0c416130683c4a21088341e251083c4a25068341e0f0783c1e0d06830cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x1068341a090684c1a0d068241a0d068341a0f0783c1a0f0617b078941a0f0783c1c1fc260d0883c26114a84c36130684c360d0784c7e130983c1e130984c2470c1e0d0783c1816c26270884c1a110986c1a0d0986c1a27068341e0d0684c1213068341a0f071e70986c261b0984c1e270d0244a0efd84c260f0786bfa250d91c1e1b0783c4a0f1283c4a24482130784c1a0f0d7f43625077ec1a0f0d7f41a0f0d7f4360d0783c1e0f07830f383426130784c26950686d2a110686c1a1b0683c35fd0986c1e0f0986c26251086905 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x20d068341a0d0702c1e290797c1e29068ac1e282660d068341a0d068341a090d84c1a0d068341a0d078340a0d0683c1a150786c0e0f0683c189041e130986c4a0f1283c220d1283c26130d8943624fa1570783c1e0f0783c36131283c0e0f0783bea0f137d3ea250783c1e250d83c2a611286c4a0f0d6bc1c9dc1e0f0783c1e0f0883c4a0efe83c1e0f078444a0f049841e0f088944a0f137d3ea25078144a104ca25068341a25078344a0d1286c4a11078941e0f07834185a44a2507893fa0f068944a0f0783c1e0f1283c1e0f0d8944a251019f068341a0d028341a25068341a0d3083c1a0d07848a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x44e8b1383c2627138344e0f138344e0d078344e0f138841a0d078341a0c3aa0f068341e0d068341a0d0783c1e0f0683c120f128341a2507894420d078341e050d8491783c420f0783c1e0f098441e153083c1e0f1083c2620fe8941e0f078942225078544a131283c260b09289068341e0d068341a0d0783c1a0d0683c1e24fe8341e0d078141e0f078341e25078190e83c1e0f0783c1e110783c12150783c1e0f088944a0e0883c1e11128941e13108844a0f0389420994220d098341a0d06834362b4a8cc36230d6d4362b0d038b486c261b0984c1a0f078681a250702c1e1b0783c4a0f088341e0f1283c36250d868061b127f436b44ee0d0684c1a0d068341c0d07a5c1e330788c1e2b098a0ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0x1128944a250d84c2225128842a25128444817088942225238444a1112894961508894221ada84422465120f0883c1e0f1205c4a9d1290c4a4f098ac1e28266110984436130684c26130d6544eb70d02435990d65435922f60d068341a0d068341a0d0683c1a0d069841a0d0a8341e0d068341a0f1283c0a0d13054189042613128344a130783436090d86c1e0d0683c362106834360707830d884422130984c22130885426110e8fc22130884c22130882c261b0d8442a130d84c2613092410884c2225088941a0d088541e0c08834220d088542212098341a0d078341a0d078310e83c1e13068402d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x83c1e0f078241e0f0d84c4a0f0483c1e0f078941df51283c1e0f1283c1e15308941e25078941e044ee25127ec1a250681c4a0d098441e0d308941e251286c1e25128941e0f07890f383c1e0efa83c1e110683c1e0f258941a0f0783c185141e0f0783c1e0f1283c96250783c1e250792c4a251283cc225078941e25078443625079844a0f302770783c1e0f0783c4a1107824261b0884c4a0d091330783c1e0f0783c36131283c0e0f0783bea0f1283c1e0f1286c1e153089436250786c1e04482110984436130984c36b91306435bb0d6d435950d648ab8941a0d128341a0f068344a250789442250d83c1a1b128443a0f0986c4a25127d105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x2271386c4a131389c1a271289c1e0d138941e0d1283c4e0f068944dfd12068f38941e13078483c1b44a0d068341a0f078341a251283c4a210d83c1e0d1283c49f50784c3625120744882c1a0d0d8341a251383c360f4c8f8343ac1e210783c1e0f0784c220f0a9841e0f078841e250783c1e250d8941e151284c4a0f0984c1494c1a0d068342a0d068241a0d088941a0d068341a0d078342a0d068441a15068341e0d07831208941e11098444e131283c4a0f098844a0f078444a0f1284c1e09091b10989c260f08844261b1283c260f098844a0f128444a0f07894260f04848ea = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x10783c1e0f1083c1e13088941e150783c1e0f1283c42250783c1e250783c12211283c4a0f12848449dc1e0efa8341a0f0797c1e0d0383c1a130783c1e0f0786c1e0f078342625061e70683c1e5f0983c4a210683c1a0f078341e0d0783c1a0d07834260f068441879c26110d84426130986cf2261086b9a1ada86b321ac9157068341a0d068341a0d308441a0d068341a0d069842221128341a0d068444a0d069841e24fa83c960c512130883c2213098941e1b1086c4a0f0786c4a0f0d893fa0f12868cf83c1e0f0783c1e1b0983c12610783c1e0f128383a25077f41e0f1283c1e15308941e25077f44a1a07289078444a130707836 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0x83c3625068902d89d76270784c4e0d1389c4a270689c4e0f1392c1e0d0783c1a0f06894487544a0f128941e0f068941e251283c1e250786c220f079844a0f0983c3625120744882c1e0f0883c1e0f07894e2255389466252784c460f141570783c1dfd078341a0f0783c1e25128941e0d1283c1e24fe83c3467c1a130783c2613138341e1afa89c220d0d8341e1afe8941a150d83c261b09893fa1b0986c1e044ca0f068341e0d068341a0d0783c1a0f0483c360d0686c1e25108341e0d07814261a4160d06834220d1283c1e650775419b90609419a70d088ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0x20f0783c1e0f078441e0f308541e0f0783c2225079842a0f078444a250792c4a24148941c2b1284494a241e0f068341a0f07894960d078341e0d128341e0f121570783c480dc1a0d078341a0d068341e0d128341a0f07893fa0d078341e05078341e0507890fc8341a0d070a41e7d0797c1e29078a44a3221e110984436130984c35d71309c35cd0d6ec34090d648ab8442625088441a0d097ac25bd0d75425b50904c24062ae0d0983c261309a541a1b4a8441a1b0d83c1a610686c261b0d893fa1309868f3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x20d068341a0d069840e67068341e0d068341a61068341a610784c1a0d308341a0f06834c2610d92c361b238695f8341e250783c181b4260d0784426114a84c36130684c1a130784c7e130984c26130919f0783c1a250705b0783c4a0f070b0368941a0f12838581b41a0d068341a0d068341a0d068342a0d06834c20d0683c4a0f02890d884c3625068344e0f0683c361b0686c2a0d12834360f0783c360f07830e1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0x41a0f070c41a0f068341a0f0683c1e0f127ec1a0f068941e0d0783c1e0d07890fc8341a0d0981c1a0f0686c52271486baa1b1486b321b15169128341a25068341a1b0883c1a61128941e0f078941e250783c361b128903a243f20d068341e0d0683c1e0d30834360f078341e0f078341e0d07893fa0d0d868f386c22110984c4a0f0d8941e11068941e1b127f41e1a2ae0d068341a0d068341a0d068341a0d068342a0d078341a0d068346227061d506834c20d068344a0f067dc19d7068a4182f06af436282d20d068341a61068341a0d30894c1fb068341a0d06834c20f068341a0d0683c1e15068341e0d0d8693b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x1078341a0f078341a0f09895622419894e2240b8681a0f1417b068341a0d078341a0e19838620d19834860d1983c5055c360d0984c1a1b1283c220f1283c4a0f0d86c36250d7f4482c31a0d068341a0f0686c1a810675c1a7906ae419950d648ab8357e0d128344e2513acc360e0d0d90683c1c31078342a0d0683c1e0d0a8341e0f0783c220f0783c4a250683c1e0f1220b07838620f0783c1dfd0883c49fd1083c1e0f078444a250783c1e111291c4a0f0d7f3fa250789422465120f0784c1e0f0783c4ab1120c44aa712a743697078a0ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 5 0x41a0d068341e0d0d8341a0f408304e0c10830320d5b89b245ec1e131286c1c1e0da0d0683c1a0d078341a0f078341a0d0783c49fd068941e0d078141e0f078341e25077d11783c1e0f0783c1e11077f41e090a83c1e0f078444a25078841e0f088948e250786bf9fd1283c0e25082890684426130683436874a0ac36710d6d4362b0d008a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 125 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 125
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x1077f41e610783be20f078841e0f0d84c4a0f079841e61077f3e9830798449ef0798449fcfd83c1df10783c4a0f127f41dfd0783c4a47078941e25078941e07127f41d09c1df1079841e0f3b83c1e0f0702c4e24f883c0e0ef883cc20ef883be20ef883be224f783c060f07893de0f127c41e050783c4a0f127c41e031283c49f10780c49f10780a1c83bfa0f0783be20f078841e0f0d84c49fd078241dfd077f41e0f077d41e24f783c1e08fe83c1df10783c4a0f0783c4a4707893fa0f037f3222507893fa0f03893fa1ad7439077f3e19b079841e6107883fa23077f4c1e7077f4359b0798449fd2583c1e0f078841e0efe86c25ab127f41dfd0783c1e0f120141e250780c1e0f1291c1e252383c4a0f1283c49fd074930783c1e6107883fa230783c34090789441fa0383c120f0783cc20f1083c1e1b09894420f0483cee0f3083c1e240183c4a77078541e61077f4499b0781c4a0f128841e07127f41e0a9020d0d86c360f0d86d1a0d078941e8b098344e27118344e27068941a150789bea271283c4df50d89b5e271283c36271386c3624fe89c1e026e60f308380a0f0700c1e0f0783c220f127d41e05079841df0f888c1e61077c449ef079842253127bc1e0f127bc1e2507893e9eec183c0625078444a24fa83c0624f883c0a10f7893e12041a09068241a09068341a03068342a0d0684c220d0480c1a09036441a090681c1a09090041a09068241a09068341a070683be20d06834060d0683c1a0d0683c420d078321c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x1068302e0d068341a0d068941a0d0683bea0d128341a0d078344a0f078344a0f1567be22cf888be22b018a3e19c5a20f0783c1e0f0786c2625078241e0f0783c49f5078941e0f0789436151283c0e25078941e2acf7bb39eecd7bc55a9157c028c641e0f078340e0d0783c260f0783c1a250789336251c8933a24cc8932e1aca8382482c1e1b078341e090783c1a0f0483c1e0d068341a0f068946e251a8946624cd8932e1aca8382094c1a0d06830260d060441a0d0681cc1950681c4e1b068341a0d068341a03068241e03068341a030680c1a0d0180c1e270280c1a0d0681c0591068141df1138340e0d0183c1a27017d24083c1df10683cc20f0783cee0f077f41c0f0783c49fd0683c0e0f0683c1e0f0785c1e0d0783c1df1068341e0f128341e2507893e20d1283c1a0f0683c18f341e21079841e0f3b83c1e120683c4a21078541e21079841e0f0783c2611128841e15079dc1e21077f41e211291c1e090783c4a0f128841e191283c4a21078244a21078221c86c1a130983c36131f86c1a0d1386c4e0d1289bf60f0681816250786d1e1b1283c35fd0d86c4a0f0d86c361b0d893fa1b0781995 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x426130684c1a1b038341e0cfa834360d07834360d078343607078344d9e076744d9b136644d97136544c1e55a110884c26130884c221d098442a3f0884c22130384426110986c36110986c0e130984c25aecf0346408cd6bb2daeca6b838c641df10783c1e0f079dc1e0f4589c49fd0781c1e0f307c41e0f077c41e24f783c49f0f783c1df10783c4a0f127f4960f07893de0f127f3ddcb078144a0f127f41e030b06c1e068ba0f0783c1df10783c420f0786c2624fe83c120efe7c41e0f0783c1dfd127bc1e0f047f41e0ef883c1e250783c05fd0783c4a4707893fa0f038941e24fe83c0dfcc8893fa0f0145d068341817068340e0d068341a24fa8341a0d068341a0d0683c1e0f078dc1e39070141d990765c199307671568341817068341a07068941a0d068341a0d068941a0d0683c1a250783c1a25077f46dfd1a00b35fccb81b25fd192d1068241a0d048342419068341a0d068341a13088341a0d068382e0d068341e0d07833fa36fe8d4ee32fe88bfa2b158a17a84c260d0683c1a1b078343607078341e0d13678159d138b44e23138ac4e29138a905 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x20f078341e050983bfa0f0983bfa0f0786c4e13127d4260f0383426130d86c2613498341d9508834361b11834361b0686c261b0586c261b0d849cb834361b0786c361b468344e2507a2c260d1389cbe0d138344e25068541e26fa89c4a0f137d43626d789c4a0f0d89c361b0d89c3624fe89c49f072e170686d2a1749a344e170783c2df11285bde0f0b84c1a17136a41a1707834c2170b0b44a16f785c1a05098341e0f0b7c44a16f783c2e0f078941e250789448fc41e0f079841c2b07838520f0789c3624fe83c0a0ef883cc20f0783be20f0b7c3e224f883c120f3083be1f11183c0a0ef8893de270283c1e24f789c49fcf770c1e031289c49f10780c4da90780a6483cc20e1383c1c250783c1e0f0883c49f5078141e61077c3e25f079841df1079841df10894c49ef0783c1e0ef88941e24fa7bb060f0183c1e1112893ea0f0185be1f1127d41e03087bc21ee96e130984c2e110984426110985c261ad784c36130986b5e0d09824261a1183426090984c360d0684c120f0d7c41a17068341e0d0683426030784c420d068341e0c80625128944821128944e1b0885449fcf760c2224fa8944a251284449ef087bc4a61088944a250889b52110a893e9eec1844a625088942215127c421f51289be9f5137d4062508814092041a0d068341a0d048341a1b098341a0506834120d0683bea13068340e0d0683c1a0d0683bfa0d07833e99ef8a43e99afa663e996ca649b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x85c1a950d86c1c3d0786c36170b85c1a0f128341e250b83c4a0f0683c1c754260d4a84c1e131084c343b0784c22130684c22130884c22950986c260f0681c1e1310894364707834120f078941e131f83c1e250784c261312884260f0484c4a21098944112c260efe8341e610783c1e11078841e0f0986c2624fe8441e090983422130984c219d098341a1b0986c18390965426130984c26130934f0d8342e130d84c3613068343626d48341e0d0283c35fd1289bde0f0698436270b83c1e250786c360f0786be2250d91c1e0f078941e1b1286c1e030d893fa247e21706a542c391489c2e1b0b8342e170b85c1e0d0183c2df11285bde0f0680c1e0f0b7c44a16f783c2e270783c4a0f0b85c1e0f1283c2e1713893e2170780c2e24f889c49f08961b0b84c36130d84c36130d86c4e0f0786bfa25137bc1e130d85c1e0f1283c1e0f0d7c44a1b2383c361b0d6bc1e0f1283c361b0d893fa1b0d0dc3624fe86c35ae8061b0b0d41a0d0986c461b06814361b068141e1afe86c4c3307834c21b0784c361b136a4261b0986b561b0d83c1e1a158941c270785c1e0f0d7f44a1b2383c360f078941e250d838261b127f4493241a130d88c360f0d7f436261883c26261784c1a130d84c36130984d2a0d0783c3429128384a0f4a8441a1b078340e0f0d7f44a1a1083c1a070783c4a0f0986c2624fe86c1c110d893fa131282a64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x2130684c360f0686c1e0d0d81c1e0d078342613138a452291312c4e5f138a44e2b138a1178341a0d061441a0d068343613068341a0d068141a27028141a0d077d4360d0683c360f0d8ac79f0ce7c091f1117c455a914319068309e0d068341a0d068941a0d068341a05128341a0d068344a0f068344a0f138140a29147c08df12f7c45203157c450c1c1e0f0783c1e0f0d84c4a0f0483c1e0f078941df51283c1e0f1286c0e250781c4a0f1283c3607038ac55eece7bc45eeda6a455f02634f0b86c4e1b1386c4da90d8b44c4b0d6bc4e1acc85c2e170b89be216f86a09216f77c08e1af889c2e271389be226fa89bde26fa89c5e05137d44df1137ec4df11389c4dfb136a3e015136a3f583137ba7683c1e0f0681c1a0f078941e0f07834260f06834484512654499d1266449b50d6541c4045e0f0983c1a0f0483c1e0d078241e0f068341a0d078341a0d1210c4995128cc4821126d43595070f93b8341a0d061041a0c1f8341a0d03983260d0389c360d068341a0d06834060d0483c1a0306834060d018341df0f883be227028341a0efe7c3960d0283c4da9077f41a030783225 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x85d2a1630a2c4e1b0d8342e170783c2df11285bde0f0b85c2e0f078941e1b0783c1e16f88942def0786c2daf1383c1e250786c2e1b0b6bc2e0f0185c2c5f0d893f90542e130d84c36130d84c36170d83c1e1afe8944def0784c36170783c4a0f0b86c1e0f0d7c44a1b2383c361b0783c4a0f0d86c35af0d893fa1b0780c3624fe86c49f082a0d068141a0d06830a20d068141a1b088341a0d06834260d068341a0d0783c1c5d076541d9d070ac1d990765435925c60d06834185106834220b128342a0d068341a0d088941a0d068541a110a8241a0d078941e111016c4297108c851a71065415926560d068309e0d0681c1a0d0683449f5068341a0d068341a0d0683c1a0d06838b20ec98384e0ecc83b6a0cca83b78b441a0c278341a0d068244a0d068341a0d068344a0d068341a0d1283c1a0d1283c22150a7f0adfcc9093a9fcda81b29fcde3070984c260d09824261a2a8342611098441a0d091441e0c278341a0d078341a0d0783434530d8ad2a330d88c362a5a20d06834220d048341a0d0684c36110984c1a130d8ac362a1c674362d0d88c362b0d8a117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x20f0783c1c6d0783c36131283c1e0f0783c49f50789435af1283c4a1b1283c360f14913de42f76ebddbad48abe2285c6130d84c36131384c1a270d1ac1e0cfa84c360d0683c1a0d0686c0e0f0d7f41a0d0683c1a26ca858d2261a89b3226ca2f50983426130686c0e1b07833ea0d0d8341e0d0686c0e0f0686c0e0f068341a26ca0f33a261989b3226da89b2a26332e306834360d13834061b1386c1a050d8341a0f07898ba25071641e270989b5e270783c4df5128988a0f098341e0f137d44a26fd83c3626d789c1e0f1283c3627136a43624fe89c4c1f13893ea1b136ba7684422130984c22130887426110a8fc22130884c220b09844261b0986c261b0384c2613098442a14d765075bc187535db4d76535c6469e130986c361b0986b5e130586b5e130584c16074d84c36130d7f42620d716c3646fa15c26210d84c36270d6bc4df51310c25f513848c61afe86bfa1b2386bfa1b0d86c8e1ad76b83a1ad791b961ad74ed06834260d09653299d491833194c90eb1383426314c8341a270489c4e13138141a0d0689c1a0706834260f1384c4e12ca6542d9d0b06c2c2d0b6642d950b6497a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x83c1e0f0783c1e210d84c4a0f0783bea0f078844a26398941e0f077f44a0f1283c4a0efe8941e25077eb69ef4f7eb75fada6532df4c9361128944a150a8944a252389c061b088244a24fe8544a250a8944a11121c42225087ec4a20fd72c4a24fd84449fb088944a210a84449fb0889422471794449f5088942247136d421fb0891bf5ca9920f0784c1e12ca6d369bada6d329921d6270784d06270783c4e211384c4e270783c1e27077f44a0f138444e12da6d42db50b6ec2dbb0b6d42d950b6495f83c1df50783c1e0e3684c260f127d41e0f0783c1e1b1283c1e0f0984c4871126d44a43126ec49b50d6541d9257e0f0783c1c6d088943a250783c960f0783c22251283c1e0f1292c1e25098941e11078736a1d4e874864f2082b2a20c92f5078841e13078844a210783c1e0f0784c22250783c1e25071b44a0f1283c4a0f1283c8c6f238a4ee292393c562afe8a17a83c1e0f0883c420f078941e110986c26130d8ac3629148a435bb0d6ec362b0d8a105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x11291c4a25127bc4a250d84c2225108448e25108948e2523893f625088948e11128944247128942225088944211128444a1123893fa11127f422470d20422470891c8dca87225237bb9a250a8948e152d8948e1b028948e11178944215338448e21128944a252386b5213088944211238948e2512844487d088942224f88444a11128444a11127f422243d8448e1092625128344a05098948e25128442624fe84c21fb09893fa0d0986c4e130984b9a0d0d664220d0d834361b0d8340e130d86c261b0d868ee126e60f0783bfa0f307f4ce0f0786c1dfd127f3f47f078541e0f079841e210783c3613128841e09077d41e610783c4a0efa893ea0f0a83cc20efe8940e0efe8941e251083c0e24fe83c092044a2512854487d128944e1b08893ea1123893ea24f78942a24f78942225087bc4a211281449ef088144da90894c49f10a78c22270889421ef127c44e24f889b5e24f8843ddee3a8448d24c1e21078841e210783c1df10783c26111283c2a0f107c41dfd0788425af078844a212372c1e21078841e21077f41e25078844a0f0783c4a0f1283c2a25078941e25078221c83c1e0f071ec1e0f077f49479077f44e1b1283c0a0f0783c1e0ef883c4225077c44a0f077c41e24f77bc49ef137d44a0f018948e0ef88941e2507893e1fac183bfa270780a25f87f3e9fcfa7f35076fd7f331f0f87c3e1eef81d3f5f0fa7d3ddf4fa96bcdfaf87ebe9faf813131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x44a0d0a8341a25128342a25127ec1a0d067ac220f069844a25128944a0f127c41e25078944a10448441e251089421fb07893fa250783c2e3112895122479a25238942a250a894f2250a8940e1b0284b5e11178944215338944a252389422250891c4a21128942227088944210f789442110d8444a1123893fa1b127f435af0d6bc22472321c22469260f108841e21078841e0f0783c26111283c2a0ef883c420f107f3860f1084b5e0f108944246e583c420ef883c1e0f108941e211283c1e0f1283c4a0f0a8941e25078941e08896130986c361b0986b5e2f0d8bc260b0d84c16310986c261b2384c421b096bc36130d89c4def0988436271384c5e1b2386bfa1b0d86c361ad791b961afe86c35ae80621107f3f9fd106bc16210f99d1220fe8848e204391c41fcfa6bbe9fb102148dfd237f48dae3226512893de0d128544a252389436250883c4a21128448e0f127f44a0d128944a17078941e2512893de25128344a0d068941e25087bc1e250783c4a0f12891e684c4a47068942a25128944a110889442130891c22251084c1a130d8442610ce84c36130684c1a0d0884b32130984c261309849958942a250a8944a251286c26111288449ef128944a47088948e1112894421512894222508894421123893e211128444a1123893fa46e184449fd0891c34830891c22472372a25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x41e0f0783c1e0f0d84c4a0f0483c1df50783c4a264c8941e090783c4a0f1283c0e25078941e250781bf5eaf725bf5ccfd6d33198fa649b08944a250a8544a25128544e030d84449fd127f42a25128544a2508891161112843f625107eb96251284449fb08893ea25108542225088942247127d3f58308893ea11238992a10fd7e92611234c90984c361b0d84c35af0284c36130584c16064884c36130d84b5e1b0986c8e131086c4e1b1389c262f137ec25f50d86c361b0d91c35fd0d86b5e1ad76bc3646d772c36468720f0784c1a24487ab39cc466d331921d6270784c4e1b0783c4e211389c26270783c1e0f1289c1e150889c26264473c2d9d0b23c2dcd0b6d42d990b6495f893de25128944a250b2342224fa8448e24fe8944a14f7893de2508893de1112843de5312894222508893e211238842225088942247127c42224f885b5e24f8843f5eec18448d1744a2512893de251286c2611128842247128844a46f78944a25238444a47088944a21238944a11128444a21127c48e11128444a1123893fa46e584449fd0891c49f10891c22468ba0f077d41e0f077d41e13098941a0f0a83c1e0f0786c1a0f0784c1a0d1222c4a7912674487d126d43599076495f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x20f2583c1e0f2583c1e0f0789449f51292c1e610783c1e4b0783c1e4b0892c3a0f07984960f0783c1def128744a252583cc24af383c1e1112894960f308944a252583baa10f792a378341e610784c4a0d079841e0d078341e0d0783c1e0d1273449d51275449b912084359b070f9298341a0d068341a0d069844a0d068341a0d308341a050792c1e0d068341a0f078341a0f079841e0f2575429cd0a6e429d50166c959269e0efe7c3aa0f3083cc20f107f4be0efe983ce0efe86c0a0efe893fa4b0783c1e0f1083c1dfd0d6a42624fe83bfa0f0783c1e25072744a0f0183c1e25077f44a47078941e25078941c409260f0783cc20f107f4be0f0786c1dfd12883f49f078241e0f079841e210783c3613128841e09079dc1e610783c4a0e4d894ee0f0a83cc20efe8940e0efe8941e251083c0e24fe8387d2041e0f0683c0a13077f41e13077f41e0f09893ea130781c1a130986c4e13097541a1ac98441a1b0d97c1a1b0686c36130d82c36130d84c34dcc1e0f079841c9d07839360f0789c3624fe83c0a0ef883cc20f0783be20f127c41e09079841df0f897c1e05077c44a05136a41e0f1289b5224fe7bb860f018944e24f883c0626d783c0524c1a09068241a09068341a03068342a0d0684c220d0480c1a09036441a090681c1a09096bc1a09068241a09068341a070683c1a0906834060d0683c1a0d0683c1a03078321c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x83c1e0f309841e0f077f41e0f3089c061b0781cc20f079841e0f0783c4a0e51893ea0f047d3220f077d41e0f1283bea0f049841e0f1283bea24fe7eb960f028941e24fe83c09f4c3893fa26334c912893de0d079841e251298c4a0f258941e25128944a252583c49fd128344a250b8944a25078341a25128344a1107893e225088941e250783c4a0f12893e2247e2250683c4a251283c4a0eea83b26132f83baa1309648ab83c960f3083c1e4b0783c1e0f12893ea250783cc20f3083c964aec83cc20f3083c96112594c4a4b0e83c1e0f077bc4a1d128941e0f078444a25079844a251283be225087bc951741e0f0783be20f078841e0f0d84c49fd078241dfcf883c1e0f0783bfa25077f41e08fe83c1df10783c4a0f0780bfa0f078941df1127f41e071283c49fd0781bf991127f41e028ba0f0783c1e0f078944a211283cc20f0783c1e4b0883c4a0f0783c22251283c222512839421cea873aa20dc69b35fa4f92ba8c641a0d068341a0d0483c960f069841a0d068341a0f07834c20d128341a0d0783c1e0f257349641258cc2a410369935925ea250783b4e64ea73371a6c975063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x20f0783c1ca90783c36131283c1e0f077d41e250783c1e250d6bc4a212589436250786c1e5f397bb39ef387bb75a9117c450c641a0d068340a0d068941a0d06834c20f068341e13077541ea3076741c7b076d41d950d049208341a0d04834260d06834120d068341a0d0783c1e0d078341ca7079bc1e33077541db50765434104ee0d068341a0d068341a0f069841a0d308341a0f069841e0f068341e0d0383c1a61078341e0d1286c95bd257549479256d3e992f7651a78941a0f068544a253c8344a25528341a0d1389421fb07834c225078944a0f1283c1e251297c1e250789c4a10f783c1e611389422470789421ef078941e250786c1e271389448a312893f92944a251292c4a47128944e1b0891c49fd127f3f624f789496251284449ef087bc4a21088944a4b127ec21f5127ec221d127d3f65f088942247127d42225087ec49f1088994a10fd91b9610fd4b7068341a0f07a8c1a0f079bc1a0d0783bea0f069841a270783c1e0f0683c1e25128941e0f127c41a251291c1e2707893e20d1283c1e0d07893ea0d0781c4e267e20d0d86c4e110886c361b508344a0f138c4260d1389cbe0d138944def07834c20d138944dfb0789c3626d789c4a0f0d89c4e24fa86c1e070d899cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x20f0d86c4e0d0d86c360c5783c4d95098941e0f1389c460f1383c4e25137ec1e0f0289c3626d789c4a26fd83c36271283c36271389c4a26fa89435f47760f0684c1e1257993a9d4e66ed25921d6270684d1627078344e611384c4e270689c1dfd0683c1e0d1389c2612ea75c2dd50b2b42dcd0b6ec2c2d0b6495f83c1df5068341e0e5483c1a0707834260f0783c1e0f0d83c1e0f0684c4a0d129044a7912674487d126ec342b07649718341e0e5484c1e25108341e0d0783c1a0f0683c1e0d0683c1a1307834220d122ac4aa5128cc4a4f0d0a14d83c1e0cca64b25d4cc6d3299218e0f1083c1e210784c1e2112884960f0783c1e13088941e0f078941ca91283c4a0f1283c4a0f239c48ea73197c8e4f1188bfa286560f0783c220f1083c1e2507844261b0984c220f0d88c36732f97c36710d6ec36230d8a117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x44e1306834261b138941a25098341a1b3086c1a0f0786c4a1b0781c1e1b137dc2dd5136f44dbd136744d9d0d6496883c1a0e5d9eb25d4de6f3399218e0d068316e0d0681c1a0d068141a25068341a0d068344a0d0783c1a0e5c83b7a0ece83b7a0ede83b2624ce2ad068316e0d068341a25068241a0d068341a0d1283c1a0d078341e0f078341e0cfe6f3fa7d19753f9bcfe64c8e325a20d062dc1a0d068341a0d1283c1a0d078341e0d028341a0f0683c1e0f0683c1a28fb7c339f12f7c451f1147bb38b441e0f0783c420f0786c26250783c1e210783c4a265a8941e090783c4a0efe8948e0f1283c4a0f1283bf5d6f7753f5ccfd6e8699afa649b083c1e0f078841e0f098444a0f0a83c1e0f078941e211283c1e0f1283c1e09108941e250789424b3237ac8dbcfd7548db41701c408469e25128949625238944a270d8448e24fe893fa15129b44a4b12894222455844da25108444a2525893f610fa893f61117893ea4aea8444a1123893ea1112843f624538444cb1087ebf4930891a5b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x449ef128544a25128942cc508893ea10f7893fa24f7893de24f7893de1101893de1104893de25128444a251092c21ef127c422250889421ef127c42224f8843de24f8843f610f746f0989c221306844261b07834260d098244e0f0683c1e0d09824260f0683435930d6f42dd50d20435b50d08c34365a20d068332992de64ba998da6506383cc2610783c1e4b0783cc20f3083c220f07984c20f0792c1e0f0783c9611048941e613083c1e0f0792c4a0f1292c3a69079841e0f088944a4b0798495e312891722525839862525843de4ac94c90783c1e0efe83c1e0efa9841e270783c0e61078397a0f0783c1e265d894960f3083c1e0f077d44a0f1292bf669079841e0f1389c4a4b079844a26fd83c09f51292c4dfa8721307834360f138341e0f0d8341a1b3086c4a0d0d894360f0383c36273d85baa26de89b7a266089b3a1ac92ad069841a0d069844a61068341a0d068341a25068341a0d068941e0d068941e0f072dc94bf259f42a5f0a8a466333b8a17a8341a0d308341a0d068941a0d068341a0f072f41e7b066741a5f068a4199d148a105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x8341a270689c2a0f1389c1a0f068344a27147dc2dcf0b9cc2e290b8a42d9f138a1058941e0d068941a0d1283c1e0d128344a150783c4a25078944a252583c49fd128944a0d0a83c1e0d128941e250891c1e25078941e24f88941e246689449fd12893e10544a471292c4a251289436130891c4a21128842a25368948e24fd8948e10fa8948e110e8948e25128444a112389512111288422250891c49fd088942247127f4221a658448e112346f0d83c261b0686c261306324360f0789c360f0d8944a4b0786bf8c70d6544a0f0d86c36250d91c1e1b0d8941e1b0d86c36250d7f44a1afe373078441a110989c260f0683c1a130489c1e0d0683c1a130484c1e0d0d64c35bd0b75434830d6d435950d651568341a0f07831927aea64b39b4ce648758341a8b1389c1e0d0689c1a610683c1e270789c26271386c4e270d81325f70b6742dd50b6742db50b6742d9257e0f0683c1e0c638a18a5f140e063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x41a0d06834120d068241a0d0d84c1a0d068341a0d078340a0d0683c1a07068341e0d07833ea28f88a3e87efa97bea29158a98c84422130984c22130885426110a89c22130884c221308854165b0986c261b0384c421b0984c2613046bd51aade293a9aeda6bb31aeca3610986c4a250983c1a1b0786bea0d0d83c1a0f0689c522914899ae272f89c52271489c548bc1a0d069841a0d068341a0d068341a0d308341a0f078341a0d078355a0cfb831aa0ceb8339e0cda8332992c92bf068341a0d069841a25068341a0d068141e4b078341a0d0683c1e0d0683c1a0f1385502152e854e6152280c7a29142e30783c1e0f0783c9625078941e0f0783c1e25128844a0f3083c1e25078941e27138941cd3107dc41d7108a4559efd8a494d06320d068341a0d068341a61078341a0d06834c20f2583c1a0d068341e4b078341a0f0689c4e14fb853d6152f854522acf7d450c641a0d068341a0d06834c2073383c1a0d068341a61068541a0f098341a0d069841e0d0d91c361b2586c09f6f575c09b50233c0aaad7aa1b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x83c1a61068341e0e7083c1a6106834360f0783c1e0f0786c1e0f0d8941a1b129e448e5129e44a79126d44d95076497183c1e0f073841e0f0984416251092c1e0f078841e251083c1e0f1286c4a0f1284c4a0f0984c8eb12338d4a4123a735e97106499583cc20e7283c2a0efe7d1c60f0a83cc20f3083bea110483bea0f0737c1e0f0783c2225127c41e070783c1e0efa8941e24fa7eb820f0283c1e11127ec49f5078144df4fa893ea0f02893ea10fd4c9077f41e0efe83c360efe893fa4b0783c1e0f12839c2250783c1e25078941e25078941e1b0d7ed0eaf3e7ed4dfb148ac69fd1432b068341a13077f41a0f06834360f0d86c361b0d89c56293d89bd6273989c52271586c508bc1e0d0683c1ce10683c1a0d0686c1e0f0686c1e24fa8341e0d07834361b1237c48db1297c4a29138a94483c1e0f077f41e0f0d84c1e08fe83c1e0f078941df51283c1e0f1283c4a0f038941e250789434dcfd8a3de28fd97bf629158abf99869e250a8942a250a893f6250a8942a270186bd61129893fa14688944a251284448db0889421fb127c44a25088944a2125843f624fa8444a1112843f624fa84448d9136a44cd7087ebf493087ea5b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 8 0x20d063b41a0d068341a0d128341a0d068340a25068341a0d068941e0d068941df51381408df4080b3a02ce80c8602ce7c450c641e0f0783c1e0f128441e090986c221312834261a7586bd4c4ce86ce21add86c5a1b1422f068341a0d0a8341a13068241a0d06834120d0684c220d068341a0f0681c1a0d078341e0cfe8a3f8d0fa673fa70fe6eb31986320f0783c1e0f0786c26250781c1e0f077d41e250783c1e250d83c2a611286c4a0f0d83c08db2e7bb39ef387bb75a8247c450c641a0d068341a0d06834121b098341a0d068341a0f068141a0d078342a0f0d81c1e0d07831b1cef8673e270f86d3e22ad40518c8341a6106834c20d0683418e90783c1a0d308341a0d0683c1e0d068341a610792c1e0d0683c1a2713853ee14eb853d614da6533df4c936106834360f0d7acf664c97ab6994c90eb06834368d0683c4e0f0d8344e98c939ba888da650a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_176 : wideChunk book at3 at4 0 176 8 0x10783c260d083db2592ea2336860c90eb078341a0f068341a0d0683c1e0d078241e1b06834360f128841a0f0683c0a130d894f2247a894822445890e2262e83b24c1c1e210783c1e0f0784c220f0a9841e0f078841e250783c1e250d8941e151284c4a0f0984c164758919e4aae691b69ae2d88324cac1a0d063b41a0d038341a0d068940e0d068341a0d068341a0d128341e0d06839ea0e728333a0cce834860cce83b24b8c1a0c768341a0d068244a0d068341a0d068344a0d048341a0d068941e0d068941e210982411fc797f1c6331981c86071988324cac1e0f0783c1e0f0d84c1e093083c1e0f078941cef1283bfa0f078941e0f0a9844a0f1283bfa250d3c3f687362fbf670fd1b8a636fe8a1b084c360d09834360f0686c1e1afe8341e0d07834361b138a98cbd133ac4e23138ac4e2b0d8a1298341a11068341cef073841ced072a41c6d0914099 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_184 : wideChunk book at3 at4 0 184 7 0x422130886c261309869d2267c8696a1a4c868e61a35157068341a0d308341a0d068941a0d069841a0d068344a4b078341a0d069841e4b068341a250783c1e05257dc29d50a25c2a9e34a43e1926c213098941a250983c1a1b0486c360f068341e1b108341a1b0383c1a26f53318626ea8992a26da89b2a260f2ad068341a0d0a8341a09068342225068341a0d068341e0d0a8341a11068541a0d078341e0d10a1c41bd1027be9d5106d0c636632110884c26130884c2215098443a3f0884c22130884c220b0986c36110a84c36130984c25af4332b78b0e66bb69aeca6b838c641a1b0784c1dea642b9ec90ca653243ac4e8b1383c2627138344e0f138344e0d078344e0f138841a0d078341a0c733542d9d0b2b42c8f0b6ec2c1b0b64968 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 191 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168)) (appendSafe (wideChunkSafe sound4 g3_176) (wideChunkSafe sound4 g3_184)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 191
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x2130986c361b0982c36130982c0e310986c261b0986c0a130d7f426090d898421b1389c261afe89c0a1b0d86b5e1b0d7f43606d7644361b0d7f43606d4678219c0266b5198d465b5192d46525b834060d068341a070681c1a0d0c8341a31138341203068341a030683be20d06834060d0683c1a0d038340604c38340e0d0183be217178341a0ef88341e0cca67bd99cf666bd82af6663d996ca64a6d834120d048341a0d0680c1a0d0a8341a13088340e0d04834120700834120ef8834120d0480c1a0d06834120ef88341a0d018341a0f068341a0f108341e0cfe67bf828fe03bd9a6fe663f996ca64a6d8104e05030940a070281bf607028083e05017c40deef881409f4c1813ea04fa813f5f4ca678059ae36638d96c464b8d9c60e03038140c230281c0a06106bc06070180c0602f807c0605027c03a0502813e204fa80c559e066738e2ce388b8e2b158a18383c1e0f0706c1e0e0c83c1e270d893fa0f037c30e0f0783c1e0f07893e20f127c41e090783be20f0283c4e050283c1e24f789c49fd07813e1871283c49fd0780b299ef9673e59af9663e596d6653d8169fff98efe79be814fa7f025f4fe04355faca7f321ecce7f01df4f17f3cdf4e37f31dfae27f301f4f6033e9ecf97b3f40af6653e9f4fd6fbe9fac17d30dfafa7eb1df4c07eb1df4c046decfa7c3c5f4047c3e806f87d009a8f760be986f666bd9a6f87d3d9ecf900bd9f2ca7b001f0f17c38dc7117c3c5f0e37cb35f0c47c3e1eee27c3dd82e2683e188f77b3dd82f8623ddc6f662a5a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x20904818d607041a40e08d782c0609038240e01046ac018703808ba03017c45e07037f385aef86bb2a3cc767071a6c76631d94c5649a7810ce05031940a070281bf60702808b6050181405eef88140a050261bea0502813f5f4d58040192c90dba9c6cc71b6988ca71b78cf42e1b13868c6270d89c3626d4868c2262f86b5e170d85c2e170b89c0617016a0ba16f8808b61b0189c4e270189c09a8c389be1a82c89c0a271389c06270289be2270289c0a270189bea27018ac5446ce6b0adad116b4555ac1e0f07838aa0f0714c1e0f1386c49fd0781be1870783c1e0f0783c4a0ef8893e20f0483c1df1078141e250289c0a0f078944da9127f41e04f861c4a0f127f41e03138140994ca7cb39f2197cb31f2da6b329ec285470d6c436051313c4e1a2689c3626d88689626c986b5626ca86b5e3ace86892270186c0a26d686b6226fa80b121afe6c31e26fd6b38a1afe81302271d11c4e3b137b475ed1d7cc35ed1311475951389c4df5137d3618f137eb61bf137d44da9136a44df5137d44dfb137d44db1136c44da8fd63c4db0fa6044db0fd63c4da8fd63c028ec4e17018988617131042e270b6b44c3f0b0f44da90b6a44da91d0ec75a70b89c763b0b7b475ecd60e475f2f60dc4ded1d65474350b80c2dacd688c2e030b6b42ded016242df0d671c2df2d60cc2df1016242e170b7c42df0d671c2deed67142df10b6a3598b0b6b42df10b7b42def0b7b42da90b6b42da8f771c2dacf605c2dacf771c2da8f962c418340e0218834120d038341206118340e06c88340e1a17834120d068340e0706834120d0681c3612d58341a03068341a0d0709c1a0d0681c1a0d0706c1a0d0683bfa0d07833ea36fa8e0299cfa023e998fa65b2992a8e150a824102304854142d0a8542a09048242a0b0e8642a090a8804a15048183207108239636e58d026320366b9596ca64983 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x44220fe21bfa20426bc1647107c441fd1091b8620fe7c0fdeed47bbe246d768c8dfcd77c36a44df90b7640df6d31594c76498cf87f3e9fc417d3f9a8407ebf9f0fe7c3e1eef81fbddf0f77d305fafa7bbe9fafa7bbea29148a451c4dd713762b1571c50c1436163e84c36130d18c361ad786c361ad783436070d898f60d09824361b0986c3626d484c36130d6ac2e0d06868d60f0619c1a1b06834360707868aa0d0683436070786bfa0d068341e0d131e44d94276744c43136644d94afa110884c246309844260b08854161f0982b5c770885422110984c26110982c221d0982c221d1f8442611098242215051a426210319422150986c260b0d81c34530881c2609098242621098235c74d76509a322069b5d94ad6110484412130284c0e13038443a090f84c0e110484c15af088442613098443a130884c1611051cc22130884c221303844261a3084c361b0884c26130584c2612d76535d94256707da6d76635d94d764a7f84c261b0d86c260b0d84c36050982c62130d84c36130d84b5e1afe84c121b1317c36270d89c35fd13814361b0d86b5e1afe86c0daec886c361afe86c0e130582b5192c96f079d4d466351b4d465351929fe170d86c7e16398c44e130b85c1a0d0b80c1e16f88342e0d0683c1a1b0b89b521b0b83436070b858e20f0b7c42e13178341a170183c2df1068341a0f066532a3ace8e8763a378eb323aca4a50984c2e110984426110d84c261ad584c1a1b0183426090786be20d098242617098341a130483c35f10685c1a0d078341a0d0980c1e13108341a0d0783435950d1b434491d69c35990d65252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x48e5b23703f5e4fd7abf5dd2396b5188d77ac5e552372cb5ea5791bf647179195a2f238bb8246557ebdda8f794c8dc3297148dc3177ec5dfb17703f583177eb05a8c56a1522ee07014e2ee04b7236fc8e5afd293f646d828c5e46e18b94246e57cb3a46de7eb8a46df8bb1246df8bc02472d7ebe656f995c8dc91727be599177ec5dfb176fbf58f177eb1e2edf7eb1e2ee08bb811bfcbf5eeee7e939eefd6b13652fd264a5c0fd60be5ccf9963e5f32b7c92e52fd95b31f24a7bbb9eee295b11eee294ca9eee3773c252f994bde52e07bb8e52f771ca5c4f924ca5c4e2244a5c096a0efe7c11e0f1083bfa0f107f1061ad783bfa24fe7eb060f1083c1e0efe7f41e0f1086b5213127ec1e0f077c41e0f128390e250783c1dfd1283bfa25078941dfd1283c4a0efd233f5b4da6f3f5bafd6d32996fa64aa392c96211020c164b26874964b25884420b0e87496192587494850e92c15fd2392c3a21286d4a1b4da6f49db8ca65b959260e11108444212fa84bfa12fe8443a212684c8e111084422130984c221d0982b5e130822c22130884c220b09844261a4084c361b0884c260b0984c2612d76535db4da6f375b8d76d35d94d764a5b83be20f0783c1dfd077f41e0f0c85916250783c41f10783c4a0ef88941df10783be225078941e0efe83be1f4c18948e1644893de0f108941df11283c4a0eda6d3e5b4f96ebe5b4f96d32996f664a6d83c420f1083c1e0f077c41e0f2584c22250783bfa0f10893de0f108944246e583c420f107c41e0f1283c42252383c1e0ef88941e25078941df11283c4a0f236d48e49236f3e5b9236d32996fe64a6d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x83c1e0f073341e0f0798494cb077f44e1b1283c0a0f0783c1e0ef883cc225077c44a0f0783c4a14f796c1df51289b5224f783c4a15077c44a0f127c41e26f880ba9d6f9753e5ccf96e3e432d666bd8509ffd9f4f878be8c8f87d18df0fa6b189eec17d30decea7b371f0fa7b3d9f2f630be592f6303e1e2f871b8e5ef878be1c6f9623e1c6f87c3ddf0e37bb05c4d07c311eef67bb05f0c47bb8dec284b5077f3e0bf078841dfcfe72c1dfd0d6bc1dfd127ec1e091087c1e0f077f3fa0f077f435a9098941e090783be20f078941cb11283c1e0f1283bfa250781c4a0f1283c4a0f037e979faf529379fa4e7eb6998cc7d32551c22210888425f5097f425fd08884264708874421f08844261309844260ad784c221c5c84426110984416130884c36130d86c22470984c26130984c15ae5d6bbd4a2de26b99aeda6bb31aec94b70a8540e150f8242a0b0a87c2a15048241215058740a150485442152d8240df50388411cac972bd5c2de26399cada66330c1c1df10783c1e0efe83bfa0f078597225078141e20f883be20f1283be2250783c1e25078941e03077f41df11291c2cb7127ec1e031096c4a0f1283c4a0f012bb9df2ce7cb99f25a7cb6998cc7b32536c1e21078841e0f0783be20f0784c2225078541e20fe70c1e21127bc1e211291c1e2107883e20f078844a0f108941e0f078941e25078544a0f1283c4a0f0491b9e465991b79f32c91b6998cc7f32536c4220fe2c3fa20d782c8e212d7c441fce18848e20f87c3dda8f7883b9eed791bf9aefe8015a5cdf6712dccdf6d31598c76498c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x1068341a0c7683418eb068341a07303a41a071386c1a0d068341a0d0680c1a0907834060d0680c1a030683be1f1077c44e05068341dfcf872c1a050789b520efe834060f0638bd5ecce7b3a9ec497b369ecca6b02d51c4a15128544a4b0a79449faf77ac4a15127ebde6f128544a150b9ac4deb087ecadc5127d429e3127544a4b128944a2508891ce10c9893fa10f7893da2525893ddef2f8949624f7843e224f7843de52e2893e24af18944a11127bc21fb2970449f1087bca4e5127c42225087ec49f1087bc49f1087bc48e30b6b42ce1087bbdcdf087bbf58309a24f98942a2525891ba25129b44a251d36c21fb127c421f3127d449f2f97544a4af93644a151285449f3127cc226b127cc21f32b64c49fcf96744a4b127cbe65f1292c49f3087b449f3087cc38cf127b3e5d5128942224f9843f656df893da10f7893e21112843f624f6843e624f6843e624f6843e624f6843e5fa6b843e5f2c980530984c26103984ce4a6a884c261309840e0925884c2610a981a66330854c24afe7f19a68e69a3a9d4ea96b71a6cd31b24c1c1a61069841a6106824c267069841a61077d425fd068341a0d048341a0d038141e13068341a0d068340cd1068341a0d0681c1dfd0d8341a0f0d83c35f4d37d4c9d4ea8139a04dc8134cc4c94b730984c26069984c2050392bea6130983c660f7984c2610a8130e4aec7c40a04fa7c3e9f12075bfd9cf2733ca40c4699859263225128944a63128942cd108894224b127f44a2512893de11127bc4a61258944a11127bc2253128449624fa8444a11128449624fa8444a1125893e1d4eb95baa56e695b71a6cd7cb25f2ea4a5069841a61069841a0d069841a0d068341e0f02834c260f3834c20d30834c20d02834c20d06834c20d06834c2253092c1a0d06833e20f2583c1a0d1283c1e0f2575c94cf2575429cd0a6e34d9af630276 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x10783c1e6107883f8f30783c360efe89441fa8183c120f0783cc20f1083c1e1b09894420f0483cee0f3083c1e25073dc4a77078541e61077f44a07077f44a0f128841e07127f41ceafd403f66f368cbf64e2001a9a83c1e0d07814260efe83c260efe83c1e13127d4260f0383426130d89c26127e83434f508834361a78834360d0d86c261b0586c261b0986c4cff137a9b59d1326c4dbb130fa2583be20f079841dfd0783cee0f07859fa250783c1e0ef883c4a0ef8893de0f0483cc20ef87d3060f3083be2250a859f60f049841e0f1283be224f783c4a0f1283c4a0eea75be5d4f9753e5ccf96e8759af664a91834c20d308341a0d069841a0d068341e0f02834c20d30834c260f1834c20d02834c225307bc1a0d06834c20d069844a61069841a0d06833e20f2583c1a0d1283c1e0f256e495d5253642a590a6e34da6f664a9183c1e0f30839f20f073dc1e0f1386c49fd078141df1079841e0f077c41e24f883c120f3083be1f07783c0a0ef88940a26d483c1e25136a449fcf770c1e031289c49f10780c4daf07809ce78f9673e496f96eb5838a8e0f0783c1e0f079dc1e0f0b3d449fd0781c1df1079841e0f0783be225077c41e0ef883c1e250783c12610783c4a0ef8893fa0f028941e24fe83c0a24fe83c0592c97cb25f2ea7cb31f2da65329ecc94ed068241a09068241a0d0680c1a0d0a8341a13088341203068240d91068241a070682425af068241a09068241a0d0681c1a0f068241a0d018341a0f068341a0f0680c1e0cfe7abf992fe673d9d4fe253fa741a0029af87f3e9fc797d3f9a8787ebf9f0fe7c3e1eef83bbddf0fa7d3ddf4c17eb9668fd7c3f5f4fd7c4be732f97b8a70e26ec4622e38a19d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x2613044cc26103984ce4730984c2613081c124730984c2073091cee150391bf9fcfe424d1bd349f465d52d6f46632c964983834c20d30834c20d04984ce0d30834c21afd834c20d068341a09068341a070286c1a0d064441a0d06834350d068341a0d0383c1a0d0686c360f0d7f3e916fa9eb39d5026f409bd02673259296e25128944a47128944e1b129842a25127bc4a250889421fb12843ea24f88944a11127ec22250892c4a60fd79c222508893ea10fd89409fac384449f50892c4d15296f4add5296f4a5bcce673f592fd6f27f984c11330984c26101443de61309840660f17bcc2613080cc1eef885405eef87c3e107147dbc99cf297bca28ce674522860e25127bc4a25238944a270d843f625087d44a6112893de25128444a24fe92c4a2508893de11128449625307ebce1112843f6250892c49f508893e2112589a1e52fb95b3a52de94b799cce7eb25face4ed077f41e610783c1e0f3b83c1e16868941e0f3083cc20efa83cc2250283be20f077c41e0f1283c49fd2583c1e25077c44a0f1283c4a0f018941e02de7dbe592f9753e5bcf96f3399cf664a528121605034240a070281bf5fd0280a0e05017c405f0f881409f5027d40986fa813ea04de7db39d4e36f38dbce364b899c60e0efe7c20a0f3083cc20f107f1e60efe983ce0efe86c0a0efe893fa4b0783c1e0f1083c1dfd0d6a42624fe83bfa0f0783c1e25073e44a0f0183c1e25077f44a47078941e25078941cecfd753f5ea6e673f49cfd6e88408fa64ac7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x4260efe8341e610783c1e11078841e0f09893fa1107824260d0884c361308494260d0686c260d09484251b0984c26130984c261a9486b24daea869461ada8689500c1e61079841e0f0783c420f0786c260ef883c1e0f0783bfa25077f41e093083c1df10783c4a0f127f41e030783c4a0efe893fa0f037f3222507893fa0f037f40224fe86a4dfac97eb79f2ea7e941fada65329fcc95470783c1e05079841e0f3b83c1e1692893e20f0783be20f078941e24fd83c060f3083be260f183cc20ef88940a169183c05f10783c4a0ef88941e2507893e20f1283c0592fb7cba9f2c97cb39f2da67339ecc9523077f41e610783be20f078841e0f0d84c4a0f079841e61077f3e983079844a05077f449fcfd83c1df10783c4a0f127f41dfd0783c4a0ef88941e25078941e071283c05fade7eb79f26c7eb79fade1201dfcc9523077c41e610783cee0f0783c1e1690893e20f0383be20f3083be20ef883be20ef8894060ef883c1e25077c449f1078141e0f1283c49f10780c4a0f127c41e03127c41e03148a3e51ef997be628230327683bfa0f0783be20f078841e0f0d84c49fd078241dfd077f41e0f077d41e25077f41e08fe83c1df10783c4a0f0783c4a0ef8893fa0f037f3222507893fa0f03893fa1a8e7eb25fade7c99dfa4f7eb6844057f1814d41a0d068241a07068341a0d0c8341a168d83406030680c1a09068341a0d0183c1a030681c1a050681c1a05077c41a0306834060d0683c1a0d0683c1a03078332592f66f3d992f6753d998f66d329949da0d30834c26089834c260f3834c20d02834c225307ebce0d30834c26106834c20d069841a03068941a0d069841a0d06834c224f783c1a0d06834c20f068341a250783c1d0b2546495bd0a67429bd0a6f3399cc964aa3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x1069841a6106984c1e7069841a15069841e4b069841a61308341a0d069841a0d3083c1a0d069841a0d068341e15078341a0d069841e4b078341a0f0683c3614f58537a14dc8539e14da6533dfcc94db30984c2613079cc1fb30984c137309842a03257f4c2610a8130e4b347d42a0525813e9a8eea04f1d6ee973ba44c48f325926320d30834c20d30983ce0d30834c260f3834c20d02834c20d308341a0d06834c20d069844a61258341a61068341a0d0783c1a0d06833fa0f2583c1a0d0783c1e1b0a64c29bd0a75c29cf0a6d3299efe64a7f984c26130984c215304dc9661309842a60f192a69f1309842a61257c42a6125983e12f147dbc9cef29cbca291567c522860e4b2592c9621259a43a4b0e92c964b1092c3a470e92a662125874961d256a3521cfa4c385f6f575b85b4ca67b8193347a9839fc36270d89c36270a86cc2270d6a44e1b1385a5e270b85c2a1afe89c2e170d89c4e270a6a4b626fa89c4da9136a44e270a89cc2271389c4e26fd6a325f6f575b59ced66d35992d667b519296e0f077c41a0f3083c1e0f3b83c1dfd0786c1e0f127f41a0f0383c1a0f0783c1e17078341e0f077c41a0d0783c1a0f0783c1e24f88341e0f0683c1a0f068925a24c9891ba2452893684e0a4a5078841e610783cee0f0784c1e21128841e15078841e610783c1e0f098444a21078541e77078841dfd078844a07078841e0f1283c4a21078644a0f128841e09128841e09234ac8d93367548db42604a76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x426610998436610d7d436610982bf9cb0d98426610d6bbe9530986c261b0986c25af0d84c3626a386c4e1b1389c261b0d86c35af0d6bc361b0d86c361ad786b5da8f564cf5eb326a3d5a8da6a329aec94ff07834c20d0683c1e0d3083c1df50683c1e850683419530783c1e0f078341e030783c1a0f0783bea0f07892a20f127d41a0f0383c1e24f88341e0d0ba0c4993127544993122bc49b4ca6525283bfa0f3083cc20ea783cc20f107f29a0f3083c0e1b0284b5e0f0783c1e0efe83c49fd078241e0ea283c1e2513893e20f0483c1e250d6bc49fd2370c1e071286c49fd0781c35af0d6bbf54a73903f4acfd6d35194a8e0d048241a09068241a0d068342a0d0684c220d01834120d0481b220d048341207008341212d7834120d018341a0d06834120f068241a0d018341a0f068341a0f068241e0cfe64bf992fe6f3d9d4fe2abf9b4ca652a383cc20f3083cc20efe7d2920f3083bea0f3083cc2270186a8e0f0783c1e0f078941d45127d41e030783c4a0efa893e9faa183c0a0f078941e24fa83c0a2507893ea0f0289b52269d8a451eea07bcbdef148ac554d44220fe7f3fa20d782c421ee57c441fd1091c41c323883f9f4f77d48df49f91bfa46fe91b5d3ce064b7dbc7275381b4ca653959867a130986c361b0982c36130d6bbf61afd84c16830986c261b0986bfa130486c25af0d89a761b1389be2130486c4e1b0d86bf9aee586c0e1b0d6bc35fd0d81c361ad464b25bc7075350a8d46d35192d46527f834c261068341a61068341a6107834c20d069841a0d068341e0f069841a613078c1a61069841a15064e41e4b077d41a0d06834c20f2583c1a0d078341e7f0a7dc29d70a64c29cf0a6d3299ec964a6d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0x41a0d06832c20d068444a1d068541a0d068341a11128341a0d0a8341a0d0784c1e11105ac414d10599ecd31021414685ea04b48140d670281c0a06fd81c0a02af8140605017ebe205028140986fa8140a04fd7d305a8c361a9680ce673119cc490b119cc7649a7834120d068241a13068241a0d068341a0d098441a0d068341e0cb08341a0f0683c19fcb27f29276897f1e5fc4118844bd41a0d068441a09068341a0d0884c36130986ac61aa3482221aae869e21a40868c082c1a0d06832c20d068341a1b098341a0d068340a0d068341e1ad78341a0f0d83c35449b7c2bdf0ac7c1ddf03f6a0b8b8fc3f9f4fe7d3f9a8ae7ebf95af87c3e1f0f77c2b1faf87d3e9eefa7d4b5e6fd7c3f5f4fd7c2ad40e747b39c53871374571671c50cec1df5305541e61079841dfcfa5241df53079c1e61138141df5127d4960f077c41e0f0783c4a0ea78941e0f077d41e0f1283bea24fa83bea0f078941df5127ec1e25078941e05136a44deef564b79eef57bbd5eeda65471f4c958f10883f9fca47f441af1072c8dcb34a1441fd1091c414d23883f9f4d77d3f621237f48dfcd76bb8286c99f4ddd4e06d32a34e56499e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x10783c1e613083c1e0efe83c1e611380c360f039841e0f3083c1e0f078941d6d127d41e08fa6441e0efa83c1e25077d41e093083c1e25077d449fcfd72c1e051283c49fd07813e987127f44d78f77aa5918f7753dcbcf7230f236fa64ae288441fcfe7f441af058843e6744883fa2123882d647107f3e9aefa7ec4177237f48dfd236bae9c1434ab7900e670368751b72b24cf426130d86c36130586c261ad781426130581ae6130d84c36130d84b5e1afe84c121b1358c36270d89c4df509814361b0d86b5e1afe6bb961b0386c361afe86c0e1ad76bb51ea94459fda6d42eb5194d46535d92a6a0d0684c1a12b954a48fcb72e114721d6270684c6227068344e091389c2627068341a270681c1a0d138444e12a84e42d230b5c42cfb0b2dc2c890b1c15f83be20f0783c1e0f3b83c1e16b7893fa0f0383c1e60f883c1e0ef883c4a0ef8893e1ef0783be20f078941e24fe92c1e0f1283be224fe7bb960f028941e24fe83c0616d783c0592c97cb25f2ea7c969f2da1b855ecc95590783c1e0ef883c1e210783c3613127f41e09077f3e20f0783c1e0efe8941dfd07823fa0f077c41e0f1283c1e02fe83c1e25077c449fd0781c4a0f127f41e06fe64449fd0780bf5eafd6f3e5d4fd2cbf648360a3f992ab20d068141a0d06832c20d068141a13098341a0d06834360d068342613075b41d4f075a41cf9072c41c870d1a95f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 1 0x41a0d068341a0d048341a1b098341a0506834120d0683c4d7d068340e0d0683c1a0d0683c1a0707833e954f85ebe904fa2fbe88e3e0c1b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 105 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 105
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0xfe63bf9e6fa24be9fc487d3f9b0477e919fcc87b115fc447d3c5fcf37d38dfcc77eb11fcc77d3d886fa7b3e5ecfd213d882fa7d3f5f4c77eb05f4c37ebe9fac77d301fac77d30192c916ba9f81e7e3681601521e24078bcc7ef179b107c3d79bc5da3c78bb588ed1d8e9e2f1773c5e0ec78bb988e271b8dc6396f3ed9cea74b79d2de6733992c933becfa7c3c5f4387c3e86ef87d3586cf760be986f61abd868f87d3d9ecf97b0cdf2327b0c5f0f17c38dc6307c3c5f0e37cb11f0e37c3e1eef871bdd82e2683e188f77b3dd82f8623ddc6f6178b9ea2d673d03af46e82800ad3b5e6f1798b1e2f3620add8c178bcddaed793b45429143c5e2ee78bc1d8ef71bb9daec71b8c4eea75ba9d4e9733a5b8d3668999267791cac112b05cac512381ca23110858ee46fb9040e072b05c6c571b89c2e87031dc0c170305841f73879bc1d7336db4cc662fd9267791cac10e305ca1b62869c0e50c86182e56fb902edf72305c61662b8dc4e170305a0e060b7d82da6d369bcdd6e36db4ca65afd9267765aed40ab51ae146a35da8c56b84da8126bb4422106a35db0d96a301b2c66283db0c762039aec66a3581ad46b3518ad66235818d562351a8d461b5186c56135182c56835186d461b5180d460b5180ca6502d9c0a69b4998d2652cfc66430c12c36402186c803b440c0561b2180c6638118cc36200d86c40131186c360b4186c1603299e01670019abf662fd96ca6499d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x42a150482176090a82c2a1f0a854120904854161d0c8541215108517e090382c0e210472999ca58240fc6e2c7286c28083070882422090981426070981c221d0487c26070882422110984c26110e84c2213056b992110984426110984416130d2e4261b0986c26130984c1613096b995ae57238f86c2b6b891ae1a6b84d2dc1a03068341a0d038340e0d068641a0d0b3241a09018341a0d018341e0d018341a03068341e0d0681c1a030261c1a070680c1dfd0b31c1a0d07834060f062b141ec457b0d5ec627b089ec190881936c1a09068241a0d06834060d068541a0d098441a07068241a09038041a09077c41a0906824060d068341a0907834120d0680c1a0d078341a0d07834060f067f13dfc617f111ec347f085fc180801536c1209033040e085f81c11af0580c12070481c0209038096e03017c35207037f35da2f86b9549cc72f0cc54c71031c2ec50798c80c0e05032ec0a070281b50b90181c06030180be2025b81409f10261c0a04f8813ea02532610c78e32d38c60e30b0340660ff9e6fe60be9dafa2cbe9e2fe72b04b0fa78bf9e6d46235cae567f3e9fcfa7f3f5fc557eb05fc547d3e0a6fa7c351f0f771bfa00fa7d3f5f4c17eb05c0527d30dfafa7eb05f4c36a315a85164b785cea7107dc4da653295a5027bc5e6f179bb9e64e76135e2ed263c5dac476bfd8ef178bb9e2f07612dc6ee78bb1e2e325325f6f575ba5cee96d3299ec96499c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 1 0x20d03809a20d048340e0d04819760d0381b220d0386b5e0d038341a0d0381c1a0d048341a070d6a4260d0680c1a0d068341e0c608341a07068341e0d038341a0f0681c1e0cfa33be8b249203e870fa12be8381504aa3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 17 := (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (wideChunkSafe sound2 g1_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 17
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0xc66430c20c36403d86c8628381a0c61b2180c663b1816c36202986c462b1186c360b0d84c16002410070301408bf01afc04010019d = true := by decide +kernel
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
    have chk : Matrix.binateClique (rootState 8 u).words [12297829382473034410,18374966859414961920,18446462603027742720,18446744069414584320] (rootState 8 u).bin = true := by
      change Matrix.binateClique roots [12297829382473034410,18374966859414961920,18446462603027742720,18446744069414584320] 8 = true
      decide +kernel
    exact Matrix.binateClique_sound chk ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  have drop := checked_chain_bound (r := 0) (xs := [32,40,56,60,62,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [32,40,56,60,62,63] := by decide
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
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
end PEqualNP.Outside.V_meta_127206__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_127206__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979534516444421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979534516444421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_127206__k13.witness, by simp [PEqualNP.Outside.V_meta_127206__k13.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_127206__k13.checkedFloor
