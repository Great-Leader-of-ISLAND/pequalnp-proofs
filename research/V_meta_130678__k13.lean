import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_130678__k13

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
def target : Nat := 6147477515578902536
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
    let code := s % 512
    let tail := s >>> 9
    if code < 175 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-175]?.getD 0) && wideEdges book next width ts tail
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
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0x2692084,0x375c70c,0x155c70c,0x3186090,0x37da690,0x334d268,0xf2ca68,0x70c184,0x3f7c70c,0x278f34c,0x27975d0,0x153,0x14b,0x30b,0xa7,0x143,0x10b,0x27,0x107,0x97,0x187,0xab,0x4b,0x47,0x53,0x57,0x207,0x163,0x35d1458,0x313,0x18b,0x113,0x2b,0x33,0x63,0x20b,0x338e690,0x9b,0x303,0x8b,0x213,0x283,0x323,0x123,0x223,0x193,0x12b,0x32da690,0x8f,0x17,0x87,0x318410c,0x2eb2884,0x70ca68,0x5b,0x147,0xb3,0x133,0x1b,0x1d5c70c,0x37,0x35d30e0,0x375c72c,0x72ca68,0xc7,0x293,0x28b,0x2f,0xa3,0x117,0x93,0x3f7cf2c,0x355c70c,0x334d258,0xf2c984,0x43,0x23,0x83,0x403,0xc3,0x67,0x13,0x3ffa690,0xb,0xf,0x10f,0x4f,0x37d8690,0x11b,0x2eb28e0,0x375c60c,0x243,0xe2ca68,0x127,0x70c268,0x26920e0,0x26928e0,0x1f,0x7,0x31d30e0,0x103,0x183,0x203,0x2692884,0x3186890,0x145860c,0x375860c,0x60c184,0x37da684,0x269020c,0x314d268,0x6b,0x114c70c,0x334c70c,0x375cf2c,0x27871e0,0xcb,0xd3,0x3b,0x73,0xe3,0x377cf2c,0x1258690,0x3758690,0xeb28e0,0x692084,0x3ffaeb0,0x30d2690,0x35d2690,0xeb0a68,0x27971d0,0x33da690,0x60c190,0x355860c,0x37da68c,0x330c690,0x69020c,0x310c290,0x114c60c,0x124c60c,0x314c70c,0x31d2690,0x1458690,0x314c60c]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0x3f3f00003f3f,0x3f3f3f3f3f3f,0x55550000ffff,0xaaaa0000aaaa,0xcccc0000cccc,0xcccccccccccc,0xeeee0000eeee,0xf0f00000f0f0,0xf0f0f0f0f0f0,0xfafa0000fafa,0xff000000ff00,0xffcc0000ffcc,0xfff00000fff0,0xffff00000000,0xffff0000aaaa,0xffff0000cccc,0xffff0000f0f0,0xffff0000ffff,0xffff00ffffff,0xffff0f0fffff,0xffff3333ffff,0xffff5555ffff,0xffffffffffff,0x5ffff0005ffff,0xfffff000fffff,0x33ffff0033ffff,0x50f0f00050f0f0,0x55ffff0055ffff,0x55ffff00ffffff,0x505ffff0505ffff,0xf0fffff0f0fffff,0x1111ffff1111ffff,0x15153f3f15153f3f,0x33333333ffffffff,0x3333ffff3333ffff,0x3f3f3f3f3f3f3f3f,0x4444cccc4444cccc,0x5050f0f05050f0f0,0x5500ff005500ff00,0x55550000ffff0000,0x55555555ffffffff,0x5555cccc5555cccc,0x5555ffff5555ffff,0x5555ffffcccccccc,0x5555ffffffffffff,0x5f5f5f5f5f5f5f5f,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa000000000000,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xaaaaaaaa88888888,0xaaaaeeee0000cccc,0xaaaafafaaaaafafa,0xaaaaffff0000ffff,0xaaaaffffaaaaffff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000,0xccccffffccccffff,0xeaeac0c0eaeac0c0,0xeeee0000eeee0000,0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0c0c0c0c0,0xf0f0fffff0f0ffff,0xfafa0000fafa0000,0xfafaf0f0fafaf0f0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00aa00ff00aa00,0xff00cc00ff00cc00,0xff00f000ff00f000,0xff00ff0000000000,0xff00ff00cc00cc00,0xff00ff00ff000000,0xff00ffaaff00ffaa,0xff00ffccff00ffcc,0xff00fff0ff00fff0,0xff00ffffff00ff00,0xff00ffffff00ffff,0xff880000ff880000,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffaa0000ff000000,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffaaffffffaaffff,0xffc00000ffc00000,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccffccffccffcc,0xfff00000ff000000,0xfff00000fff00000,0xfff0f0f0fff0f0f0,0xfff0ff00fff0ff00,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfff0fffffff0ffff,0xfffa0000fffa0000,0xfffaf0f0fffaf0f0,0xfffafffafffafffa,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff8888ffff8888,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffc0c0c0c0c0c0,0xffffc0c0ffffc0c0,0xffffcccccccccccc,0xffffccccffffcccc,0xfffff0f0f0f0f0f0,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffff0000cccc,0xffffffff0000ffff,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 34 16 #[0x77fe43fe6bfe6bde3bfe65fe31fe60fe60de3afe4bfe30fe4afe2ffe42fe12fd,0x50fe86fe45fe85fe3dfe84fe34fe83fe4cfe4cde80fe44fe7efe3cfe7bfe33fe,0x70fe87fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 131 24 #[0x5712fd5712dd3a12fd4b12fd3012fd4a12fd1208fd0008fd4712fd2f12fd4212fd1205fd0005fd3e12fd1204fd3912fd,0x8012fd4412fd7e12fd3c12fd7b12fd3312fd7712fd4312fd6b12fd6b12dd3b12fd6512fd3112fd6012fd6012dd120bfd,0x59de0040fe7012fd8712fd5012fd8612fd4512fd8512fd3d12fd8412fd3412fd8312fd120efd8212fd4c12fd4c12dd,0x79fe3a33fe0063de0024fd7030fe005ade002efd704afe4a3dfe844afe4a34fa0048fe4a33fa006fde4a3aee0075fe,0x67fe706bde876bde6b67de0067de7e6bce6b33de0064fe005cfe7060de605cde005cde6033de703afe843af63a34fe,0x4c3cde0023fd004ede3d33fe8433fe0032fe4c33de7b33fe5e33de005ede4933ee0049ee4133fe332bfd002bfd004dde,0x76fe005fde0029fd0071fe0068ee704cde684cce0068de0068ce005dde4c44de0069de001ffd7e70fe004fde703cbe,0x7017fd0017fd0052de007ffe0074fe007dfe006ade0073fe0022fd0072fe0072be0051de0046ee0035fa84707e84347e,0x7c70fe7a70f6007af6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 175 32 #[0x3408fd004c08dd006b08cd004a08ed006c12dd005912dd000007fd0081127d005412dd008405f5003405fd004c05dd003305fd005312dd006112dd003905fd,0x4c12dd843a12f53a3412fd007912bd006312dd005a12dd4a3d12fd844a12fd4a3412f9006f12dd00000afd4a3a12ed6b1208cd005512dd003712f9007008fd,0x7e7012bd004f12dd004e12dd4c33129d005e12dd004912ed004d12dd00000dfd006712dd7e6b12cd006b0ddd00000cfd005c12bd005c12dd605c129d005c129d,0x4612ed003512f9000010fd8434127d005f12dd000038fd00000ffd005612dd006812ed704c129d684c12cd006812dd006812cd005d12dd005712dd006912dd,0x6d9e704a3aee844a3ae64a3a34ea00794aee4a3a33ea004a24ed000058de000020fd007a12f5005212dd007412bd006a12dd000011fd007212bd005112dd,0x8424f5003424fd003324fd003017fd00702efd004a17fd004a22fd84704a7e844a347a004a29f900001efd4a3d33fa844a33fa004a32fa004a2bf900006dde,0x1cdd00602bdd000078fe003a17fd84703a76843a3476003a29fd008479f6007934fe000001fd843a33f6003a32fe00003ffe003a2bfd000062de007024fd,0x19fd006b17dd006b19dd0070679e006867ce006719dd000068ce0067339e006b2bdd00001afd00001cfd006017dd00601cdd006e5cce00006ece005c1cdd,0x5d33da00005cde005e2bdd00492bed003326ed00412bfd003325fd003d2bfd00842bfd004c2bdd007b2bfd002b27dd002b26ed000026ed002b25fd002b04f9,0x5bde0084297d000028fd000016fd004c17dd007068de007068ce000067de004c1fdd007e17fd00683cce004c23dd003322fd0084327e00002dfd006833ce,0x7c17fd007a17f5007009fd007006f500170e7d001709fd001706f5000006f5000013fd000066de000014fd000015fd007215bd0084177d000003fd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 83 40 #[0x844a34127900004a38f900006d129d844a3a12e54a3a3412e900794a12ad00704c089d00006808cd00006708cd004a3408e9008434057500000036fd00006805cd00005d05dd004c33059d00005c129d,0x844a24e5004a3424e9004a3324e900005b129d000084387d007068129d007068128d006833128d005d33129900006e12cd006e5c128d00006812cd843a34127500003a38fd00847912b500793412bd,0x4a2df9004a3d2bf900844a2bf900000018dd00006d189d004a3a17ed84704a3a66844a3a3462004a3a29e90084794ae600794a34ea00004a01ed844a3a33e2004a3a32ea004a3a2be900704a24ed,0x8479347600007929fd00008401f500003401fd00843a327600003a2dfd00000021fd00843a2bf50084702475008434247500843324f500003224fd00844a177d00844a297900004a28f900844a327a,0x6817cd00006823cd0000842d7d0000001cdd0000682bcd00005d2bd90000002afd000067179d00006819cd00006e1ccd00005c1bcd00001c1bcd00000002fd00843a177500843a297500003a28fd,0x1ddd000084287d00006817dd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 36 48 #[0x844a3a2be10084704a246500844a34246100844a3324e100004a3224e90000843a38750084793412350000007938bd0000844a3879844a3a34126100004a3a38e90084794a12a500794a3412a900007068088d00006833058d00005d330599,0x843401750000002901fc0000843a2d750000843224750000002d24fc0000844a28790000844a2d7900844a3a176500844a3a296100004a3a28e90084794a34620000794a29e90000844a01e500004a3401e900844a3a326200004a3a2de9,0x2c7d0000843a28750000847929750000007928bd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 18 48 #[0x2801bc0000003a2c750000842d24740000004a2c7900844a3a28610084794a29610000794a28a900844a34016100004a2901e800844a3a2d6100844a32246100004a2d24e800008479383500844a3a386184794a3412210000794a38a9,0x84792835000084290174]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 8 40 #[0x8428013400002c247484794a2821844a290160004a2801a8004a3a2c61844a2d246084794a3821]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 := widePageBank dict 4 2 40 #[0x844a280120004a2c2460]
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
theorem g7_0 : wideChunk book at7 at8 0 0 8 0x801001801801801001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 8 := (wideChunkSafe sound8 g7_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 8
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x10060320080b801801001001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0x70180c80c02f00406400a803a04019406032003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 2 0x281c0670200c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 18 := (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8)) (wideChunkSafe sound7 g6_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 18
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x10028880616fa7d0081b4000170030000a8144623027dc462300814082d7dbe9f4fc7d3f2231188c442cc01f6fb7e3edf91188848 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0xd007f4fa7d3e9f8fa02bedf4fa7d3e9f41d2803a0401980805c0602b0000b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0xfa7d3e9f4fc7d02816fa7d3ea01020e960901b39040067d3a05036a0481c0b400480380d8cc2e3b19028181b60200c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x101001b00781c0bf0181a05a83406681006d804c0300d001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 4 0x3ee00fa7dbedf40e06445f6fb0c510580e88282005e20907817 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 36 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (wideChunkSafe sound6 g5_32))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 36
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x11181c46231188c46231180446231188b02230263382231188c45c10260359d71188c0205007db589dfe402010288c0201007e4002cfdbedf6fb7dbee01117dbedf6fb7e3f1f621a00fb8044600e088c0201118040a23007040205118140a2302804006c4099f028140a050274bea050067c09c0cf75c0a05026040a06fa00c0a04e081c0a051389c01ad0263402050067be9a05ebee00fb7dc09f6e9813ed9f1188bedf400804462700814098d138140200fb748fbfb7d3e9f91300bedf400813e99efb7d44df51388c462311179028140a0502813ee05008140a04c581bca05027dc01c1027040e05028040200c581402050067c09f6fb68156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x2231188c2df902033f1f8070b50203c0a05028140a01028140a04058140043c0a05028140a04fb814019f027040a04c581bca05027dc01c1027040e05028040200c57047a04e08040a00cf81301f6d07db40cacc204067d444090b7d3e9f416b444070b7e3f00a0e600e271388c4df6fc8144e27137e3f226206050288c0a23027dc4623028100a0111814020502145020140a050281409f7028033e04e08140e050381409f6f381409810381409f7007ac0205006b409810062beda0d67597a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x1008040200fa7dbeda1007dc0201007abee00fb8044e00fb80341f6f5803edf4fa00401f6e0701328133e05038140a05027dc0a00cf8138204c58140e04c58133df6d18038205027dc0200d68138201028033e04c07db41f6d031902814098b0281c0a04fb814020502813ee01006b40a04c081315f6d18038204e081c02050062c09f6fb681568133e05038140a05027dc0a00cf8138204c58140e04c58140df6d18138205027dc0200d68138201028033e04c08033df6d03191104cc1f8067e0281fd40011008881605118104c8140a05028140a04098140a23028140a050202408514c45f7118100e05020404c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x7d3e9f4fa7d3f01d117e40df4fc06be818fb7d3e9f4fa7d0bcfa7e03626fc05be9f8fc7e3f1f8fc8040843602e271389c4e271389c0205130cf028140a0502813ee05008140a04c581bca05027dc01c1027040e05028040200c581402050067c0a00fb29bf6fb7dbedf6fb803edf4fa7dbedf60a03c09f6fb143028140a011188c46051181c0a230388c0a23037dc4623118040a05028140201028000a0502253028140a04cf7dc0a00c78138204c68140e0503813a607107db4600e0813820702813ee01000140a01028033e05007d97afb7dbf1f4fa7dbe9a2fb81be9f7137dbe9f6f57d301f70368bc9f4f37dbe9f6fa703f206fc00bedf4c77d301f4c060179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x1f4fc0bbf1f9027e0502cfc7e3f1f7027e086ac7e7813024ee5d3b08959984807129d4e42811261289c4623137d446271389c4e0100898838c66370b8ec64180f08918d42e25197102c20113e331389bf2051389c4df7028986788839f40b7d02d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x33028040a05028040a05008140021028040e222563311025028140a050207c441fc099f0281c0a0502813ee05008140a070262c0e05038140df6d18040e00cf74c0a050080401c102704020500813edf6d03070267c0a07028140a04fb814019f027040a070262c0e0b0281c0a06fb68c01c10281402010062b823d0270402050067c0980fb683eda06c204187e3f1f80b632a980623b2a072c0227d3e9f4fa0a845f4fa7d3f2320685bf23afc8cbf01afc0b8bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0x205028140a05008144439118140a000e81408487e3f1f8fc7e44df81c7d3f1f8fc7e3f1f80d7e3ee04fc167c810320511053c7d409f60b8140a01028886c2fc4605027d862220dbf1f8fc7e3f226fc7d3e834fc7e3f1f91181bee04fc7e05c5e40835028140a0502814020416814083ac6330b5a4666d340c844 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x159e87c131d94cdc4211218040222208105205020f0578140a0502814083f028140a231188c0a050209c08517e05028004a0502814003c15a32a98476701c9b874227601008104205028140a221b0bf118140a2302814460502814019f1188c4e050288c0a2302888c688c081f028102d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x204cf8140a0502813ee050067c09c102813160702813eda3028033dd302813ee01006b38201028033e04c07db41f6d02f5028140a0502813ee050067c09c10262c0a04c5813ee01038033dd302813ee01006b38201028033e04c07db41f6c02e31188c46231188c46230288c46071188c46070274c0a231188c45c10260359d71188c0223007db589dc46231188c46231188c0a231170446231170445c0c08133e011188c0a22fb88c0a22c07dbe9ea4ca230281446051181446050281446231381446050288c02002f605028140a05008140a05028140a0418804a8487e3f1f8fc7e44df821113f1f8fc7e3f1f8177e3f20502167140041008105a05028884e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x40a050381c0a05028133df7028033dd30262c0a04c5813ee050067ba605027dc0200d68138201028033d80eb81301f6d07db40cac099f028140a05027dc0a00cf81382050281409d3037db46050067ba605027dc0200d68138201028033d810067c09805ebedf6fb7dbedf4237dc01f6fa7dbedf41d0cc4604fb81bedf631605028140a05027dc0a01028140e050281c09f70081c019ee98140a01008038204e08040a01027dbed80536010080401f4fb7dc01f6d08038200c7803eda2fb7dc01c0e07db419f13803ee00d67db1d80eb80381f7007d33e00c07db3d9e65605028140a05027dc0200e98140a050267c0a00d080401d2e981409ad0081401d2cf89c0a00e0813ee0453600fb88bee231180445f6fb813e99f117e40a230288c0a222f6050281c0a05028133df7028033dd3028131605027dc0201027040a050080401c10270402050060409f6d07d95f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 3 0x40a05028140a04fb81402050281c0a0503813ee050067ba605028040200e081382010280409f6fb60144fb7dbedf6fb7dc01f4fb7dbe8441a813ee0423e23118140a05028140a04cf8140a05028140a010288c0a05008040a00d688c09810288b1a23008013b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 83 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (wideChunkSafe sound5 g4_80)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 83
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x8133e05038140a050281409f7028033e04e08133d9ef28140e05038140e05038140df6d181382050267c0a05008133e00cf813819ec88140a01008035a04e08040a00cf8130200cf7db4129409d2e072c0a04e981409d3027dba6050274ba605028140a04fb02c0a00e9813a604e98140a04fb8140a070381409d300813a6010274c01f90062c0a00fb3dff4fb7d01605027d401f4d07d44622fa813ee22fa7d40204fa67bee00fa6844e010289c020100813e99efb7dbee00cf7dbe80865204cf8140a05028140a04e97d40a00cf813819ec88140a04c08140df40181409c103814098abf01c0a05007d80a04e067b2205028045600bf8138601028033df4d0415f4fb7d409f5007d341f4fa00c5622fa813e9f6fa7d3ea01027d33df7007d3422b00813e99f158040204fb7dbe9f4f32f30267c0a07028140a0502813ee050067c09c10267b3de50281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb682528133e05038140a050281409f7028033e04e08133d9e008140e05038140e05037db4600e0814099f028140a050080401ad0270402050067c0980fb683eda07bfe9f6fa813ea00fa683ea23117d3f1f9027dc45f500813e99efa7dc01f4d08040a2b158040204fb7d943 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x22702813ee00fb88c45f7028044622fb603ee01027db59f7007db4200fb0340204fb6b402010289be9f6fb7db41f70067bedf6f533d0204c0a05028140a05027dc0a00cf8138205038140e05027db6a05026340e05025fafc11028140200ce813057eef8140a01006740205005fc0981006b3eda0bf6420a81c0e070381c0d81037ac0e060781c0e06c0702fd7adf81c0d810391bd5c0f56b3d5b523241008040201008044df8fb03401f7008033a010081c01f6fc7db3a010062b82010081b3a46fb803ee00ce7dc019d13803ee01138a44df6e97db38e5c099f0281c0a05028140a04fb814019f02704099ecf5c40a07026b40dbf0281c0a06fb68c09c102813ee04cf8140a010080359c1238138201028033e04c0802fdf6d04270267c0a07028140a0502813ee050067c09c10267c0d730281c0a070281c0a070281beda3007040a04cf8140a010267c019f027033d91028140201006b409c100814019f02603eda0fb682528133e05028140a0502813ee050067c09c10267c0de5028140a07028140df70270409c103814097f028140204bf8033e04e067b2205028040200d681385f5028033e04c08033df6d04810267c0a07028140a0502813ee050067c09c10267c0de50281c0a070281c0a070281beda30267c0a04cf8140a010267c019f027033ddf028140201006b409c100814019f02604019efb68252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x80446040f8040a011170446011188c0222e088c4600fb85c0201008040205006b40a010205c0200fb0340a270280402000e3190267c0a070267c0a050281409f7028033e04e08133d9e0d8140e05038135a06df8140e05037db4600e08133e050067c09c0cf6440a050080401ace091c09c100814019f02603eda0fb682528140a05028140a05027dc0200cf8138204cf81bca05028140e05027db3e04e0813820702812fe050280401a10067c09c0cf6440a050080401ad0270bee050067c09810067beda0cf64249b588c08180b8abf22b1160c462b1188c4623158a82a2b1585c462b158ac4e27158a40a2b1389c4e01138ac522b1589c562862e22e088b82231188c46231188b8223037dc4622e0702e222e088b8222e088b1a22c0803599cdf88c46231170445c11181b82471188c09d31181bee010267c4580fb7d3390e4099f0281c0a05028140a04fb814019f02704099ecf7940a070281c0a070281c0a06fb68c09c1028133e0502804099f0067c09c0cf6440a050080401ad0270402050067c09810067beda094a04cf8140e05028140a05027dc0a00cf8138204cf81bca05038140e04e08140e05037db4604e0814097f028140204bf8033e04e067b2205028040200d68130601028033e04c08033df6d04a5028140a05118140813118140a05118140a05028140a050262bee01118131a230281c0a051181382010288c0a01027017a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x204cf8140e05028140a05027dc0a00cf8138204c58140e04c58140df6d181382050262afc29028140200d0813819ec88140a0100802fe04e08040a00cf8130200cf7db410e40a23028140a050288c0a053088c0a04138144604c681446071188c462302810456b118140a050288c098c0c81446050062c4604fc34f37dc4622105ac09f7028982e05028040205137dc08242c204cf8140e05028140a0502088420500814097f037940a070281c0a070281c0a07156d40a07006b3a605025fc0a0500812fe01025fc0a05008a82a00d68140205006b40a011545d0267c0a07028140a0502813ee050067c09c10267b3d710281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604017efb682528133e05038140a050281409f7028033e04e08133dc0eb8140e05038140e05038140df6d181382050267c0a04fb8133e00cf813819ec88140a01008035a04e08040a00cf8130200bf7db4129446051188c46230b8144e05028144627138144c4cc0223008040a0100804096b0207bf2230288c46230b813f2050288831f8fc7e0fc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x8133e04cf8140a050281409f7028033e04e08131604d65fb0a04c58133df6d1812fe050262afc2902813ee00d0813819ec88140a0100802fdc0078138201028033e04c0802fdf6d04810281409ad0281c0a0502813ee05006b40981025fb3c290281409f702802fdc12381359acc28140e04d681359f6f38138205027dc09ad006b4098cd65ec0205006b409c3005fbed8e90204cf8140a05028140a04fb814019f02704099f0281c0a04d681b7e05027db4605027040e05027dc099f028140201006b382470270402050067c0981006b3eda080604cf8140a05028140a04fb814019f02704099f0281c0a05028140df6d181409c103814099f028140204cf8033e04e067b2205028040200d68138201028033e04c08033df6d045d0267c0a070267c099f028140a04fb81402050267c0de50267c0de50281c09ad0382c0a070281beda30070409c1038131604cf8131604cf7db1e04cf8031e04e067b2205028040200d681402050067c09f6fb6829a8133e04cf8140a050281409f7028033e04e08131604bf8131604cf7db4600d0814098abf0b40a04fb8034204e067b2205028040200bf8138201028033e04c07db41f6d04390267c099f0267c0a07028140a04fb8140205025fc099f0262c099f0063c09c0cf75c0a07026b40e0b0281c0a06fb68c01c1027040e05028040200c581402050067c09f6fb6822ecf67afd9ec567b459ec767b157e156fcc58acf68b41d6cf75bc97ebf673399d2367b398ec791b15a2d193155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x205028140223028133e0502813ee050280446230288c4605025fbee231188c0a04d68140a010281408a24099f0281c0a05028140a04fb814019f02704099f037940a070262c0a070262c0a06fb68c09c102813157e148140a0100684019f027033d91028140201005fc09c100814019f02604019efb682648133e05038140a050281409f7028033e04e08133e06f28140e05038140e04c58140df6d18138205025fc0a0500812fe00cf813819ec88140a01008035a04e08040a00cf8130200cf7db41297dbedf6fb7e3e9f4fb7d345f7037d3edf6fb79b6830fa7d3e9f6d06885df4e07db3da2007db41a3157dbe9f6ce7d301f70368bc9f4da7dbe9f6fa703f206fc00bedf4c77d301f4c0602488133e05038140a050281409f7028033e04e08133d9e008140e05038140e05038140df6d180382050267c0a04fb8133e00cf813819ec88140a01008035a04e08040a00cf81301f6d07db41294099f0281c0a05028140a04fb814019f02704099f037940a070262c0a070281c099efb68c01c1028133e0502804099f0067c09c0cf6440a04fb804017f0270402050067c0980fb683eda094a04cf8140e05028140a05027dc0a00cf8138204cf81bca04e08131605038131605037db4604e0814097f028140200d08033e04e067b2205028040200bf8138201028033e04c08033df6d04a50267c0a05028140a05027dc0a00cf8138204cf8140e050281c0a04fb68c0a04e081c0a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb6822e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x204c58140e05028131604cf81409f7028031604c08135a05038131607058133e06f28135a05037dbce04e08131604cf81409f700802fe04c08131604c58031e04c5803158f1e813198aef8040a00c58131a00c57db1d5640a04cf8140a050267bee050063c09c10281c099f026340a070281c09d303883eda30070409c103814098a1a0cc0a05008034204e067c0a05008040013028040a00cf81401f68ba04c58140e05028131604cf81409f7028031604c08135a05038135a05037dbce04e081409f700802fe04c08131604c58031e00c7813198aef8040a00c58131a00c57db1d0e408350281c0a050262c099f02813ee05005fc098d0267afd710281c098abf82c097f036fc097f0281bedb5027040a04fb8033a00bf813859ec8812fe04c58033a00c7802fd9c08813858aef8040a00bf8138600bf7dbd55ae78659ef262b3d8acf68b3d8eb067bad8ab85fb7d8ab967bc9a21867bad7ecf6d3399c0867bbd8ec56380d8aff63acda3263170068401c1008040200fa7dbeda1007db4200e98033da0008038200c780381f6d17db01f6d06885e00e0804019cfb803eda10074b3d9115803ee00fb67401d2fb803e8050067beda0fb68341ca99204cf8140e05028140a05027dc0a00cf8138204cf67bca05038140e05038140df6d181382050267c0a05008133e05028040200d68138201028033e04c08033df6d04150267c0a07028140a0502813ee050067c09c10267b3d710281c0a07026b40dbf0281c0a06fb68c09c1028133e05027dc099f0067c09c0cf6440a050080401ace091c09c100814019f02604017efb68276 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x204cf8140e05028140a05027dc0a00cf8138204cf81bca05038140e05038140e05037db4604c0814099f028140204cf8033e04e067b2205028040200d68138201028033e04c08033df6d04a50267c0a07028140a0502813ee050067c09c10267c0de50281c0a070281c0a070281beda3026040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb682528133d9ef28140e05028140a05027dc0a00cf813819ec88133e06f28140e05038140e05038140df6d18138204e081c0a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb68291fa88be9f4fa813e9f6fa88b1a231188c45f711603f222fa7e4adf4fa7d3e9f4fb7d3cc260f89bee01007d3e80afa7d3e9f4fa7d06cd34099f0281c0a05028140a04fb814019f02704099ecf0e40a070281c0a070281c0a06fb68c09c1028133e05027dc099f0067c09c0cf6440a050080401ad0270402050067c0981005fbeda094a00d0804020100803e9f61b7db4200e07dc0200d08040200fb7dbeda0d17db46010080341f7007db3e00e068321f7006804a00fb6b401c0fb80039f4cf80301f7007db41f6d045d028140e05028140a05027dc0a00cf8138204cf8140a050281c09f70270409c103814099f028140204cf8033e04e067b2205028040200d68138201028033e04c08033df6d044b0267c0a07028140a0502813ee050067c09c10267b3de50281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb68252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x8133e05028140a0502813ee050067c09c10267c0de50281409c1028140df70281c019ee9814099f028140204cf8033e04e08140a01008035a04e07d40a00cf8130200cf7db011740a050274c0a07028140a04fb81401d30281c09d30281c09d30281409f702803a60503813a607108140e0503812fdf6f381382050274c0204e9803a6050374bca0113803160503803a5f6c74b70267c0a07028140a0502813ee050067c09c10267c0de50281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb682528133e05038133e05028140a04fb8140204e08133e06f28140e05038140e05038140df6d18038204e081c0a04cf8140a010267c0204e067b2205028040200d681402050067c0a00fb4810267c0a07028140a0502813ee050067c09c10267b01710281c0a070281c0a070281beda3027040a04cf81409f70267c019f027033d91028140201006b409c100814019f02604017efb682528140a07028140a0502813ee050067c09c10267c0de5028140a070281c09f70270409c103814099f028140204cf8033e04e067b2205028040200d68138201028033e04c08033df6d04810267c0a07028140a0502813ee050067c09c10267c0de50281c0a070281c0a070274c0e20fb68c09c1027040e050267c0a05008133e00cf813819ec88140a01008035a04e08040a00cf6039604c08033df6d05230267c0a07028140a0502813ee050067c09c10267c0de50281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033d91028140201006b409c100814019f02604019efb68252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x381c0c670301c0d07030180c860381a0e9633198ac562b1a3cb615c3646b28f2c64caf22d1114bea26225b2d455125838840b00ebf4fa7d3e853117e40df4fc143e84c237d3e9f4fc583f1660c5abf23afc583f03efc58116fa7e0a1f8fc12889f8fc7e3f2273305c2e271289c6626e28987a26271c1309627137e44e01137dc02271389cc96d1512454151589455bd158fc56403c231144e271389c4e271b8d4561715894563315714543b15108c381f9137e44e06fc89bf03f130f3f226fc89c51f9157e44df9150ebf22afc5f44e271489c4e27138a44e291389c4e07138a452271389bd5ad137ac4ced446231188c46231188c02231188c4623008144622c0633ae231181409d31188c0a050288b3d6ccf5cb3dd8d65933dd4d05798c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x1f8fc7e3f1f8fa7d0c1f8fc7e3f223037e3f051138c83e17135a44e33139b44e6913191168140a050281409c1028144df83280359d3026b40a0502814098b007e400630281409ad028135a0102803d605136040a00d66b44c4f028035a0513811dd8140a05028140a05027dc0a00cf8138204cf81bca05028135a0702813ee01038033dd3028133e0502804099f0067b1e3d027040a04fb80401ace08138201028033e04c07db3df6c04811a85ad232d38c4d45c12205028140a043011c66370b5a465a73416887c205028140a04228140a05008d40217005a402330069c663100178d58140a05028140a0502170b60119814097f0281409c102812fe011580359d302812fe05025fc0205006740a2b02802fd7f1510c0a00d6674160515811dd88b8222e088c46231188c46011188b0222c660445811170401a1026044622c0633ae231180409d31188c0a050288b3d6ccf06b3c58bf5933d62d0579dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x81316050262c0a04c581319f8c5814018af5810de05028140a07027e0da050074c0a04c58140a04358140204c0814098b008131600c781401f81f803a5d2fc8120188bf2263681409f5155f4022634813edf91389c0205136b3ee26d18044623138987a010289b59f5028040205136b3ee04fb89bd5f6fb8033df702601dd888d469027d4022b02813ee2b158ac0205156b3ee2ad18044623158a87601028ab59f50280409f7027dc559cfb7dc019f1581384cf44623008040a01028044601028040a01008040a00cf8040a01008040a010280445c3027dbee01006b40200cf2bf028140a05118140a05118140a05028140a04c57dc02050067c4604c68140a050067c46050281402051180444afc4623028033e04338040205008140a0111804020502814019f0080402050281401f6d081409c02a8040200fb6740a271170c0a010080358dcc0a04fc8044e271589c0a04fc9ac01f9028144d9f1389c0205028144e00cf81409c1137dc02270289c4e01002bf02888c2231114ca96a335a4aa6cf75807e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x7f0080446231112c4622b31e04168b258ac07c25a05028140a0502814087a3c814019f02704097f028140e050281c0a2b028131a0702812fe0502804097f0067c09c0bf6440a05008a89200cf8138201028035a04c0802fe2ad045ddc44471188ac166b58eac86b1c1c072ee01008888a23118140a22b65aad164e21a2bc7427e231188c46231188c46231188b82231188c45c11189c462300814096d025ac09690259408730258c555e53600387d40161118abee2b1188c4e05157dc022ad08ac0a2ad688c0201158a88605156b44605117dc5600cf81455ad1180302050233d1170446231188c46231180446231188c4600d088c4622c0633ae231181409d31188c0a050288b3d6ccf5c33d68bf5933dd4d05799e8140a2302810de050067c4605028144605028140a05028131468fc814019f118131a0502814019f1188c4441028140a050088995 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0xcf67afd9ec567b459ec767b15bebf62b7d9ed1684418f1e72afd7ece6733888cf643398ec762b45a2ff29900804020100803e9f6fb803eda10070401a10080401f6fb7dc01d2e07db419f0080341f7007db41a2b38ac01f7005fbedacc082c01c0fb803e99f00603eda0d04031188c46231188c46231188c46231181c02051188c46231189c096d0221c096b025a4096502714555e51223118140a04428140a04cf8140a05118140a05028140a050267c0a051181408550288c0a00d688c0201028035a2302602ce26656231188c462311888ee2311888a6052a814c20442814760538810dd61371d5f8fc7e3f1f83f1dbf1f8fc7e3f1f8287e3f2272a09cc2271d89ce2263689cde264121b007e44c82fa8044da11188c4e05137d8f8811189bee01136844e05136b446010089c4c4f0289b5a23118144dad117dc4e00cf813ed9f118030205023bb1188c46231188c46223f88c46231188c444d0258c0a5f021ec0823028ec0a5cf78e10e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x100804020100803e9f6fb803eda10070401a0d05c40201007abedf6fb80305c0fb6833df5007dc01a0fb6834649007045600fb802fdf6d66048e00e07dc01f4cf80301f6bf5fa2e8133e05028140a0502813ee050067c09c10267c0a07028140a05037db46050067ba6050267c099f02804099f0067c09c0cf8140a01008035a04e08040a00cf8130200cf813011740a050267c099f028140a04fb814019f02704099f0267c0e05038140a07027dc02070067ba604c58133e04c58133df6c78133e00cf63c09c0cf8140a010080359c1058138201028033e04c07db3df6c04ff028140e07028140a05028133df7028033dd30267c0a05028140e04fb804019ee9814099f02814019f027040a050080401ad0270402050067b019102603eda0fb6820a8140a04cf8133e050281409f7028033e04e08133e04cf81c0a07028140e04fb8038200cf74c097f0267c098b0267c019ec78140a010080359c1058138201028033e04c07db41f6d04811188c46231160445c11188c0223116344622c688c02050388c46010288b0222c08034204cf814458ab6628557ede629198b1f63abcd3f03818ce060381a0e06032180c070341d2c67031d8acf604796c1698c8dbd1e8fc995e45a05028133e04cf8140a05027dc0a00cf8138204c5814098b027dc01d30067b1e3d0262c098abf234098b0267beda3006840a0500804017ee022c09c100814019f02603eda0fb68237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x204cf814099f0267c0a0502813ee050067c09c10267c099f0381409ad0381409f6d1814019ee98131604cf8131604cf8031e04cf8033d8f027033e05028040200d670409c100814019f02603eda0fb6827f8140a07038140a0502814099efb814019ee98133d9e488140a04d68140e04fb814019ee981409f70267c019f027040a050080401ace082c09c100814019ec06440980fb683eda08de04cf814099f0267c0a0502813ee050067c09c10267c099f0381409ad036fc0a04fb68c0a00cf74c098b0267beda30267c019ec78140a010080359c1238138201028033e04c07db41f6d04a51188b82231188c45c10088c4622e088c458cc088c4607006840a23116044623008144623028140a22cf5b33c90cf86acd64cf58b415e6c222c088c46231160445c11188c0223116338223118031e231188c02051160445c10068409d30288b156cc55c2fd64c523b1562c7579a78133e050267c099f028140a04fb814019f027040a04d65fc0a04fb68c0a00cf63c7a04c5813157e478131604cf7db4600d08140a0100802fdc0078138201028033e04c07db41f6d0481c0e06038180e06838180c060381a0e0633818ec567b023cb60a2e246b28f2c64caf21b008040200fa7dbee00fb68402010063bedf6fb803a5c0fb80381a0eb89c01f7006b3ee00c6703ee00fb7d3456cd186b6964b058b455ed15c1c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x1f70068401f70068401f70068401f6fb68401f6fb6844600e07dbedf6fa7dc45f6e07dc0223117dc09f6fb813e99f111c0b6051181c4604fb74c4605023cb00804020100803e9f6fb803eda100704018f007db45f6fb80381c0fb6833e010063b3896fb7dbee00e968129f6cf68c7a00e08ac01f7005fbed7ec064401c0fb803e99f00603ed9ecf493f700803ee22fb803420115803ee00fb7d125f6fb7d44622fb813edf7027d33e23158144607118144605022abf6fb7dbedf8fa7d3edf4d17db3df4fb7dbedf4fa7d3ed9ecf7d3458efa68bee2afb7d3ed9cfa79b19fefb67be9f6d07d3edf8c77db15f4fb7d31d8efa7db40fbc46231188c46231188c45811181c0a231160446231188c45c0e088b018d027dc46231188b0222c0633fe230381445811188c09d31181c56230267b3df4fb671f881c0e070381c0d810374c0e06c881c0e06c0703a57f0381b02070574c0e46c081bd606f57ac14997dbea04fa803e9a0fa88bee00fa7e3edf6fa7d401f8c7813ee011580409d3028ac0222fa88c0df4fa7dc00aac0a05028140a0502813ee0100814099f028140a05027db3da1027038205025fc0a050063c02010267c0a050067c02010260bea0500811b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x205028140a05027dc0200e98140a050267c0a00d08040a04d68040a270280409d3007db416cd00bb415ece592c162d02518388c46231188c4623118044622c088c4581118040a071188b018ceb88c46010274c4623028140a22cf5b33c00cf262fd64cf58b415e69e01008040201007d3edf7007db4200e0803420100803edf6fb803a5c0fb6833e0100683ee00fb80341f6d068c7a2b007dc017efb6b3020b00703ee00fa67c0180fb683410e40201008040200fa7dbee00fb68401c1006840201007dbedf70074b81f6d067c0200d07dc01f700683ed9ed18f401c115803ee00bf7db3981057dc01f4cf80301f6d06821c88c46231188c46231188b0223038144622c088c4623117038204fb88c46231160445811181b020b0288b02231188b8223038ac45f4fb673eda0ce641ddfa803edf5117d401f6fb88c45f5027d40200fa813f18b118ac022b0288c0e22fb803e9f4cf7dbea22fb6040a0459fedf5027d401f4d07d445f7007dbedf4fa80409f4cf7dc022b00813e99f15804460111603e9f7007d3e980557edf6fa7e2c222fa7dbee23117d409f4fb803ea04fc62c45f5001740a230388c0a22fb80409f4cf88c01810281167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x4099f028140a050281409f7028033e04e081409ad0381409f6d1814019ee9814098abf8f40a05008034200cf63c7a04e08140a0100802fdc100814019f02603eda1026021c8140a23118140a05028133e0502813ee05028035a05028140a050281409ad0281446010288c0a22c688c020057e22c088c46231188c458111703ee231188c45c1037db46231188c458111633ee010288c099f11603156cc55cafd64c5713149cd1579a78133e05028140a0502813ee050067c09c1028140a04e981beda3028033dd302813157e4e81409d3008034200cf8138205028040200bf8138201028033d810067c098084fedf6fa813e99efa7e3ea05027dbedf4fa80409f4cf7dc026b00813e99efa8040204fa7d3edf6fb8033df50260167fb7dbedf6fb803edf6fb1d8c1f7027dbea54fa95be9692a94be9eefa963e89a3ee01008040201007d3ec9afb803eda0d1803420100803edf6fb803eda0d180401a0fb803ee00d07db3da31e8038075007dc005efb6b3020b00703ee00fa67b019100603eda0d045d008040200fa7dbee00fb68401c10063c01f6d17dc01c0e089c01f7006b3eda10063341d6fb803ed9efa603456cd10c36964b058b455ed1259c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x11188c46231188c46230088c45811188b02230088c4622c0633ae231180409d31188c0a050288b3d6ccf0e33ca4bf5933d62d05799efb79bedf6f37dc4de6fb7d3cdf6e07d3cd7cfb79bedf4fc7d3ed8efa7dbe8a2fb7d3ede6fa7dbe9f6f37d3f9f71320bee27131944df6fa603e9f4cf7d3e99ecf4010068402010080401f4fb28bee00fb68401c1006840201007dbedf6d18040200d07dc01f700683ed9ed18f401c040803ee00317db3e00e17dc01f6cf7d301f6cf8038109c0a05038140a050281409f7028033e04e08133e05028140a07027dc02070067ba6050267c0a05008133e00cf8138205028040200d68138201028033e04c07db3df6d0427028140e07028140e0502814099efb814019ee981316050262c09f7028033dd30281314a04f8140a0100684019f027040a0500804017f0270402050067b019102603eda0fb6822e88c46231188c4622e088c46231188c4623116044622c088c4622c08040a051188c0a05025b408350228409690259c0963005799588b81c11188c4622e08044622c088c4581118044622c088b0222c088c0dc1108034204e988c460102814459eb6678659e4f59ac99eb1682bce1445c11188c46231188c46011188c458cc088c4600d088c4622c0633ae231180409d31188c0a050288b3d6ccf5c33d68bf5933d62d0579b0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x70381c0e06038180e0683a620e06438180c6603819ee96038190c0703219ee070b85eae167b0098c0a05038133e05028140a04fb814019f02704099f0281c0a07028140e04fb814019ee9814099f028140204cf8033e04e067c0a050080401ad0270402050067c0980fb683eda08ba231188c46231188c46011188c46231180446231160319d71188c0204e988c460502814459eb667ae19eb45fac99eb1682bcc640a05038140a050281409f7028033e04e08133e06f28140a05038140e04fb8138200cf74c0a04cf8140a010267c019f027040a050080401ad0270402050067c0980fb683eda08ba04cf8140e05028140a05027dc0a00cf8138204cf81bca05038140e05038140e04e981beda302604019ee9814099f028140204cf8033e04e067b2205028040200d68138201028033d8102604019efb6827f8133e05038140a050281409f7028033e04e08133e06f28140e05038140e0503813a607107db4604c0814099f028140204cf8033e04e067b2205028040200d68138201028033d80e58130200cf7db413b4099f0281c099f028133e04fa67c0a00cf63c099f028140a0503813a5f5028033dd3028133e0502804099f00814088502800ce01028040a00cf6844204fa953e900c099f028140a050281409f7008033e04e08133e05028140a04fb63c0a04e067c0a04bf8140a01025fc019f027033d910281402010067c09c2fb814019f02604019efb6821c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 7 0x8140a23118140a05028140a050281409f70081401ad028140a050281409ad0281446010288c098d0288b1a23008017181409d3028140dd3028140a04fb81401d2d0813a6050274c0a05027dc0a00e96032204e98140a04fb81401d2e981409d300813a600e98140e01138031605037dbd5f6c74390281446050288c0a230281446050288c0a07028140a04c57dc0223026344605038140a23027040205118140204e02e31170382231188c46231180409d31170446231188c4604cf81445c1117044581116344581117040a06e97944622e088c45c10288c46230088c0a2275204e98140a050274c0a05027db81a10281b82050274c0a0502813a6010280409d3028140a0500814020502813ed8d008040a06fa7d402046e6050288c0201008040a01118140201008144600e0804020500814019efb81446070088bd60500813edf7007dc019e5c6231160302231188c46231188b018cfb8034222c088c46231188c099ec581316011188b0223116044581117040a231188c45eb11703ee230267c458102889ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 175 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 175
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x4099f0281c0a050267c099f028140a04fb814019f02704099f038240a070262b16090262c097f03824098b0267beda302704098b0267b3c17028133e0502804099f0067c09c0cf61c098b0267c01af0267c0a050080401a4e066c02050067c098100693eda0caa00c78038201008040201007d31e00fb63c019efb63c019f0063b81910070401c10060401c100633e9fcfb633ed8ec0644019ec65c40200d780401f7006bbed8f0067b1c14fb63c019ec76240200fb7dbedaf00693ed9d00693f18ac57db1e00c57d345f4d17db1d8ec47db1d8eb06e50262c0a07028140a050262c099f02813ee050062c09810262c0e0b0281c0a0702704098ad6844099f0379409930281bede7027040a04d28131604cf8140a010263c018b02603157b02694099f028140201005fc09930062b1c1302633157afc62b1600c58131a00c57db1dabc018f0074c0201008040200d07e401f6c78033df6c78033d8e088031d8eb8803a600e98035e00c674c1e00c77e2d600c78033d8ef2804018f00803ee00c77db1e00cf63b35f6c78033d8e0780401f6fd7db3a00cf7db5e00d27dc0200c563311f6c77e001f6c77e345a2e7ad59ecf67b159ec5678180acf63b119ec866c199e0467b15a4c566b3de40367b3d90f262b3d9ac567b1d9ecd63b119ec266add7ecf673559ccd5fb0d8ec563b11aae74370262c0a07028140a050262c099f02813ee050062c09810262c0e0b0281c0a0702694098ad682409ad0267c0de4fb79c098d028131604c58133e0502804098b0062c0980c55ec09a50267c0a0500804017f02603eda30262c02050062b19890062bed8ec6200c78031e01008040201007d3edf6c78033df6c78033e00c763ae200c78035e00d7803d600c77d31dfcb58031e00cf63bae01006bc0200fb7db45f6c78033d8f017db1e00cf6380a01007dbedf6d780349f6d780349f5007db1e00c57db1e00c57d3458edc655f6d17db45f6fb7dbedf8fa7d345f6cf7d3edf4d17db41f6d1603fdf6c07dbcdf6c07d3f9f4c67d345fcb57d3f9f6cf603adf6fb68be9f6fa63bed9ed100be9f6d17d345f6d068b9dfafb7d35df6cf7d3edaefa6dbeda0fc63bed8afa7dbf000fb63be9a2c76e332 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x8133e05038133e04cf8133e04cf8140a05027dc0a00cf8138204cf67bca04cf67ae204cf81bca05038140e05038140df6d18138204d28133e04c58133e00c78133e04c58133e04c58133e00c78133e00cf63b1205028040200bf8138201028033e04c08033df6d06799f0d67c399ecf62b3d8acf68b3d8eb767c059e1f5c2e18b04694118b0467bc9a30d67bada4cf05b159ec767805a4cf6bb5daecd67b0d8ec563b358abd63c05a2e7413025ac0a070281409d302814083d0262c099e1d81401a50270c09a5038240a070281c0a070281c0a070262c0e09026934838fd5ac0993028134a05028131604cf6906e0102694017f0260b49870267ba600fd0a4017f0260c0205005fc0983006bbf58f005fb5d9b0264b156100693f5aae1204cf8140e05028133e04cf8140a05027dc0a00cf8138204cf81bca05038133e07048133e06f28140e05038140e05037db6e04e08133e04cf81409a5028140204d28033e04e067b0a00d78133e00cf63b3604e067b0a04cf74c0201005fc098300814019f02604019efb67357802d600e080402010080401f5007db1e00cf7db5e00d68035d810c8038200e08030200e080381f50a80301f6c76032200d2603d201006bc0200fa8035df6c78033dae1a7db5e00bf6bb3601007db41a0fb67401a4fb803edaf0062bed9d005fbedaefa6d3ed9cd766bedaec76e369802d600e08040200cf8033e01000c861f617803edaf006b401aee07a401c10067b5d6b0067b81e50064c01aee07a3ed92fd64bedaedb85c01c10067c019ed70b40200d77dc01f7006bbed9d005fb5d9afd62c019efb6bb1c2b005fb3d84fd0a401f6d0683edaedb064017efb803f5ab00693edaefb6735d9af0e00b5803a601008040201007d401f6d780359f6c78033e00d76bae200e980381d3078035e00e9803a5f50a8035e00d26bc1201007035c2700803ee00d77db5e00bf6bb35f6c78033dae1280401f6fb6dc01a4e066bee00fb674017efb6bc018afb6bbe9b6fb6bbe9a2d708b5783597ed65fb597ed607b599cc46b321a40e6b2fd9ad2822fdacdb69349cd045fafd9acd06afd7ed75fb359cc45fb099ab75fafd9cd7063397ece66afd7ace66b6dcecd84a21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x4099f0281c099f0267c099f0267c0a0502813ee050067c09c10267b3d710267c0de50267c0e090267c0de50281c097f038240a070281beda302704098b0267beda30267c019ec714409c0cf614099ec58131604cf8035e04cf8033d8ecd813819ec28140a0100802fdc0cd8138201028033e04c080349f6d07879eee67c3d9ecf6933d8acf68b3d8eb067acd9e275c2e19ef262c11a426822e58b0467bc9a2ee693ad8acf68b3c2cc712b3d840b58349a4d76bb5d9a1306b3d86d76931d9ac55eb5d66d173a5a8131605038131605028140a050262c099efa814018b02604098b0382c0a070281c0a070281c0a070262c0e0b0267c0de4fa7f40981028131604cf67c0204c58031604c062af605028131604d2803ee00bf8130201028031604c68031e04c7803158ec4813198abd80315f4d16c10267c0a070267c099f028140a0502813ee050067c09c10267b3d730267c0de50267c0de50281c0a070281c0a070281beda30270409a50267c018f0267c019ec712409c0cf6140a04cf8133d9f008133e00cf813819ec28140a0100802fe04e08040a00cf8130200cf7db41abc018f007040201008040200fa803ed8f0067bed8f0067c018ee064401810064c01c10070401c0fa7f40180fb63b01910067b01d7008035e01007db3d8efb63c019ec773c0200fa7dbed8f00693edaf0067bee00fb63c018afb63c018afb63be9a2fb63b1d88fb63b1dced3a04cf8140e04cf8133e04cf8133e050281409f7028033e04e08133d9e238133e06f28133dc0eb8133e06f28140e05038140e05037db4600e08134a04cf8131604cf8033d8eb3813819ec28134a04cf8131604cf7db3d8f0067b1dcf027033d85028140201005fc09c100814019f02603eda0fb6839fcf7233de4cf67b499ec567b459ec75833d90cf1108440cf7931608d28231608cf79345c8d075b499e1662b3d8eb367b0802b069349aed76bb359ec36bb1d8ecd62af5a2b368b9d1b4018f0074c0201008040200fa803ed8f0067bed8f0067c018ee972c018f007ac01d3007ac01d2fa7f4019f0067b1de5008031e01007dc018f0067b1d8900803edf6fb6bc019efb63c019efb803ed8f0062bed8f0062bed8efa68bed8efa68af4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x204cf8133e04cf8140e05028140a05027dc0a00cf8138204c58133e04c58133df6d18133e00cf63b1204cf67bca05038140e05038140df6d181382050267c0a05008133e00cf813819ec88140a01008035a04e08040a00cf8130200cf7db417a4098b0281c0a0502814098b0267c0a04fb814018b02604098ac55c40a07025fb4a090281c0a06fb79c09a5028131604c58133d8a308140a010262c018b026031587028140201005fb819b02604098b0267c018f006840980cf61c02050062c098d00693ed8ecaa04cf8133e042f8140e05028140a05027dc0a00d28131a04d2678ba04cf8134a04cf7db6e04cf80349aecd8134a07048140e04bf6941204d281349f6db8138205025fb484d028140204d28035a04e16939a050280401af0069409c2bf734020500694099300693edead1604c58140e05028140a05028131604cf7d40a00c58130204c562ae605038140e04d28133d8af27d3fa04c5814098b02814098b0267c0204c58031604c062b0e05028131604d2803ee00bf813020102803158ccd8131a00c78131604c662af600c57d3458c4099f0267c099f0281c0a05028140a04e97d40a00cf8138204cf678b604cf8134a04cf7d34604cf8033d8ecd8133e06f28140e05038134a04cf62bc9f4b581302050267c0a05008133e00cf813819ec88140a00fd8035a04e08040a00cf813019ec88033df4f3667f6d17db45f6fb7dbedf8fa7d3edf4d17db3df4d17db41f6d1688b1f6d17dbcdf6db7d3f9f4b57db3da2eb7dbeda2fa7dbe9f6d17d31df6cf688adf4d17db41a2b77ebedf4fb6bbe98efb6934454fa6dbeda0fa7dbe98efc62bf006fb63be9a2c759be9a2fa68b45ced1204cf8133e04cf8133e05028140a05027dc0200cf8138204cf678a604cf8134a04cf8131604cf8033d8eb38133dc0eb8138204d28138204c581301f6cf68bae05026940a05008034200cf813819ee58140a01008034a04c97dc0a00cf8130200cf7db419ee56550262c0a07028140a050262c099f02813ee050062c09810262c0e0b0281c0a070281c098b0382c099f038240a070281bede702704099ec58140a0102694018b026031587028140201005fc09810262c099f0063c01a10062b1d8902633158700814018b02634018afb63b4e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x8131605038140a05028133d9efc814018b02604098b0382c0a070281c0a070281c0a070262c0e0b0267c0de4fc5ac098d028131605028131604cf804098b0062c0980c55ec0a050262c099f000cc017f0260402050062c098d0063c098b0062b1d8902633157b0062bf17cd5e04cf67906050367bca04cf6790204cf8133da43f8133df4cf688fa04cf8033d8e3d813819ec88133d9eb58140e05028140a04cf67be879028033e04e067b2204cf81bca05038140e05038140e04e981c41f4b581302050267c0a05008133e00cf813819ec88107a05000c401ad0270402050067b400d02604019efa79be7fb68bed80fb7dbedf6fc7d0f1f6cf67be9a2fb683eda2c07fbed80fb79bed80fa7f3e98cfa7f3ed80fa68bf96afb67b4570fb7db45f4fb7d3eda2fa63bed9ed11dbe9a2fb68345ce1d7dbe9f6177d31df6d27d03df6d07d31df6fa63bf18afc02bed8efa68be9a2fa68b1d60fa68b4474e0e04cf67ad6050367bca04cf8133e04d28133e04c58133e00cf638e604e067b2204cf8140e05028140a05027db3d9f0067c09c10267c0de50281c0a070281c0a070281beda3007040a04cf8140a010267c019f027033d91028140201006b409c100814019f02603eda0fb683578031d8eb58031e01008040201007d40200cf63b1200c763ae200c7803d600d7803d600c77d3fa00c78033d8ef2804018f00803ee00c77db1e00cf63addf6c78033d8e3880401f6fb7db5e00cf7db1e00cf7dc01f6c780315f6c780315f6c77d345f6c77d345954099ecf5ac099f0267c09a50267c098b0267beda30267c099f0281b3de5028140a05028133df7028033d8ec48133e06f28140e05038140e05038140df6d18133e050267c0a05008133e00cf813819f018140a01008035a04e08040a00cf8130200cf7db4190c099f0281c099f0267c099f0267c0a0502813ee050067c09c10267b3de50262c0a070262c0a06fb68c09c10262c099f0262c099f0063c099f0067b1d89027033d6f0262c09acd21bc098b0267c018f0068409c0cf6140a050080401a50270402050067c09810067beda0d3b3c6ccf7933d9ec567b159ed167b1d60cf6431570d28231572cf7934458cf75b15a4351a0cd8acf63b4064cf5b8c56ed267b5daed70733d86c762b1c08c55eb1d66d173a1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x381c0e070385c0c070341c0e02438180c660381a0e970b8190c07033dc0c870b85acd667b8588b60539188ec66ac988ea73abcca445811188c46231188b0222e088c46011188b01c0eb88c4622c188c46070088b82231160445811170446230288b0222c088b8623118140a22c088b0200d088b01f51162ad98b0862ad1a4b26291d8ab163abd48c099ecf7940a05028140a04cf7dc0a00cf63ac204e08133d9e368133e04c5810be04c58133df6d18133e04cf8133e04c58134a04c5813a59e467db4600d0813819ec8814099f028140204cf8033e04e067ade05028040200108138201028033e04c08033df6d06670267b3c8b0267c09a50267c098b0267beda30267c019ec7584099ecf7940a05028140a04fb814019f027033d910267c0de50281c0a070281c0a070281beda30267c0a04cf8140a010267c019f027033d6f028140201006b409c100814019f02604019efb6832a8133e05038133d9f028140a04fb814019f02704099f037940a070267c0de50267c0e110281c0a070281c0a06fb68c09c1028133e04c58140204cf8033e04e067b0a04c58133e04c58133e00c78133e00cf63b1204e067c0605028040200bf8138201028033e04c08033df6d06c10267b3c890281b3de50262c099f0262c099efb68c099f0067b1d61027033d910267c0a070267b3e050281409f7028033e04e08133e06f28140e05038140e05038140df6d181382050267c0a05008133e00cf813819ec88140a01008035a04e08040a00cf8130200cf7db41abc098b0281c0a050267b3e05027dc0a00c58130204c581c1605038140e05038131607058133e06b98140e05037dbce04e081409a50262c099ec521c0a05008134a00c5813018ac3813a60500804017f0260c098b0267c018f00684018ac76240980cf59c02050062c098d00693ed8edca04cf67ad6050367bca04cf8133e04c58133df6d18133e00cf6390a04e067b2204cf8140e05028133d9f02813ee050067c09c10267c0de50281c0a070281c0a070281beda3027040a04cf8140a010267c019f027033ddf028140201006b409c100814019f02604017efb68357 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x11188bf2011389c4622fc803f0a91188c4d81138040a271188c4e22c081445c11389c09f7028040a2ab60cad62ab48aac22ad38aac62a598aac0e5fe409ad027e409ad027e409ad1181381f9026b409f9006b408b11189b8222fc803f226577e44622fa7d14e23117e381f8fc7e445c1117e3f09b008144d6113598616b135a44d611369c4def135826c8140a050281409c1028144df8578135a05028140a04c5803f200528140a04d681409ad008140204d689b0205132640a00e98140226ce5985e16ce5a33a32ce69c6630ce2b22588c46231188b8222e088c4623118044622e0703ae231188b85811188c0204c088b8222e070322231170446230288b8222c088b01c2c888b0222e08034204e988c460102814459eb667ad59eb467955a4b267ac5a0af559028140a05028140a045429c00a502812fe05028138205025fc022b02812fe05025fc020500812fe2b028a92a050074c097f008ac6e34d785b5d68d78cb5da7198c35ca287381c0e061381c2e060381a0e070141d64f703018cbd60381a0e960321c0e170b59acd670b116c167231160cd8bb1162e78b18b9cfc89bf227037e44df84d89bf2264c7e44e28fc8abf226fc89c549715253f227138a44e271389c5227138a44e270389c4e26e989acd6c145ab5624d558355c4d524b556088e22e088b82231188c46231188c46011188b81c0c888b8222e188b8222c088b8200d088b8222e088c4623116044600c088c4622c188c46051160c4623028140a22cf5b33d60cf5c33d68d25933d62d057a7f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x88b8222e088c46231188c4623113419e231160b81911170445c31163445c311704559d1170445831188b022311704462b1188c45831188c0a22c188c46051525c0a22b35b348ccd20e34968d25934962b057a9180195f500324462afb8ac4623157dc022ad08ac0a231570c0201158a92a05118ab8605117dc5600cf813ed9f118a98d66b67ead5fab47eac9fae27e975faaf7e9890570381c0e070b8180e068381c061703018cc07034182e17032180e067b8190e170b59accf70b116c1b7731168cd59311d4e757994c0d65fb597edf6b2fdac5f2f3599cc46b3217ecd6b2fdacbf6b175a4d758359ccbf5fb357ebf672fd9ace6237160bf612fd7ec36fb39aa4967311a8ce5fb399acd6ab717ebd459028140a05118140a05118140a05028140a04c57dc02050067c4604c68140a05118138205028144600b6802d6005c802d200b2802c5f6af8016ce5f0381c0e06038180e068381c0e5703018cc07034182e17032180e06838190e170359acd6603116c1a7731168cd5931162e757994b6d65fb597ed65fb59b4d667311acc869371acbf692fdacdb6935db8d6732fd7ecd5fafdb4bf66b3988dc582fd84bf5fb399cd46a3399adc672fd9ccd5faf5b4dc61a118140a230270444b1028144623028040a050288c09c102813a605028131601137e3fa05002940a231181382050288c449d02814016d005ac00b5005a401610069ac1630058225 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x88c4622e088b8222e088b82231188c46011188b8222e070445811188b0223008140e22e07032222e07032222c088b19c2ff88b0222e08034204e988b0222e088b0222e08033e22e088c460502814459eb66788d9e7567ac1a4b267ac5a0af5e91170382231188c46231170402231170446231188b02230081445c11170445811163445811181b81e50068409d31188b82231188c460502814459eb667b919e7467ac166b267ac5a0e34931188c45c11170445c11170446231188c0223117038222c088c45811180409d31160c45c11160445c111604458ce17fc45811170401a10274c4623028140a22cf5b33c42cf5833ce6d25933d62d071a76e070381c0c170301c0d070301dec1603bdc0d074c4180c1393bce2c070341d2e560b057ebf5fb3d66b611080e06f59ac960b1582bcd340201008040200fa7dbee00fb68401c1006840201007dbee00e97040200d07dc022b007dc017efb67c01c2d0643ee00fb67be980d15b345c8d15836d64b058b45c6d13721c88c462311889ae231188b82231188c46231188c46231188b1a231160446226d323f2231188c45c11188c449d02814096d025ac08d9025a409650271408c0b057a0188b1a23116344622c688b81f8c688c44d71188c46230388c45c1117e1aa231163446231188c44d06588c4622c688c458d0288b1a04fc26c09f8d658359661e5ab5a3ad659358beb08e249803f2266a7d40226d088c4626fb3399223137dc0226d089c0a231370c02011389932051189b86050288c4dc2fb89c019f027db3e230070c55661d5ac55691559455c5152f455611534a49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x222e088c45c11170445c11170446231188c02231170445c0e088c45c2c688c4600d088c45c0e064445c0e064445811163385ff1160445c10068409d31160445c11160445c10267c45c11188c0a050288b3d6ccf5c33cfecf5834964cf58b415ebf622e070446231188c4622e08044622e0701f2231188b8622c088c02231170445c11160445c2c65ec45811181b81e50068409d31188c0222e088c460502814459eb667bb99e7e67ad166b367ac5a0af4ed1170381df1170445c31170445811170401a11170445c0e088c46231188c46011188b82231188b02231180446231180445c11188c0a050288b3d66cf59b3e1ecf5a35966cf58b415e90222e088c45c11170445c11170446231188c02231170382231170b01851188c01a11188b0222e08034222e088b0222c070bbe22c088b8200d0813a623118140a051167ad99eb867bb59e7d692cd9eb1682bd44701f1c0e070305c0c070341c0c060b117ac070340f0c160304f6ef3cb01c0d074b9582c15fafd7ec159ad84eb83d2d166b2582c560af35f80c070b018cc0633018ec0632f5de796031980c76038588c260385c2f560b198cc7632f57ec159ad976b3132e576de5dac574af33b00804020100803e9f6fb803eda10070401a0d03c40201007abedf70060b81f5007dc01a0fb68401c0d06445600fb802fdf6cf80385a0c87dc01f6cf7d301a2b668bb9a2b46dacd60b168abda2774db117044622e088b82231188c4623118044622e088b82231188c4607006844622e07032222e088b0222e188b0222e08133e22e088c45c1117044605117044623028140a22cf5b33d72cf3b33d68d25933dd4d057a9a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x80402010080401f4fb7dc01f6d08038200d08040200fb7dc01d2e080401a0fb803ee00d08ac01f7005fbed9f0070b4190fb803ed9efa603456cd15ab4642db592c162d157b451a8df81c0e070385c0c070341c0e04738180c660381a0e96038190c070341c0c870b85acd66b38588b615ad5892166ac988b173abcca40201008040200fa7dbee00fb68401c1006840201007dbee00e97040200d07dc01f700683ed9f00703419115803ee00bf7dc01f6cf7d301a2b668ad5a3126db7a411f68abda28c46fc0e070381c2e060381a0e070321c0c063301c0d074b01c0c8603819ee064385c0f56b33d80c45b0a96ac489335bcc48fb9d5e653ea00fb7d445f5007dbee23117d40200fa81445f4c08ac022b0288be980fb803edf4fb74bf16cfc5abf168fd593f160fc58bf15efc451affb7dbedf6fb7dbf1f4fa7dbe9a2fb683e9a2fb683eda2fb7dbedf4fa7db41a0fa68bfa3cfb7db45f4fb7d3eda2fa68beda0d146be9a2fe583eda0fd7dbe9f6d77d345f6d768a31f4db6322df6d07d3edf4d17e229f8897db1df4d168acd7568341a0d063b41108768b41a2b068321a0866831daed142b45a0e575b45cf1e63b40eed168345a06e68b1108b068308c4d76db5ca2db66a0d04d0613458e816231d7ad159a0116f0381c0e06038180e068381c0c8703018cc070341c0c070bbd80e067ba5cae170359accf603116c295c31168cd5931162e757994 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0x88b02231188c46231188c458111703ee231188c45c1037db46231188b19829588c45c11160445c10280342231188b0222e18140205118133e22c062ad98ab962ad1a4b262b898a9468abd2967ad59ecf67b159ec567b459ec76233d90cf4a33d8ad262b3dcaf268b3d8ec47a3159ecd62b3d8ecf66b1d88cf612fd9ece6bb399acf6131d8ac766b718ee762af504f0381c0e06038180e068381c0c8703018cc070341c0c070bbd80e067b85dee170359accf603116c2d5ab1168cd5931162e757994fb7dbea22fa603e9f6fb88c45f4fb803ea05117d301f5002a40a22fa6040a22fb80409f6cf88be980fc5b3f16afc5a2cd64fc58bf126fc57bf11074fee00d0803ee00d0803ee00d0803edf6d0803edf6d088c01c0fb7dbedf4fb7d24a22fb8044622fb7dc0a22fb70194a70288bedc10288bedc0fa583e966fa5abe968b3593e9eefa57be90e94601008040201007d3ed24fb80401a10080401f6fb7dc020100683ee00fb80341f6cf80381a0c832401f700293ed9f0070b4190fb803ed9efa6034190d15b3456ad15a2cd64b058b455ed148a5b80402010080401f4fb7dc01f6d08038200c7803eda2fb80381c1008031d9c907dbedf70074b411efb67c01c0d04745600fb802fdf6cf80385a0c87dc01f6cf7d301a2b6688b1a2b46dac960b168abda286511f700803ee22fb803420115803ee00fb7dbea23117dbee05117db822b0288bedc10288be96cfa583e96afa5a3f564fa58be95efa429a6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x265d6ff75bfdd726759ed7a9575a424aef64492471e7facd6c335c2cd64b058ac15e437a5d2e974b3dd2f363b41cae974a39d2cf62b418ed047ba5acd691b41d3146b3d5acd067b9d6c329139d60dc592c162e75818b88b02231188c46231160445c11188c02231170b8223118031e231188b1982ff88b0222e0602622311814099f1188c0a051160445c10267c09d30288b156cc55c31568d2593152ec558b1d5e96f81c0e070385c0c070341c0e04c38180c65eb01c0d060b01c0c860381a0e064385c2d66b359c2c45b0c16ac45a33564c458b9d5e6773d9ecf67afd9ec567b459ec76233d90cf4bb3d8ad25dc118acf68b498ecd7a3159ecd62b3d8ecf66b1d88dc5833d84bf5fb39aece66b719cbf63b358abd68b9d8abd4251188c46231188c45c11188c46011188c46231188c46231188c4622c18040a231170c4605025b409670217c092d025a409bd0258c015e6c381c0e070301c0c070341c0e06438180c660381a0e060385feef3cb01c0cf74b95c2e05fb599ec0622d85cb8622d19ab2622c5ceaf34d1188c46231188b02231170301f71188c46231188c45c10388c45c0c0643ee011188b02231188c46051160446231188c0a010288c0a22c55b31572c55a2fd64c5713156ad157a2e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 8 0x222e088b8222e088c46231188c46230081445c0e064445c11160445c11160445c10068445c11170446231188c4600cf88c4622c188c46051160c4623028140222cf59b3d40cf5c33d68d25933d62d05827fe070381c0c070301c0d0703813ee06031980e06830580e064301c0d070321c2e06b359acc0623e476b5624a19ab2622c5cee3329a0d0683418ed05f3cd3cd16832184d173b75a0e76831dead179b45a0d14eb4160c76839da2d068b41ced16249d60d0611a59cda67159b4cd68309a2bd63af988c75eb4588c445b1188b8222e088b82231188c4623118044622e088c46231160446010281c45c11170445811163445811170401a10274c4622e088c4605117044623028140a22cf5b33d6acf4e33d68d75933d62d057a76c06031980c67fb01d6c66031d80c663319fec075b1980c760319fec077b8580f56b319fec67fb163cc67fb158d235b0dd70cd5948d612358c915e74e22e07044622e088c4623117040223116044622c088c02231170445c111604458d116044606e079401a10274c4622c04d266231181409d31188c0a050288b3d6ccf1b33d36cf5a2cd64cf58b415e9b70180c660319fec075b1980c7603198cc66031d80e1603d5acc67fb19fec58f3163cc56348d6c355c33565235848d63245798b9a633858ce17fb19d6e1633d58cc14c31982ff632f582c667305c2e17ab5a46e177b85febf91b5a3cd670acd6c345c33568cd59b3562dc579c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_112 : wideChunk book at2 at3 0 112 8 0xcf67b3d9ec567b159ee592af99ec7622e99ec467b15acc567a4d9ec76233d90c567b118acf63b3d88c76233d84bf67b38b2c76233d84c762b1d88e763b118abd4011170445c11170445c11188c46231188c02231170381911170445811163445811181b8200d088b8222e07032222e088b0222c688b022303703ca00d088b82231170446230288b8223118140a051167ad99e4167a8d9eb4692c99ee2682bd75f0381c0e06038180e068381c0c8703018cc0703c9a0e06038190c07033dc0c870b81acd667b0188b6512d588b466ac988e273abccef0381c0e06038180e068381c0c8703018cc070341c0c07032180e067b8190e170359accf603116c405ab1168cd5931162e757994e070381c0c070301c0d07038190e06031980e06838180e064301c0cf70321c2e06b3599ec0622d87eb5622d19ab262389ceaf329c0e07038180e060381a0e070321c0c063301c0d070301c0c8603819ee064385c0d66b33d80c4598f96ac45a33564c47bb9d5e65222e088b8222e088c45c1117db82231170446231188b0223037dc46231188c4622e088c0df6928044622e088c46051170444d71181162051167ca99eb567a859eb4954a59ef7584b1207dbcdf6fb79bee26f37dbe9e6fb703ede6fb7d3f1f4fb63be9f6fa493edf4fb79be9f6fa7dbcdf4fb79c4cd4fb89c4caefa89be99efa7d3a5f4be950f256be5a4aa52be7baf960be4f248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_120 : wideChunk book at2 at3 0 120 8 0x10267b3e05028140a050267bee050067b1d610267c0a05028131604fb814019ec7624099f0267c098b02574098b0274b3d5afb68c01a1028133e0502804099f0067c09c10281402010056409c100814019ec055c0980fb683eda0b433d9ef26233d9ec567b159ea168b3d8eb05533d36cf62a598ab967b459ec7623958acf3f3159ec7679d18ec467b08d8cf2e16952cd67b098ec563b1150a762af5a2b368b9d1270381c0e06038180e068381c0c8703018cc070341c0c0703bd80e067b8190e170359accf603116c455c31168cd5931162e75799488b8222e088b82231188c46231188c02231170381911170445811170445811170401a11170445c0e088c46231188c02231188b82231181445c11188c0a050288b3d6ccf96b3e10cf5a35964cf58b415e9fe231170445c11170445c11188c4623118044622e088b8222c088c4581118044622e07032222e088b0222c688b0222e08034204e988c45c11188c0a22e088c460502814459eb6679119ea667bb1a4b267ac5a0af5351170445c11170446231188c4623118044622e07032222e088b8622c688b0222e08034222e088b82231170446231180446231163446230288b1a23118140a051167ad99eb367ae59eb46b3799eb1682bd3ff0381c0e06038180e068381c0a5703018cc07034182c07032180e06838190e170359acd6603116c435ab1168cd7c31162e75799488c45c11170445c11188c46231188c02231170381911188c45c11160446011170445c11170445811163445811170401a10274c4622e088c4605117044623028140a22cf5b33d6acf5233d68d25933d62d057a91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_128 : wideChunk book at2 at3 0 128 3 0x88c46231188c46231188c4623118040a231188c46231188b1a231188afa010288c45c311814096d0259c096b025740969026f4096300579b988c46071181c0e231188c46011188c0e231181c46231180446230388c46230088c46071181c45c1115f401eb0267c46230381446070289ba56ce958ba56ae956ba63b2f973395e8de070381c0e07037040d8f0381bca07037940d8d0363c0e06f281b8182f581b8206f274c0de4c57f3956ce5589196ae58eaee5d24579a7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 131 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104)) (appendSafe (wideChunkSafe sound3 g2_112) (wideChunkSafe sound3 g2_120))))) (wideChunkSafe sound3 g2_128))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 131
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x8cc86132186c85eb21cec82291190c37330d904372b0d84325eb0986c366b359ac459ad822e4582c166b2582c560e32f109c2c170b05bee160b8482c15eb85904070b0586e160b8582e160b0d923f1f32582c161b0582c15eb0584c31eafd82c360b09bebf6a8c57ec15fb35aac459ad81ab55e2d178b25e389783c582bd35f0381c0e070309c0c86038180e067381c0c27038186e064305c2c07035dc0e06138184c060b0d80e067b0586bf66b8184c16137d7ebf5fb01bab6062d5bab46eac178de6eac598af47fdb597ed65fb597ed66d3599cc46b321a4dc6b2fda4bf6b36da4ce6234976bf5fb357ebf6d2fd9ace622fd84cd1d2fd7ece6a3519cbf673357ebd59ad816b5662d198b2662c5b2af660e527f0d65fb597ec26b3217ed61b8d99c356b2fd9ad6690d1acc86935976d76c35c66d65fb097ec2668c97ebf66b397ece5fb35aabd5fb09aa315fb39a8d4672fd66b6052d598b4662c198d3582c598b04e79ecf67b3d7ecf62b3da2c467b1d88cf6433d88cf5fb498acf68b418ec4678c18abf66b159ec75fb358ec467b09882f5fafd9cce673357ec35f2f57aba5b0196aba5a33164ba65b295eba5825ac06030180c6603197ac06431980c7603017ac060b258c2e603218cc063b018cc161b197ac06131980c560b1182c36030982c05fafd7cbd5eaed6c055aaed68bc592ed60bb58ae9608fed5a8b1702b150a45027130944823580896621102e1701f5a8796a1d5c871721b5a8696a195c0602e160a850261208841600f5b8396e0d0602c14090401d60060281006025800566005824f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x38190e064381c0e07032582c070341d2e072b08a0e06432586e0643017ae064381cae064b2580e068395d6c064b9580e067ba5cac970349acd06039d6ce75806570e75a3c164b058b9d609470180c06031980c65eb0190c66031d80c05eb018ce1632f580e6633018ec060b097ac66031582c360b017ebf632f580c262b119ed462b1976b60c2d576b45e2c976b05dac574af46dc0e070309c0c870309c0c860b8180e068381c04f70321c0c37032180e173301c0d064b017ae061341cee06130584bd602f5c0c25fb35c0c260b057ebf5fb05bab60bad5bab36eac178b36eac5d0af4eb389ac26430ddebd6439d904c25b2186e62530d904972af584e7610c986c366b359ac359ad82cee76ad166b3582c560af30380c0602f580c66031980c65eb0190d1603017ac0633858cc0632f580c868b018cc05eb01d6eb62b017ac1603197ac161afd9cc56331588c1622ed6c155aaedd8bc592ed62bb583295e92381c0e06138190e070301c0c070341c0e02438190e06138180e160381a0e060b0dc0c267b11c0c26038184c075bad9ee061305c0bf5fb3d80dd5b0516add5837568bc59375d4e857a3fcf67b3d9ec567b159ed167b1d88cf6433d88cf62b598acf68b3d8ec467b958abf66b159ed0613117ecf6d3398ec45fb0d8ec563b118abd5d2d826b55d2d198b25d2c594af5d2c11b70381c0c270321c0c27032182e060381a0e07011dc0c870351c0c86038580e0683a582c37030980bd7030982c37030980bd70309a0c26230582bf5fafd82dd5b0496add5837560bc5937562e871a6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 8 0x1c0e070309c0c870309c0c86038180e068381c0c875b01c2c070341c0c05eb8186c05eb8184cf62381a8c05eb05dec335b017ae06133d88e96a305c0d25fb3d80dd5b08570dd5837560bc5937562e857a7ed4c8613217ac85eb21cec832b98bec82cb957ac3349a0cebd61311a86661b09b8cd622f566b6102e160b459ac960b1582bcc570321c0c870381c0e06038180e06838180c37032180bd70321a0e770321c0c875b018cc070341c0c07032180e067b8190e170359accf603116cc47b07d6ac45a3c564c458b9d5e8db0180c06030580c65eb0190c66031d80c032b0192e67a31980c764b1980c3632f580c2619918cc062b0186c160afda4c661b0184c56233da8bf60acd6c1e5aaf168bc592f0c6bc58ac15e9471990c6641898ce1633858ce1633d58ce173308c2c66438586c6643d5b8c664385ccc664b99e8c964b5d92e170b99cc4a70b85ace173385c2d26b2eda4c959ad9e2b30eae5e2b478b79e2b1782bd366018180c06031980c6603197ac06434580c02fb018cc960321e4d16031980c3633018cbd603098ac061b0580c661b0586bf6bb158cc56231988b35b07172bc5a2f164bc712f0bcb057a48e06438190e070381c0c070301c0f279b81c0c861175c0c870b0dc0c879b9dc0c870321c0c064b0190f22c38180e064301c0cf70321c2e06b3619ec0622d988b00dad588b478ac988b1582bd2d68341a0d063b40b85b68b41a25a68321a0596831daed12c341caeb63b4092d168345a04368b11a0c22b9587cd76db5c66d16235d86552a3458ed16214d7ab35b0696ab05a2cd64b058ac15e5228a6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_24 : wideChunk book at1 at2 0 24 8 0x1c0e07032190c070301c0d07038184e070309c07c6038580e06838180e0613017ae067b8184c05eb8186c05eb8184cf6238184c1702fd7ecf603756c2b5ab7568dd582f164dd58ba15e92380f6e0643017ae0643017ae064341cee064381c0e06432180e060381a0e070321c0c063301c0d070301c0c8603819ee064385c0d66b33d80c459b11f22a5ab11d8cd5931162e757a3fc06030180e1643098cc063b8580bd60305c2c65eb00f4c66031d92c660b0d8cbd603097a79633018ac161b05bec05fafd8cbd603098ac467b517ec65dad852b55dad178f85dacd76b15d2bd2d701e1c0c870309c0c8602f5c0c86839dc0c870381c0e070b2184c070341c0e06438180c660381a0c160381dec07033dc0c870b81acd667b0188b3622cc50b5622d19ab2622c5ceaf47f80c0603018cc060321d6be603017ac0633858cc0632f580c82e3018cc05eb1980c65eb0184c5602f582c0632f580c25f8dd8ac662b118cbd5dad84eb55dad166b25dac57677582bd1ff0320ec7570321c0c8611d1c0c870b21867370321e6c8739c9c0c8701c5c0e070301c0c0643ade6707038190e06031980e07916dc0c07032180e067b8190e120b81ac3667b0188b0622cc4cb5622d166b2623dd60af557a0d0683418ed05f3cce0d064309a0e76831dead179b45a0d12d340dec76839da2d068b41ced16234184e7371019cda670d5a2c46730da2c463b4588be5eb2966255ab2968b3592c162ca58328da9b380d8e06438184e06438586e0643017ae064381c0e070385c0c07034190c270321c0c063301c0d074b01c0c8603819ee064385c0d66b33d80c4583116c245ab1168dc5931162e757a3f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_32 : wideChunk book at1 at2 0 32 2 0x38190c27038180e060380e2d070380d4e060189806070341c0e06138190c05ea09ccc05eb8102c840340b4e972b01c04e603819ee023109c03b1c33d80b35b0b56a7f3f2c168b3592c162b057a63e064308fae06438586e0643017ae064341cee06438190c27038180e060381a0e070321c0c063301c0d070301c04d603819ee064385c0d66b33d80c459b11662c5c31168b35931162e757a51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 34 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (appendSafe (wideChunkSafe sound2 g1_16) (wideChunkSafe sound2 g1_24))) (wideChunkSafe sound2 g1_32))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 34
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x108803e1e0e870361a0c8602e160a8502612088401e0e06830160a048200e0602810060200acd6c005aac168b3592c162b057992 = true := by decide +kernel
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
    let code := s % 256
    let tail := s >>> 8
    if code < 66 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-66]?.getD 0) && wideEdges book next width ts tail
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
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 3 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0xa7,0xab,0x18b,0x97,0x187,0x5b,0x57,0x147,0xb3,0x375c70c,0x145820c,0x228e794,0x1268a2c,0x2692084,0x65924c,0x20c184,0x155c70c,0x32da690,0x323,0x163,0x278f34c,0x70c184,0x53,0x63,0x113,0x123,0x303,0x33,0xe3,0xa3,0x93,0x143,0x114d258,0x318410c,0x114d268,0x92ca68,0x35d1458,0x59678c,0x14b,0x3186090,0x313,0x334d268,0x153,0xf2ca68,0x4b,0x10b,0x2b,0x8b,0x37da690,0x30e28b0,0xa69258,0x334d258,0x186090,0x1a3,0x8f,0x193,0x9b,0x4f,0x27975d0,0x20b,0x223,0x659268,0x35d30e0,0xcb,0xd3,0x6b,0x73,0x5975d0,0x67,0x11b,0x10f,0x117,0x2f,0x213,0x37,0x127,0x87,0x17,0x27,0x1b,0x47,0x107,0x43,0x23,0x13,0x203,0xc7,0x7,0xb,0xf,0x2aae794,0x83,0x403,0xc3,0x2eb2884,0x2eb28e0,0x207,0x2a8e794,0x1268a0c,0x1459268,0x10ca68,0x31e1868,0x52ca68,0x31e30d0,0x39e30d0,0x243,0x30e2890,0x9a6890,0x3f7c70c,0x126820c,0x30e2090,0x70c268,0x3b,0x26924c,0x10c268,0x269258,0x1860e0,0x1868e0,0x72ca68,0x4928e0,0x6594d0,0x1d7c70c,0x1f,0x72c9a4,0x228f34c]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xffffffff,0xaaaa0000aaaa,0xffff00000000,0xffff0000ffff,0xffffffffffff,0xf000f000f000f,0xf0f0f000f0f0f,0xfffff000fffff,0x55005500550055,0x55ffff0055ffff,0xff000000ff0000,0xff00ff00ff00ff,0xffffff00ffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5500550055005500,0x5500ffff5500ffff,0x5555555555555555,0x5555ffff5555ffff,0xaaaa0000aaaa0000,0xaaff0000aaff0000,0xaaffaaffaaffaaff,0xf0fff0fff0fff0ff,0xff000000ff000000,0xff00ffffff00ffff,0xffaa0000ffaa0000,0xffaaffaaffaaffaa,0xfff00000fff00000,0xfff0f0f0fff0f0f0,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ffffffff,0xffff5555ffff5555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 17 14 #[0x677d5ff7f7dcdf07f817e13f84be33f8cde3ff8fee43f90f64ff93fa,0x20ff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 66 20 #[0x810f6650d6550f67d0d6710d6553fa022fe713da011de4c4fd813fa653da893fa7d3da4d1da4cff9,0x54cde00bde018de017de80ffe7cfce00ede3c4fd80fee64fce54fee70fce3cece550fe4017d404fd,0x6449e544be7c4de704de684de01ade002fe101fd103be7c49e7049e6849e102be004fd304fd80cde,0xdde014fe01ddf006de01bdf009de8017e021fe6415e5417e8417e7c15e7015e804be003fe644de,0x5fe01ecf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 38 26 #[0x7cf13340384dd01b3f380510fd55005f40790c601443d40750d601b435806d3da01113740014fd01e4f2804c2f901d4f6a04cff9,0x1e133807848e01d127806c49e009137400c17d00017f40644dd01f13740704dd01a1374050cdd0005b7803c5fd01d3f3a03c4bd,0x1f380008de0002b7807814e01d057806c15e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 5 25 #[0xadd03c26681b1277a7891a0012dd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ i t, at5 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 5 0x4d4d4d4d4d4d4acd4b4d4d4dcd4d4dcd4acb4dcb3848cd4d4b4b4b47cd47cb4d4b4d4acac81289a709a9b9a9a9a9a959a96709a8f9a6e9a9b9a6e9a9b95599a8f9a9a959696719a8f969a96709a909670955d2c13535353535352b352d353534dd371535352b2d1f351f3735352d2d2cdd352d352ce1352b2aba4c26a6a6a6a6a6a566a5a466a6a6a6a6a6e5a3e59ba6a6e6e6a6a565a5a6a525a59c26a55c23e68984d4d4d4d4d4d4acd4b4d4d4d4d4d4acd4dcb3848cd4d4acb4b4d47cb4d4b4d4b4b47910 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 5 := (wideChunkSafe sound5 g4_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 5
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x9999999999999999969a99909999999b9a9a91999990928c99998f9a9a999996999a99706770a770a56f62904c704b2f133333333333333332d333321333321332cbb35333321251933332ce135333335353532e0a2e09ee09ede9ae098ba965e259625a3e5a5a5a5a525a565a556259c25a4e5a3e5a3e5a3e527e5a425562412259625a5a52565659be556a59c2565a565a556259ba55c1c255625166556255616001084b4b4b4b4b4b4a4acacb4aaecb47cb2ecb4b4b4acacacb47c7caaeb84b4b2ecacb4acb2ecab82cc1cb47cbcb4acb37cab8c83dcb47cacb4a384b484ab8381f08f8f908f908f5d8f9090908f5d8f928f586e709083514f50814d834c844b1e135353535353535352b2d2ce1351f34e135353535352ae12135351f1f3534df35352cb12d2ce1351ee09135352d2d2ce3351d2b352ce135212abae0762663e666666666666665a6666664a4266665a663a6666424a32666659766a66666a6a6a65c145c2f9c13dbd35c131752cc04d4d4ccccd4d4ccd4ccd4d4d4ccd4d4ccd4dcd4d374d4d4d374acb4d4b384ccd494ccccd4dcb4d4b384ccd4ccb4b4d4ccb4c990 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x9a919a8f9a9a9a9a9a9a959a96919a9b9a9191019a9b9a8f9a9b9a6e9a9b969096718f789a9a9a9a9195915d96919a9b917b9a9a959696919a9b949696709a9095608f819a8f4612cb12d1f2d2d2d2d292d2b2d2ab12ce12d1f2d1f2d1f2d1f293f2d212ab120912d1f2d2d2b2b2ce1232ac12ce12b2d2b2d2ab12cdd2b2cdf2ab128b32ab12ab0b10284266666666666666666a66666e6666666e6a69c2666666663e6a466a4266665a66566a45da46a6454e3d8a4135bd2cb84a4aca4d4a4aca4ccacd4d4a4b4acaca4cccca4b4eac4d4acb4bcccbcb4d48cd4a4b4ccccb4a2ecd4cc84b4b4acaca4b384acb381a099999999999999999999999999998f99999999999999998f9999999999999b99998f9d9d999999998f99999b959d9d9d3011f1f211f211ebb232121211ee1232524bb24e12106ceccad02c50c9906963c266666666666666666642663e5256664266666666663e6e66423e6a5666664266664266424a1a663e6a6666664e663a6dee663e526669c1c26a6651766640f84cc7cccccccccccccccb4d4cccc847ccc84ccd4d4cccc849464cccc7cd4d4ccccb4ccd4cb833b82b383237b1c8263825980 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x9a709a9b9a9a9a9a9a9a959a96709a8f9a7070569a9b9a9b9a719b789a9b9a9b95599a8f9a9a959a7096709a8f70489a9a969696718f819a8f969a96709a90966f955d43134e135373535353535352b352ce1351f34e0e005353735373537353735372ab32d1f3534e135352ce1351ee09135352d2d2ce3351f2d352ce135212abb2aba7e269c26a6e6a6a6a6a6a6a566a59c26a3e69c1c22a6a6e6a6e6a6e6a6e55666a3e6a69c26a6a5a69c26a6a5a5a59c66a3e5a6a59c26a4259c25574e84acacacaceca4a4aca2ccab84a4acacaca4a4a4ab8384a2cac4a2ccacbcaca4aad4a303723cab84a4aaeca4aceac4ab74a4aca2c2c4a4a2cca2cac41ca2c1f0999999999999999995999999999995999b99999a999295969a999a999599906e576eb16fb06e646e0059af2b1333335352d2d352d352d352d332d352d3535352d232d2d2ab1352d352d352b2b2d2ac13535372d352d331d352b352b2b2d2ce32d2ce06c2666e666666666666665a6666666642666a466a4a666666663e6a466a4a66665a6a566a45da440645a63d8e4135bd2cbc4d4d4b4b4d4acd4ccccd4ccdcb4cc7cccb4cc7ca4ccb4cc7cd4ccdcd4ccd4d4b48cb4b4aac4d4b4b4d4acacacd4b4d4b4acd4b4b1a0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x9a709a9b9a9a9a9a959a96709a8f9a6e9a9b9a6e9a9b95599a8f9a9a959696719a8f969a96709a909670955d58575a755866594f341373737372136b1373737211ec1371f36b136b1208f0a8af890ad0ca006963c26a6a6a6a6a6a566a59c26a6a69ba6e2a6a6a565a3e6a3e6e6a6a5a5a5a3e6a3e5a6a5a6a59c655615d62c56805615966f9c12ccc4d4d4d4d4d4d4acd4b4d4d4d374dc54d4d4acb47cd47cdcd4d4b4b4b374d4b4d4b384d4acaaeac5d2c3fad54ac53aca7b8259909658968f969696969496959695589670968f968f968f968f949f95909558904896589696959595966f95609670959695969558966e946e6e94599459955895585804421331f333333331f33333333371f2b1ee13333331f333333331f331f33371ef1353333333333331f333735333333331f33372b2d331f33212b292b22b07826a6a6e6e6a6a6a6a6a69c2566a59c24669c26a6a6a6a6e6a566a59c2466a69c26a6a5a69c259c26a3e6a6a5a5a59c66a3e5a6a59c241226a4255765574f44d384d4dcd4d4d4d4d4d4acd4b384d47cd374d4dcd374d4dcaaccd47cd4d373781cd4d4b4b2ecd47b8244d4d4b4b4b37cd47cb4d4b384d484b384aae9e0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 6 0x26e6e6e6e426e466e6e6e426e45c63e6d626d65651dd9d5f1218a1936052c784d384d4d4d4d4d4acd4b4d4d4d374dcd4d4aaccd4b3848cd4d4b4b4b47cd47cb4d4b4d4acaaeac2bac58ad34ac322ca7b8259909a9a9a9a9a9a959a969a9a9b9a9a9b9a95969b9670919a9a9696968f9a8f969a969a9595905857587f5a5358a5594f704b311373737372136b1373737211f23371f36b0dcb120af0a8aec8ace84a306963c266666e6e66666642665a666e66666e6dee666666663e6a66666666666a6666665a6a5a663d5e3d5e3dda3d9e4145c12cc04ccdcccccdcccccccdcb4ccccccdcdbdccccccccc7cb4ccccccccccd4ccccccb4d4b4cc7dd47abc7bb47b3c828b825978 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 38 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (wideChunkSafe sound4 g3_32))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 38
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x1c1c1b9c1b9c165c161c1b9b9b9c165c1620dc1c5c17d8161c66161b961b9752122095c1559e5a60949793e05acb3caaccac84acacacaceca4a2ccab84a2ccab84a2ccaaecaacc8434ac84ad14ac84a514a494a2ccfa7cab848464a2cc9434ab82cd0cacaacca4aca374ab82cd04a2c4f82cab84a2ccaaeaca54f4aca3ecac5ca45cac5ca3f4aaeca374ab74a2c4ab74eae4aac4a2cac014a2caca54a2cac254a2cac823a8998f8f9999999999998f9699998f9999999990999699998f998f999099929990999b8f8a965d9a9199998f99999a709999999a9a9a9970517050704f704e004d704c5d4b4411f1f1f1f211f211ebb1f2125211ebb1f211d0d3007211ee107231d1edee2e12086a29ea0869e889a86989496582663e663e66666666666666665a6a663e3d22663e663a664a6642663e663e66666666665a3e4666664e666669c26a66666a6a5a65c145c009c141c139f535c131752d0847c7c7c7c747c847aec7c780c7c849214847aec9c847aec247c74738b8b8c721a8a7a821a7224e21a62525958e0e0dce0dce0b2e0b0e0dcdcdce0b2e0b106e0e2e0bec0b0e330b0dcb0dd04a29ea0f29b0498bc97029e53f8b7b8b7bc38bdb7b8adb8ad21b8a437a238b7a238b437b8adbead2238a4b7bc37bc224e37b7ad3cb7ad21bca7b7a2b7a237bc2d3cad3cad37ad2237a12dbcb7a3207 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x998f8f999999999999965d9a998f99999999999a9a91998f998f999099929990998f9a709a9b918a99998f99998f9a99999996999a9970677065705270646362904c704b4411f1f1f1f211f211ebb232125211ee123211d0d3015211e90e1231d1cbb1ce12086ceccac86c888c48498869658266666666666666666642663e52566642666666663e6e6a566666426666426642663e41226a6666664e6642663a412252666a6669c251c1b99db995b991f58a493248252d2d1447c7c7c7c747c847aec8c78447c849214847b848c847a42ec7c747304738c821b3b35421b22231a12621a59588f8f8f8f908f908f5d918f078f9092908f70918e8f48708f8e8e608e70904367a7a643a544624252434b2a12d2d2d2d2d2d292b2abb2d1f2b2d2cbb2d2d2d2b2b2abb2d1f2d2cbb2b2d2b212d1eba912ab32d2f2d2b212d1cba912b2cdf2b2129212b2d2d1f1eb2a2b29eb29cfc9a9698b29eb296922663e663e66666666666666665a6a663e3d22663e663a664a6642663e5a3d76663e66666666665a3e663e66664e66666a6a4666666a6a5a65c15dc1c9c285c1adf54dc149753d1847c7c7c7c747c847aec7c78347c8494847aec8c747a44847aea441c74738b8b8c721abd02b21d22251a1a92525968 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x999b9b999999999b99999a99999b99999b9999999a9a999b999b999b999b9b8a9990998f9a919a6e999999999b9a919999999699959a9176917491aa91738f62904d724b441373737373737213723373737213722df37371f1e91228ee30d1f36c136bedef4eceaf8f4d28ac4849a889656266666666666666666642666e6a666642666666666e6e6a566666666642663e666e41ee69ba666666663e666e5266516e526a465175c5edb9d9b9d1b9cda58a4936494df92d144dcdcdcdcdcdc84db84dcd86cdcdcdc847c8b74dcdb0414dc847b0472fb8bd3b54ba3d39a2b12151a225950919191916e915d915d9191916e915d585d479170915f915d919f605d6e864a7675744362814d794b7a692a1292b2935292b29332b35352b2b293333292d3528e12b2d2f332f2d3528e1292d33332d33213528e12b2b2b2ce12935213a173adb3ad73cd33a973a187823e263e3e3e3e263d142e3e42263de17e3e3e3e263e223e22423e2642263e21c23e3e263e22428a42263e21c23e42223e217d5581b242263e217e897db17db0fc4b2c4b47cb4b4b4b4b2c4b2ececb4aac4b384aac4b384b2c47a44b47cb47cb47cb3747c4cb2ec7c64eb6cb494aac48244b3847c44b4b2c4b374b384acb2c4aac4b384aac4b382c21cb45cb3ecacf4aac4b3ecaad4b384ab74b374aac2cbccb373721caac4b374aac4eb0caac2c21caac2c22390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x25656565676525256516655c252565656525255c1c25166565e5652556a516255c5660e5255765256516275ba525652516651625165ba1a7d5e7dfeadcdad927d3a7c51652d1470706e706e70597058706e6e6e70597071706060587198586e586e586e8482576bb179b082645eaf43ae29f1f1f1f1f211f211ebb1f1f311f2125211ebb1f211ee31e911d1ee2e2e12086aed6fe869688d286c8949c54242424a424a424a4166424a4a4a42484e4166423a41c641217d81ba49ba4a055dadfd11ce0592052d793ca84d4d4ccccd4d4ccd4ccd4d4d4ccd4d4ccd4dcd4d374d4d4d374acb4d4b384ccd494ccccd4dcd4d4b384ccd4ccb4b4d4ccb4ccb394b084b094b35cb31ca801f09b9b9b9b9b9b909b609b9b119b9b9b908f916e429b9b909b7b607b478e8f60715f717aad0f7c7aac4563429c444b2e1c1c1b9c1b9c165c161c1b9b9b9c165c1620dc1c5c18181c521ed61b961b961c662095c3959e5a60949793d0dacb3cb084b47cb4b4b48cb48cb4b4a4b4aac4b384ac5cb38cb45c7c4cb47cb48c7c4cb45c7c4cb47cb47ca55cb484aac4844cb3ec7c44b48cb48c587cb4b4acb45caac3f074b384aad4b37c5a24b45cb48cabf4abf4aad3f3ccb37c8a24acb4ac5cb374aad4b37ca3f4b3ecac5ca2dcaad45a24aad2c223a8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x4b4b4b4b4b4b4a4b4b4dc8cb4b2c4b4b4acb2c4acb2c4ac8cb4dac454b4b4acacacb4ac8cb4dcacb4ac8cb4ac8cb4dcaca4aac4a482fdd2fbfbf3a2fb2cfa82c25ac36a189b9b9b9b9b9b909b589b9b9b909b8a589b8a9b9b8f8f917a9b8f9b919b5a9047b948b8897c48a88650174b2b13737373737372136b1373737153736b1371537371f1f23371f372336b3208f6e90ff12e8914d0cac2c965426e6e6e6e6e6e426d626e6e6e2a6e6e426e2a6e6e3e3e466e3e6e466d62411ed922c626d522d21acc56b8a84b4b4b4b4b4b4a4acacb4aac4b4dcb4b2d4b4b4acaaccacb2c4ac8cb4dac454b4b4acacacb4ac8cb4dca4b4acb4ac8cb4dca48382fc2afbfbf3a2fb2cfa82c392c50a10e0dae114e0e0dce0dce0b2e0b096e090e03114ace114dd10fb10dd10e114b2dae118dce02edce0b0e02cb086e08a2b5cfae117171688e08cb0dcb088dc84b0e4b29483e59625a3e596259625a5a5a5a525a556259c2556259c259623d2259623d225a3e5a3e5a3e5a3e527e5a425562412259c23e2a5982596259825962557e596255617e0a59c1610e5a5a5656556259c2556a59c2565a556259ba556259ba556259ba556251665561610e5561610db04d38384d4d4d4d384acd4b4d4d4d4d374d4acd4b384d4d374d374d374d48b8594aaccb2ecb2c4d384d4d4b4b4b4d47cb4d4b4d4b4d482c2bac3fac4035b9ac322ca73825a20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x9b9b9b9b9b9b909b589b9b9b7b781e9b9b8f8f8c708c8a9b9b908f5a9b8f9b589b58904785487f897c48568650184b2f12b2b2b2b3b29292b28b32b37292b2b2ab3292b292ab3291f2b36b315292ab32f2b292ab5291f2b36b315292b292b291f3b373b2b28b129212921213f753eff56e8dacb3e9f3edab29692269c26a6e6a6a6a6a6a6a566a59c26a3e69c1c0766a6e6a6e69c66de26a6e6a6e55666a3e6a6a5669c259c26a3dc1226a6a5a5a59c63e066a3e5a6a59c26a4259be5575615d61ae2c3d6199653d344d384d4dcd4d4d4d4d4d4acd4b384d47cd38380e4d4dcd4dcd4dcd4dcd4dcaaccb47cd4d384d4d4b384d47b8244d4d4b4b4b38cd47cb4d4b384d484aaecaaeac2bac0dc5d4ac53acd02489a709a9b9a9a9a9a9a9a959a96709a8f9a70708a9a9b9a9b9a9b9a9b95599a8f9a9a709a9a969a709a9a969696719a8f969a96709a909670955d5857586b8b755866594f4411f1f1f1f211f211ebb1f1e91192125211ebb1f1d1e91211ee11e911d1ee2e2e12086ae2b6286d688ea8776949e5a26a6a6a6a6a6a6a6a565a59c26a3e69c26a6a6a6a6a55c26a3e6a3e3e6a69be6a6a5a597659c26a3dc1226a6a5a5a59c66a3a566a59c26a41615d61b561ae2d4d61996409c12d184b2c2c2bcb48c7a3cb47cb47cb47cb47cb304b2c4a4fcb484aac480d4b382c21cb2c48a3cb48cb48cb48cb48cb48ca4fcb384aac2ea3cb382c36cb4b2c4b4b4acb2c4aac4b382c21caac4b384b4b4acacaad4b384aac4b384acb4aac4b374aac4b374aac4a2ccaac4a2ccaac2c21caac2c0cb90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x9b9b9b9b909b589b9b9b7878229b9b8f8f45919b9b9b8f8f919b8f9b586e589057858957897689678d51434b2c13321333333333333373729333333213333333321331f333720f13533333333331f331f333720f135333333331f33373b3b293328b128b3257524af24ec16cf24a324aeb2968a2666e6de2666e666e666e666e666e6642666e666e666666666e6666665a6e4666666e666666666e6a66666666666a6666665a6a5a563c6a3eea3d5e3dda3d9e4145c12d0c4d90cdcdcdbdcdcdc84dac4dcdcdc84dbc48cdcdcdc7c7c8cdc7cdac372c482bdcc4dec4d6c4b3c6a8a1a59589b209b9b9b9b9b908f589b9b9b789b9b589b9b9b8f8f919b8f8f586e589057b78957897689678d57434b2a1353535353534e12b352cb1351f35373537353735373537352337792ab32d1f351f373534e135352d34e12d34e135352d2d2d352d352ce1352d2ab0aeb0dab0fe20e8b0cab2a0e09690269c26a6e6a6a6a6a6a6a566a69c26a6a6a6a6e6a566a6a3e6e6a69c26a6a5a69c259c26a3dc1226a6a5a5a59c26a3e5a6a59c26a4259c25575606961b561ae2dd56149653dc12d1c4d384d4dcd4d4d4d4d4d4acd4b384d47cd374d4dcd374d4dcaaccd47cd4d37378fcd4d4b4b2ecd47b8244d4d4b4b4b37cd47cb4d4b384d484b384aaeac2bac35c5baac332ca7a30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x1c1c1b9c1b9c165c161c1b9b9b9c165c1620d21c5c169818121c12161b961b965ba1a095dadfde5a60991793d0d2cb7cb4b4b4b4b4b4a4acacb4aaecb47cb2ecb4b4b4acacacb47c7caaeb84b4b2ecacb4acb2ecab82cc1cb47cbcb4acb37cab8c83dcb47cacb4a384b484ab8382cabacb6ac8a3f298604aca7aca5a60998f999999999999999699999992909999965d99999990928c9999969a9199999a9a9a997021701d70246f1170085d01301c1c1c5c1b9c165c161c1b9b90db9c165bd620dc1c5c58181c521ed81c561b96166120af5aee1e6b2099179390d2cb7cccccccccccccccccb4cccc84cccc84ccb4d4dccccc849464ccccb4d48cccccd4d4d4cb810380e3811b786b803ae83178e0e0e2e0dce0b2e0b0e0dcdcdce0b2bab106e0e2e2c0c0b0e330c0e2b0dcb30d0d04ae36fef2e7054abd48869659e69c26a6a6a69ba6a566a59626a3e6a6e6a6e6a6e6a6e69ba6a466dee55665a3e6a3e6e6a69c26a6a5a69c25a6a6a6a5a5a5a6a5a6a5a6a425a55615d615d615dc9d9619d6545c12d204cc7c7ccc7ccc7cccccccccccccb4cccc7c7a44cc7ccc84cc7ccc84cc7cb2eccc7ccc7ccccccccc84ccb4cccccc7cccccd4cc7cccccd4d4d4cb82bb825b836b835beb4b8292ea7a38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 2 0x26a6a6e6e6a6a6a6a6a69c2566a59c24669c26a6a6a6a6e6a566a59c2466a69c26a6a5a69c259c26a3e6a6a5a5a59c66a3e5a6a59c241226a4255765575615d61b562004aa96149653dc12d2c47c7c847c847aec7c8484847aec7c947ac37384841910f8f4092c18542018f0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 66 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (wideChunkSafe sound3 g2_64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 66
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0xe0e0e086e106dce0dce0b2e0b086e090e086e106dce2dce0b2e0b086e090dd02e086dd02e086b104e086dee0b4b4b086e08ab0dcb086dc84b086dc84d8ae42dad4d2d8a4aa9e8be083818381835e838283446844831f84821e834443797982431d8281828182811c80576b7f6b736b644b4e4b4b2cdb716f716f78717b6f715b715a4371486f44716f4471686f717e7d5a4471496f786f78441a6f6f5a6f445a4379196f456f446f785a795a795a6f5a446f425b796f467272187c6a6b6a6354004bb77b787b787b427b7a7b78167b447b1548796878784578147a13784578797877446976757469736962534d724b2cbc1c1c1c1b9c1b90dc11d85c1610dc121c10dc1b9c5b911c11c49c1610dc125b9c10db909c11561c10d610dc115bd11c1196971610dbd196109b909610db909b04441b5b1ada9a52d2d23fa422a4212421242523a28724222486a42534212286212285a1a2a323252321a12933b332a93231b1292625a5964babababab0bac2beb294ba90b294ba90ba94bab0c0b2beb214ba8eb294ba12b0ba94b2bab284ba8a9410b286bc0eba8ab8b4b68cb488b688b488b284b084b286b084aaae0cacaa96a8a696a497ea422a42124212425242282242324a3242501a122812122a180a2a322a22221a127a8a7a827a70026a5a625a5963 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x23e3e3e3e423e423d763e424a423d763e423a1a6102423dc2451e3a3dbdc5c2410cdcc0bd0cfd10590c392810b04b4b4b4b4b4b4a4acacb4aaecb47cb2ecb4b4b4acacb47c7cb4b2ecacb4acb2ecab84b47aea44bcb4acb37cab84b472ea44acb4ab84a482c9b2c972c8fbf0a8906ac852c9f2288f8f8f8f8e8f908f5d8f8f3d8f909242908f5d93908f5d8f488e8e7171718e43342d26433c441a430c4a022b11f1f1f1f1d1f211ebb1f1e771f2125211ebb231d1e91211f1d1ce2e2e31c8666584a867488288616941054381cb821b844383c3744383c37343821acaab822b821b83738b7382cb82c21b81c373821b7382c3821ac21b822b7b82d2d2c21b822ac372c21b7212c21aca51436b6403934b6292aa7a478837788878887836456c358888348888898833878888888989878889886c686c8d57855757727611675751724b2d1c0c9c229c1c1b9c1b9c165c160c5c121c0c228bdc229ba21f621ba21c22964b9c231b9c0b5b9c161c0b1610dc114aca9f5c22e2e2d11c11961b96111b90960a56528a15c85ac61d44198193d2fc5453dc53dc5434513c53dc5133dc5244512a3c512444544c4c3c4243dc3bd91c336c2b6bfbe3a36b2ab281125968 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 1 0x4cc7c7ccccccccccccc7cb4cccc7ccccccccc84ccb4cccc7ccc7ccc84cc94cc84ccdc7c54b2ecd48ccccc7cccccd4cc7cccccd4d4d4cb81cb8193820b8100d8bb807ae82a20 = true := by decide +kernel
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
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x82422a42124212425242287a42324a3240723a12286a122a1a2862322a22221a1058504840383028201810080165 = true := by decide +kernel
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
namespace BudgetB8U4
open SixInputPrefix SixInputCompact MorningSuffix
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 128
    let tail := s >>> 7
    if code < 22 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-22]?.getD 0) && wideEdges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 8-1]?.getD 0 :: wideExtras dictionary k (v/8)
def wideDecodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ wideExtras dict 2 (code/512)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0xb3,0xab,0x18b,0x27,0x2b,0x8b,0x17,0x87,0x57,0x33,0x47,0x6b,0xa7,0x1b,0x97,0x9b,0xa3,0xf,0x93,0x5b,0x4f,0x4b,0xe3,0xd3,0x193,0x67,0x53,0x63,0x117,0x2f,0x213,0x23,0x13,0xb,0x127,0x8f,0x2692084,0x155c70c,0x3186090,0x334d268,0xf2ca68,0x70c184,0x186820c,0x1068a2c,0x45924c,0x145924c,0x492084,0x1268a2c,0x20c75c,0x228e794,0x20c184,0x65924c,0x114d258,0x10c258,0x186090,0x10b,0xcb,0x10c268,0x114d268,0x59678c,0x35d1458,0x4926d8,0x10f,0x27975d0,0x334d258,0xc3,0x37,0x3b,0x1f,0x43,0x147,0xc7,0x1860e0,0x223,0x7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 9 #[0x1fc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 7 12 #[0x2fb5fb57b7bb9dbbebdf3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 22 15 #[0x85b5176a2ad479aa5d557aaab557aab3958bcb2f96572cf65a74b5f101fa,0x117d227a0bf4cae9add353a]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 1 11 #[0x5f9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ i t, at4 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 1 0xdcd374eddbb76eddbb56ed8d3738dcd2766dd3b74edd3b74edd3b562dce376e69bb76cdcd3634dce1a3cddbb66cd8db738d9bb634dccb634d4f9cd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 1 := (wideChunkSafe sound4 g3_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x274e9d3a74e64e234e9d5274e9ce1c47353a754713a3529ce27506cd264b3254b4b29cc048f0c3b2753b94e9d3a74e653b04e9d3b94e9ce244e8d3a74e70e234e713b056698c890ca43290ca2387e5dd13adcd374eddbb76eddbb56ed8d3738dcd2766dd3b74edd3b74edd3b532dcd376e69bb76cc1bb634dce1a3cddbb66cd8db738d9bb634dccb634d4fb090c1d348ec21b10084e74e9d3a74e653b04e9d3b34e9ce1e4e8d3b34e9ce1c469ce27469cd315320f496518f425ef9d3a275a34acd2b34c4d3034ad5ab34c4d304268d9a50a181a3cc15b056c10ab5b21d495d156c158f4bba2733a74e9d3a7329d1a74ea93a74e653a3569d39c3c9d1a94e713a84e98da5911e3258a920227861d13ae1c3870c9c3270fa33878e194064e1a4664e1e32bce1a3874e9f3a68c97890e1178262022765dd139e1c3870c9c3270f9c3878e194064e1f3864e1e3270d1c3c74e1b3668c977e01f177a61e177659d139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0xe243870e203864e1f3870e193890ca23868e193864e1f4680e1f4068ccc98e263899724327e95e139dd1b74eddbb76eddbb66ed91b74edd1a7b4dd3b738dd3b756dd3b632d8e376eddba36c7dbb646dd3a354ddbb56ed91b74f6db3646dccb550dce1f987eb1a94ae3b40084e74e9d3a74e7139f4e9d3a74f68e584e8d3da4e9cca7349d01c3e9cd19b332c55672d54664fab3c2751a3468d5a33e8cfa3468d5a33ec0fa946691a6467d1d7507d1aa3ea4d16995aa97953a2ae7a95e13a9dca74e9d3a738718274e9dca74ee4e27469d3a7329d1a7389d82762c68d3654594ca91193f2eec9d6e69ba76eddbb76eddab66c69b9c6e693b36e9db9c6e9dbab6e9db196c71bb734ddb9a6cddb1a6e70d1e6eddab76d35b9c6cddb1a6e65a9f6e658516141a4a570d8004273a74e9d3a732718274e9d9a74ecce27469d9a74e6539a4e713b04e68ca9a67a7b296aa11e7d49d93ad1a566959a627d81a56ad59a607d821346cdb136c0d1e60ad82b5ec15ada3427ae953a0ad7a5dd939 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 6 0xc0713dac09f027c09f027c09f020c09da9fc0730603983060c07301cc09ce396f83060c18301cc09dbe0c18301cc09dab6c0730196b81ba36ac0cbf3330cd141218004293a7b49d3a74f68e27b48d3a74e9d39c4e8d3a74e7139f466539f4e69333bcce633a6aa43f7ea5f13adcd374eddbb76eddbb56ed8d3738dcd2766dd3b74edd3b74edd3b562dce376e69bb76cdcd3634dce1a3cddbb66cd8db738d9bb634dccb634d4fb07ec1eb4acc29317484f870e1c4070ca43898e1c3864c9938e4d1c3270c9c4ca0c9c729901a32fef3898e28dc90c9fad7a4e7660d8e366cd9b5b6cd5b3560d8d3638d8e3638d8e5baed8cb56064f3638d9b356ad5b1a6aa1b1a6ad9ab66ac1b2b6ad95b5616d8b560d58304299fdfac9a85774c00213e1c387101c327131c3870c99327199a3864e193868e1938a93203464f17bce2aa29f7649e7cf5e939 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 22 := (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (wideChunkSafe sound3 g2_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 22
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 7 0x13b94e9d3a74e653b04e9d3b94e9ce27728d3a74e70e234e713b056c0c9528c89321ec85b80c5c013adcd374eddbb76eddbb56ed8d3738dcd2766dd3b74edd3b74edd3b562dce376e69bb76cdcd3634dce1a3cddbb66cd8db738d9bb634dccb634d4fb02ac08b41cc05310a84e74e9d3a74e653b04e9d3b34e9ce27668d3b34e9ce1c469ce27469d8195250f106434f095e10980275a34acd2b34c4d3034ad5ab34c4d304268d9a50a181a3cc15b056c15af5a488905c31688580cb802733a74e9d3a7329d1a74ea93a74e653a3569d39c4ea91a94e713a84e98da51e386a518903a20460013ae1c3870c9c3270fa33878e194064e1a4664e1e3270f1a3874e9f3a68c97162849710603a2025c0139e1c3870c9c3270f9c3878e194064e1f3864e1e3270d213874e1b3668c970c14217066011702580139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 7 := (wideChunkSafe sound2 g1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 7
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0xe1c3870c9c3270f9c3878e194064e1f3864e1e3270d1c3c74e1b3668c970c14217066011702580139 = true := by decide +kernel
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
end BudgetB8U4
open SixInputPrefix MorningSuffix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checkedFloor (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (sampleTarget i)
  obtain ⟨b,u,hbu,run⟩ := initial fan rep
  have binary : 8 ≤ b := by
    by_contra! small
    have chk : Matrix.binateClique (rootState 7 u).words [12297829382473034410,17361641481138401520,18446462603027742720] (rootState 7 u).bin = true := by
      change Matrix.binateClique roots [12297829382473034410,17361641481138401520,18446462603027742720] 7 = true
      decide +kernel
    exact Matrix.binateClique_sound chk ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  have drop := checked_chain_bound (r := 0) (xs := [32,36,38,54,62,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [32,36,38,54,62,63] := by decide
  have inv : 2 ≤ u := by
    by_contra! small
    have choices : u = 0 ∨ u = 1 := by omega
    rcases choices with h|h <;> subst u <;> norm_num at drop <;> omega
  by_contra! low
  have possibilities : u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases possibilities with h0 | h1 | h2
  · apply BudgetB10U2.sound0 0 (rootState 10 2) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
  · apply BudgetB9U3.sound0 0 (rootState 9 3) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  · apply BudgetB8U4.sound0 0 (rootState 8 4) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
end PEqualNP.Outside.V_meta_130678__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_130678__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147477515578902536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147477515578902536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_130678__k13.witness, by simp [PEqualNP.Outside.V_meta_130678__k13.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_130678__k13.checkedFloor
