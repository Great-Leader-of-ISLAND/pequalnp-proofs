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
namespace ExplicitSingle
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity

def checkRows (s : State) (w x p y q : Nat) : Bool :=
  decide (s.words.Nodup ∧ s.bin < s.words.length ∧ w ∈ s.words ∧
    full.testBit x=true ∧ full.testBit p=true ∧ full.testBit y=true ∧ full.testBit q=true ∧
    target.testBit x ≠ target.testBit p ∧ target.testBit y ≠ target.testBit q ∧
    target.testBit x = target.testBit y ∧ w.testBit x ≠ w.testBit y) &&
  s.words.all (fun t => decide (t=w ∨ (t.testBit x=t.testBit p ∧ t.testBit y=t.testBit q)))

theorem checkRows_sound {s : State} {w x p y q : Nat}
    (pass : checkRows s w x p y q = true) : ¬Possible full target s := by
  simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨nd,card,mem,hx,hp,hy,hq,xp,yq,xy,wdiff⟩,agree⟩ := pass
  have senseX : Sense full target s.words.toFinset w x :=
    ⟨hx,p,hp,xp,fun t ht ne => ((agree _ (List.mem_toFinset.mp ht)).resolve_left ne).1⟩
  have senseY : Sense full target s.words.toFinset w y :=
    ⟨hy,q,hq,yq,fun t ht ne => ((agree _ (List.mem_toFinset.mp ht)).resolve_left ne).2⟩
  have mark : Binate full target s.words.toFinset w := ⟨x,y,senseX,senseY,xy,wdiff⟩
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,_,marked,total⟩ := run.binRun.markedColor
  have used := marked w (List.mem_toFinset.mpr mem) mark
  have bound := small w (List.mem_toFinset.mpr mem)
  rw [List.toFinset_card_of_nodup nd] at total
  omega

def check (s : State) (code : Nat) : Bool :=
  if code % 4 = 2 then
    let v := code / 4
    checkRows s (s.words[v%16]?.getD 0) ((v >>> 4)%64) ((v >>> 10)%64)
      ((v >>> 16)%64) ((v >>> 22)%64)
  else SixInputCompact.packedHint s code

theorem sound {s : State} {code : Nat} (ok : check s code = true) : ¬Possible full target s := by
  unfold check at ok
  split at ok
  · exact checkRows_sound ok
  · exact SixInputCompact.packedHint_sound ok
end ExplicitSingle
namespace BudgetB10U2
open SixInputPrefix SixInputCompact MorningSuffix
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 175 then
      decide (next code = some t) && wideEdges book next width ts tail
    else ExplicitSingle.check t (book.symbols[code-175]?.getD 0) && wideEdges book next width ts tail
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
      · exact ExplicitSingle.sound cut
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
def book : Codebook := ⟨[],#[0x2692084,0x375c70c,0x155c70c,0x3186090,0x37da690,0x334d268,0xf2ca68,0x70c184,0x3f7c70c,0x278f34c,0x27975d0,0x153,0x14b,0x30b,0xa7,0x143,0x10b,0x27,0x107,0x97,0x187,0xab,0x4b,0x47,0x53,0x57,0x207,0x163,0x35d1458,0x313,0x18b,0x113,0x2b,0x33,0x63,0x20b,0x338e690,0x9b,0x303,0x8b,0x213,0x283,0x323,0x123,0x223,0x193,0x12b,0x32da690,0x8f,0x17,0x87,0x318410c,0x2eb2884,0x70ca68,0x5b,0x147,0xb3,0x133,0x1b,0x1d5c70c,0x37,0x35d30e0,0x375c72c,0x72ca68,0xc7,0x293,0x28b,0x2f,0xa3,0x117,0x93,0x3f7cf2c,0x355c70c,0x334d258,0xf2c984,0x10e6912,0x10e690e,0x125870d6,0x10e794e,0x145a6912,0x145a690e,0x18734e2,0x92eeb0e,0xc3,0x125870d2,0x67,0x124f5d0a,0x124f5d0e,0x124f7d8a,0x124f9e0e,0x3ffa690,0x20f5d0a,0x20f7d86,0x20875d0a,0x20f5d06,0x10e690a,0x20f9e0a,0xa2f9e06,0x124f5d06,0xf,0x10f,0x4f,0x20875d06,0x37d8690,0x20f7d8a,0x20875d0e,0x20f5d0e,0x20f9e0e,0xa2f9e0a,0x11b,0x10e794a,0x20fbe8a,0xa2fbe86,0x124f7d86,0x2eb28e0,0x228f7d86,0x20879e0e,0x28a79e0a,0x124f9e0a,0x375c60c,0x243,0x145a690a,0x92eeb0a,0xe2ca68,0x127,0x20879e0a,0x70c268,0x26920e0,0x20f9e06,0x28a79e06,0x26928e0,0xa2f5d06,0x1f,0x20f7d82,0x124f7d82,0x10e6906,0x20fbe86,0xa2fbe82,0x20877d82,0x114e6906,0x124f9e06,0x124f5d02,0x28a79e02,0x114e690a,0x20875d02,0x31d30e0,0x65b185a,0x183,0x75f1856,0x18734de,0xa6b185a,0x65b38d6,0x28e3185a,0x65b1856,0xa6b9a56,0x26db1856,0x2692884,0x3186890,0x145860c,0x375860c,0x60c184,0x37da684,0x145a6906,0x92eeb06,0x20f5d02,0xa2fdf02,0x60f1d06,0x31d060ca,0xa2f5d02,0x65b18d2,0x65b1952,0x314c690a,0x186a6906,0x92e6906,0x65b185e,0x10e7946,0x31d060ce,0x228f5d02,0x10eeb06,0x26db38d6,0x65b1956,0x10e691a,0x20f9e02,0xa0f1e06,0x125870ca,0x10eeb0a,0x75f1842,0xa2f9e02,0x18734c2,0x269020c,0x314d268,0xa0f1e02,0x125870ce,0xa0f3e82,0x28871e06,0x28871e02,0x20fbe82,0x20879e06,0x20879e02,0x289072d2,0x92e690a,0x289072ce,0x6b,0x114e690e,0x75f38c2,0x114c70c,0x334c70c,0x375cf2c,0x314c690e,0x27871e0,0xcb,0xd3,0x3b,0x73,0xe3,0x377cf2c,0x1258690,0x3758690,0xeb28e0,0x28b0f2ce,0x65b5956,0x209070d2,0x692084,0x3ffaeb0,0x30d2690,0x35d2690,0x125870c6,0x338c75c2,0x10e6902,0x20f1e06,0x20f1e0a,0x20f3e86,0x20871e0a,0x20871e06,0xa0f5d06,0xa0f5d0a,0xa0f7d86,0x28875d0a,0xa0f9e0a,0xa0f9e06,0x28875d06,0x114e794e,0x338c6582,0x18734c6,0x28e31856,0x90e6b0e,0x90e6b0a,0x114c690e,0x114c690a,0x228f5d06,0x90e690e,0xa0f3e86,0xa0f3e8a,0x90e690a,0x20873e86,0xa6b38d6,0xa6b1856,0x28b0f2c2,0x35946582,0x209070c2,0x120f5d06,0x289072c2,0x289072c6,0x28927ac2,0x75f185a,0x60f1d0a,0x65b38da,0x20f1d06,0xa6b9a5a,0x318475c2,0x3184a682,0x31868e02,0x31846582,0x39a4a682,0x14d334de,0x31866d82,0xa0f1e0a,0x28871e0a,0x65f1856,0x26b9856,0x318c6582,0x31946582,0x6db1856,0x186a690a,0x65f185a,0x26b985a,0x338e6d82,0x124f5f0a,0x20f5f06,0x20f5f0a,0x20f7f86,0x20875f0a,0xa2f5f06,0x124f5f06,0x20875f06,0x10e6b0e,0x10e6b0a,0xa2f7d86,0x10c690e,0xeb0a68,0x27971d0,0x20f1d0a,0x20f3d86,0x20871d0a,0xa2f9f06,0x20871d06,0xa2f1e06,0x35966d82,0x3db46582,0x124f1e0a,0x124f1e06,0x208734ca,0x209070ce,0x20877d86,0x20f3e82,0x20873e82,0x18734da,0x33da690,0x10e6d0a,0x2090e68e,0x60c190,0x65b1852,0x20f1d02,0x18735da,0x20f1e02,0x20871e02,0x355860c,0x37da68c,0xa2fdf06,0x330c690,0x208734c2,0x64f1952,0x2875d02,0x18686906,0x228f5d0a,0x31866d86,0x334d4d06,0x334d4d02,0x26914586,0x70d2586,0x70d2582,0x26914582,0x75f1846,0x35d124c6,0x318475c6,0x35d124c2,0x20f3d82,0xa0f7f82,0x20f5d82,0x10e6946,0x10c690a,0x20e7d82,0x35d20846,0x35d20842,0x334c1846,0x334c1842,0x69020c,0x310c290,0x18775de,0x35d124ca,0x37d924c6,0x39e124ca,0x145a6902,0x120c758a,0x125870c2,0x209070c6,0x209278c2,0x338c75c6,0x37d924c2,0x32da78d2,0x35966d86,0x20f9d06,0x124f1e02,0x10e7942,0x92eeb02,0x31868e0a,0x31868e06,0x334d8e0a,0x334d8e06,0x334d4d0a,0x375d4d06,0x3b6d8e06,0x375d4d02,0x114e6946,0x114e794a,0x220c5902,0x114c794a,0x14e794a,0x286b1856,0x319464c2,0x28e070d6,0xa6870d6,0x3184a686,0x65f1852,0xa6b1852,0x26b9852,0x6db10d2,0x28734c6,0x20f5d86,0x20f9d0a,0x268515c6,0x115e684a,0x26911586,0x115a690a,0xa6b184e,0x39e124c6,0x318465c6,0x70e8e02,0x70ca682,0x114c60c,0x124c60c,0x314c70c,0x31d2690,0x39e20846,0x31d060c2,0x39e028c6,0x28f9e0e,0x334e0842,0x314c6902,0x12d870ce,0x2875d06,0x334d8e02,0xa0f7f86,0x10ee90a,0x20e7d86,0x2690a682,0x1458690,0x35d02846,0x310c6d86,0x20f1e0e,0x18734d6,0x314c60c,0x39682846,0x287968a]⟩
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
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x400c06c0080c801801001001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0xe0180d80601980101b002a00e808036806036003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 2 0xa0380de0200d = true := by decide +kernel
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
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x2005bf0052a8ea390081dc0000c80180002e1aa9b62869f6a9bc48721a86863b7a0681cba81cbad0ad2bdb2418eceb7adf2eadf2eaf6c904f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x1a00fe0f83e0f8290f800b21be0f83e0f83e0206803a0200dc0201900c05e0000c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x1f07c1f07c1487c00a02df07c1f09825f10360480e920080065e9240a07940480e062002400e03a9c952daa700a0303bc0200d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x100800e801e03819e0180d03140d01ba0200eb00980300e001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 4 0x2deb3a06bc2de8181c06436b7ade1b620580f881408019881207819 = true := by decide +kernel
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
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x6c9126c9b26c9b26c9b26c90a875b26c9b2301b2434c6381b26c9b26c8e0434c0358eb6c9b24290d428fb358aeebd0e439368d10e4390e6bd0e0c76f5bd6f5bd6f5bd6771d785bd6f5be336bd6f12b192de8eaa7189c11845e872a717a1ab2c5e7045e97aa71721a9a22a9f23a3c21a67a1a86a1a86a1a74a068aa1467a1a7019e75a1a86a1a6021a8920600a22869c08921a86bd6f5a146b21a6321885a0a67a06681a3b7aceb7ade9d2de74b28b799ec9b42b7a06002ced0bd69f2bcca18cf5a749f23ab79d245ede81a067e3d600ade8180097a0667ade81bd681bd6d0ad2bdb2434728ca328ca328ca1f6cc32aca328ca18a891e4ca3287da1c7032870224ca328caa1cca98aca32ecb32a67b287d9f66817b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0xdfc68e3a54e34780335f1980e18e6c03a6c9b26c9b26c8726c9b26c9b00a9b21c25728ca328ca328ca1f6cc32a67b2870328ca18a891e4ca3287da1c7032870224ca328caa1cca98a702f2ca1c0cbb2cca99eca1807d9a07d9a0707b4dd00d1db7e022551d4731c063cdf8069538cd780a0fe006f5bd6dfbd67db5f1bbd6f5bd71b46af588f86a1aa9a1ad8a1a7daa6f121a86804872a686a1c86a1a2ce1a0121a86a1a86a1a7da2a8519e869c086a2486a2486a1a7d9e688a1a6022486a1a7da1c7aa1885a146b21a60214629f6681ac759a3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x8721c8721c81ade7d9a0871f68721c871ea7fa3a7da1cf5a507da1c681f67aa1c7da0681800871f6701c054f7467b7489374dd374dd1f6f03b867b747037462b748937462b74679f668a1c70374dd1f6873b86b374703bceebb867b74601f6681f6681b7ca328ca18aca224ca3287db30cab28ca3287da1cca9acca32860328629f668a1c7032870224cbb2cca98aca1f67d9a05ee1a67a1a8921a86a1a869f68aa1467a1a7021a62a1a8921a62a1a891f668a227021a869f6872146b21a7021885a1467a1a6020a679f6681b7df812ed38c0335e05045a8340875df30150d4d20c0a90d4350d4350d4350d0250d435bf43637435664340443459cb7e7db7eca006dd47a04054 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x3e0f83e0f83e0a401d01a90893e0a401af801921be0f83e0f83e0347e0a401aa0a9005c72a4290a4290a42912148225700b7adeb7adeb7adeb7ae408fdeb0e5946519465194650fb6619565194650c5448f2651943ed0e3819438112651946550e654c5651976599533d94790fb2e36f5bd6f5bd6f5bd675bd0340d785bd6f028074356f5bc59c350d4350a54dbf6c50d6fd12435b1449bf435a1448fb6fd537090e4350d4350d8f90e4350a0090d434a4c350d4350d33cfb4550a31d0d3810d3190d4490d4490d3a5124ccfb3450e3810d381124350d3ed0e428024350c42d0a33d0d414fb347f67d9f8819f47d9f4689f6891f47dbd67f9f47d9ea7d1807da24689e47d1e67d9fc7e9f4701f8891f8009f67d18e7d1807d180601a2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x3e0a402ea429108a900a02ca4290a424726290256abe496098092531f2504babde09006a04932402812e6093d723c8cf5c72debd6f5bd6f5a7c873d62462a72a0952daa70180784b8a9e95280a71c40582012fd4e7adeb716457adeb7ad08911eb0e50181cac016f8032 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x329b21c9b26c9b21c9b26c8726c870209b21c893262969d268139b26cada6c9d01f26845ca19eca224ca328ca3287db30cab28ca224ca18a8932889328891f668a1c8932a679d2ca328caa1cca9c0ca1c0cbb2ccab287d9f6681adca19eca224ca328ca3287db30ca99eca1c0ca224ca18a89228ca224ca2247d9a2871c0ca328caa1cca98a702f2ca1c0cbb2cca99eca1807d9a07d9a077f740c290a42900c62c43b40c2dac401c5804bf83e0f83e00a822f83e0f8290a700c95290b6a90a729006a900b8d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0x10d4350d4350d4290d54c1c54d0d5990a0390d8084fd214852148521415201c8e54852148521485200d5216f8094818fc6500c6e95305bc40d943ec0b6e90b4390b54c1b0d32a2cd29ca40c4a20f290a4290a4290a0a90fd2b00d290a4290a44a08949f27290a402e3466c0d26c9b26c9b26c9b21c9b02c9b26c2062a72545a29cfc3ea0c84b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x2b2c83e04adac3c261084b850e475530810d0512f4341e0c10d4350d4350d4341f4350d4365854dbd435664341343459fe5765256049ba8f50d4741e0bf1621da5b6140721307425f60d75d0d0412f4360c4353406c34c071ea16a9a1685aa685caa86a2e67a6901bd685c04a9a1a9a222a98dca9a1a07a5e86831 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x8699e86a1a86a1a869f68aa1467a1a7021a8698a8921a869f668a228519e74a1a869f6872146b1c0862168519e869807d9a07d9a068f28ca328ca328ca1f6cc32a67b287032862b28ca18aca1f687224ca99e74b28ca1f68732a6b1c0cbb2cca99eca1807d9a07d9806661b86e1b86e1b86e1b86d918761b44a1b86e1b44a1c3a59486e1b86e1b38194300d63ae1b86d9586d953ecd62bd0dc370dc370dc370dc36c8c3b0d9c10dc370d9c10d9c06043867b2b0dc36c8c372e436c8c36604b87d1ea552034350d54d0d6f90d54d0d5990d54e047c90d54d0d805534391d1a50d4350d4350d4290d4350d96d0d435660610a6204fd2148521485214152021089485214852148520175214894e5a18f141a103ae8682d0621a9a056 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x86a1a8922486a1a86a1a679f68aa14679d28698a86a1a62a1a7da228519e74a1a869f6872146b21a7021885a146798075a1a601f6681f6681c18699e86a1a86a1a869f68aa1467a1a7021a86a1a869d2891f668a228519e74a1a869f6872146b21a7021885a14679808399e8698068edeb7adeb7ade81846b7aceb7a06bc2de8183a0cc3686ade892deb78dbca328ca328ca3287db30cab28ca224ca328893287da1c8932a679d2ca328caa1cca9c0ca1c0cbb2ccab287d9f6601718721c8721c81ade7da1c7d9a0871c08718e871f668ade7da1c701c07d9a067bd6941f6871ac7d98e601d6871c07fa3a8199e871807d99e679c19b26c9b26c9b26cb7ace871d29b26c9b26c67a6c871a0b3a1c749d29b26c6b250af21c7499ef5aa2871c09b2de9b171b3adea9adec9c10872a6bc2de86a0667acaa425ea9a1a9a222a98d186a1a8921a86a1a8699e7da2a8519e74a1a8698a86a1a7da1c8521a7021a86a1e872147021a7021885a146021a7d9a07d985 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 3 0xca328ca328ca3287db30cab28ca224ca328893287dbcaca99e74b28ca32a8732a703287032ecb32aca1f67d98059edeb7adeb7adeb7ace81af0b7a061103486ade8689fe140086a1a86a1affa1a8699e86a1a86a1a86bfc8721aa9a1a86c7c8721a851aca9a1a6021ac998ca9a1c8715d = true := by decide +kernel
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
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x21a67a1a8921a86a1a86a1a86b488aa1467a1a7021a6799e7921a8921a8921a8921a8921a8934868a227021a8699e86a1a82a5e67a1467a1a7019e6421a86a1ed2a146b21a7021885a1467a1a6020a67b4868293869d2701ca86a1a74a1a869d286ade74a1a869d274a1a86a1a86a1ab780a8aa1474a1a74a1a74a1a86a1ab7a2286a248921a869d28522074a14869d287b468518a86a0ab7a2581ade8180a8ab4481a7c819a081b26d0a0686aded0aec81a1497a06679f694a066828e87a1aa2a7c8621485a0667af47e9f68519ed0206021c18699e86a1a86a1a86a1a869d281a2a8519e869c06799086a1a8698086a248180288a1a7022486a1a6297e01a1a86a14b7804869c06799086a1a87a888517e869c2862168299e819a090e06b7a0686a069f2066820681802a232681a2281ade81aec81a1497a06679f694a066828887a1a8199ea227c85216bd1fa81a06799a3cc99ecca24ccb32ccb32ccb327db3ecd19ecc9c0cc99e679e4cca24cca24cca24cca24cca247d9a2889c0ccb3267b32cca0acf19ecd19ecc9c067990ccb32cea1ccd1accc9c0ce336cd19ecc9808299e7d9a0a4f2867b2889328ca328ca328ca1f6cc32a67b28703286799e00328893288932889328891f668a1c70328ca19eca328ca328caa1cca9acca1c0cbb2cca99eca1807d9a07d9a089606b7a0686a069f20668206c9b24819f87e222b7b24bb21497a0667a067da52819a087a1aa22889f21485af47e967 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0xa2a2ad11f6871f6d93627da1a87362d81f6601f68525e7d9ac7da1c7d9a0871f60321e869f66b21885216a2a067d9f67d9a07da14679f67d9ea72e1a04a1a86a1a86a1a86a1a7da2a8519e869c086a2486a2486a1a7d9b488a1a6322486a1a5f97e0421a86a148719c869825f9de86a1a87a1c6721885a145fa1a602146b1f66817e64243892248922489224602247aa248900e89224891807017e5e9be8922460224c09ea701ea6b1ea6d3024fe1c8721c8721c8728ad79f60321c7da1c8719c8721c8921c7db5c7d99c8721c629c08721c8919cc09f6949f68719c7da1c6728a871fe8ea8aa128a7d9d27d99c7f61a67a1a8921a86a1a86a1a869f68aa1467a1a7021a6799e5c21a8921a6b2246fa1a8921a891f668a227021a869f68699e86a1a87a1c851ac70302869c0862168519e869808297e7d9a09375467b5489354d5354d5354d5352d6b5667b547035467a245cb54893548935489354893548935268b5870354d519ed53548635467b5667b547019e64354d5356d63566b35470218d535667b546035268352682938699e86a1a86a1a86a1a869fad421467a1a7021a67a247921a86a1a8921a86a247ea227021a7022486a1a5fa1a86a148817e8519e869c06799086a1a87a3a851ac869c281a168519e869808299e7e9a09fe1a67a1a8921a86a1a86a1a86b4c86a1467a1a7021a67a247921a8921a8921a8921a8921a8934c68a2267a1a8699e86a1a8522067a1467a1a7019e77a1a86a1ed3a146b21a7021885a1467a1a6020a67b4c68293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x10e7091503d0e4d90e6fce07010e6fdbd439b1381be6850e3ed2a4390e4390e43936438d64550e4d80b4390e3ec064d9474d90e4390e038dbd98cf59912598cf5996659966598fb5c5c333d663816633ccf0356644966449663591237d6644966448fb3450e3816633d6670ccf598e033cc85996670d0e70cd638181598e0711aa70ccf598c03ecd03ecd052711445114451144511444fb4390533d113811133d123c9114451144911444fb33d113811138112445112fd1144505438d0414cf444e033cc8445114950e414d6444e13fd20414cf444c0414cf3ecd033cc85136ae137406016e0a94a237e60b80a237edf342dea88a2014a228895378a2288a2282dda88a1374a2282a3b72dc28aa2284a2288dba88a11b6da1c0da1c0da368da368da368da1c0da2248cb6cda1c070170da1c0da1c0da1c0da18cda180851ac671beda368da3687036870368891c0c0b68da36a74b68892328536a67b68602327d19c95e1a67a1a8921a86a1a86a1a869f68aa1467a1a7021a6799e7921a8921a8921a8921a8921a891f668a227021a8699e86a1a8522067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a679f6682938699e86a2486a1a86a1a86a1a7da2a8519e869c08699e891e486a2486a24869c086a2486a247d9a2889c086a1a5fa1a86a148817e8519e869c06799086a1a87a1c851ac86982862168519e869808299e7d9a0a4e1a86a1a86aa686a1a04b6486a1ad9aa686a1a86a1a86a1a86a1a629f6872a68698cd821a892cc86aa6869c08721aa9a1a8721a701a3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x8699e86a2486a1a86a1a86a1a7da2a8519e869c08698a86a248698a86a247d9a2889c086a1a6297e0a21a86a14871a0869c06799086a1a87a1c8517e869c0862168519e869808299e7d9a095e1adfa1a86a1a86a1aa9a1a86bb4e121a8682686aa68698c86b7e89380deb62dea1a868225ab7886a1ab321aa9a1a6301886aa686a1462aa688a867566ecb7ede8205aa1aeb328e6016dd2168ea1485a8a7da1a090c38699e86a2486a1a86a1a86a1a088208aa1486a1a5fa247921a8921a8921a8921a8921a892886d222892146b1d286a1a5fa1a86a148817e8521a5fa1a86a1ea2014851ac86a1885a146b21a82a889ae1a67a1a8921a86a1a86a1a86bac8aa1467a1a7021a6799e5c21a8921a8921a8921a8921a893ac68a227021a8699e86a1a853b067a1467a1a7019e6421a86a1eeba146b21a7021885a1467a1a6020a5fbac68293e799ee7a24e7b9ee7b9ee7b9e7dbaae819ee79c0e799e701d6e7a24e7a24e7a24e7a24e7a247d9a2ea1c0e7b9e67b9ee79f6e999ee819ee79c067990e7b9e87a1ce81ace79c0e93a2e819ee7980e717e7d9a0a4f7e86b7ee437ee6a54b339886b5088aa6a2a829b3962a61cdfa1ce521a872509f26c5aa1a07b92dfa1adfb90e3a54b338c8aa22a9818d7b46e2917 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x10d33d0d33d0d4350d4350d434fb4550a33d0d3810d3150d358bf3090d3150d33cfb345112fd0d434c52fc144350d3ed0e3410d380cf3210d4350f4390a2fce001d0d3810c42d0a33d0d301052fcfb3413fc350d434d6435124350d4350d3ed15428d6434c0434bf33c144350d434fb4450a2fce06050d358d63090d4490d3590d358fb3cd113810d434fb4c8d6428d6434c6358bd4310b428d6434e1414bf3ecc74ff0d33d0d4350d4350d4350d3ed15428cf434e0434cf435124350d3591237d0d434fb34511434e04490d434fb4c8cf4350d43d0e428d638181434e04310b428cf434c0428d63ecd04730d33d0d4350d4350d4350d40515428cf434e0434cf435124350d4350d4490134511434e04490d434cf4350d4291033d0a33d0d380cf3210d4350f4a50a3590d3810c42d0a33d0d3010533d0134135cbccf4bd124bccf4bccf4bd2f4bd2f3ed7443d2f4bccf448f24bccf448f24bd124bcd6449144bd124bd123ecd1438e04bce04492f3152f33d2f3152f33cfb31d1033d0f31d2f380cf3212f4bd0f4390f3592f4b13743ccf4bcfb3ecd05c79433d9433d946519465194650fb6619533d9438194315942fd943159433cfb3450e34194650c52fc16651943ed0e34194380cf3219465195439952fd94381976599533d94300fb340fb3412bd98cf598cf598cf5991259966599663ed7170d66598bf598cf598c5598cf70cc7598e033ceb59912598d64491459912599123ecd1438e0598e044966599c3439c331566711aa70ccf598fb3ecd04d79e6797e6798a679a26798e6798a5f82a6fbb66299e689a07599e759e45f97e6719c673026799c6398ec098a689a2c217a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x10d4350d429534350d33d0d4350d3ed114350a6c5e3435b16c50d434bf3edb154de24350d359664350e4350d434b3c34cf435124350d4350d4350d3ed15428cf434e0434cf448f243512434c543512434c5435123ecd1444e04350d314bf0510d4350a438d0428cf434e033cc84350d43d0e428bf434e04310b428cf434c0414cf3ecd054f0d33d0d4490d4350d4350d434fb4550a33d0d3810d33d123c90d4490d4490d4490d3150d448fb345113810d434bf4350d429102fd0a33d0d380cf3210d4350f4390a3590d3810c42d0a33d0d3010533cfb34149fd9f67d9f67e2067d1f67d1a27da247d1f67d9f6799b40c1f4819f47d9a06882e7d1c07d99e688007d9a068a887f9f47d99c7d1807da24689e47d1b47d9fc7e9f4701f8891f8009f67d18e7d1807d18060288ca19eca224ca328ca328ca3287db30ca99eca1c0ca19e67800ca224ca224ca224ca224ca2247d9a2871c0ca32867b28ca1f6f099eca99eca1c067990ca328caa1cca9acca1c0cbb2cca99eca1807d9a07d9a0a4f7467b7489374dd374dd374dd1f6f03b867b747037467a24793748937462b748937489374679f668a1c70374dd19edd374ee3be67bb867b747019e64374dd1f6873b85fb74703bceebb867b74601f6681f6682938699e86a2486a1a86a1a86a1a7da2a8519e869c08699e891e4869c08698a86a248698a86a247d9a2889c086a1a5fa1a86a14871a08519e869c06799086a1a87a1c8517e869c0862168519e869808299e7d9a0a4e1a67a1a86a1a86a1a86a1a7da2a8519e869c08699e86a2486a1a8921a869f668a22869c08921a8699e86a1a8522067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a60214679f66826b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x10d3150d4490d4350d3150d33d0d434fb4550a3150d3010d3590d4490d315124510d33d123c90d3590d448fb3cd113810d3150d33d0d434fb4390a2fd0d3010d3150d3150a31d103150a314c75e50d318c53bd0c42d0a3150d31905314fb31d7bc350d33d0d4350d434cf3ed15428c7434e043512434cf434c64351243512434e9449333ecd1438e0434e04490d434c5068194350d4290e3410d380cf4350d43d0e428094350c42d0a33d0d414fb4d70d3150d4490d4350d3150d33d0d434fb4550a3150d3010d3590d4490d3590d448fb3cd113810d434fb4390a2fd0d3010d3150d3150a31d0e31d0d318c53bd0c42d0a3150d31905314fb31d2bc341a435124350d434c5434cf4350d3ed15428bf434c6434cf2fcb843512434c52fd14434bf448df434bf435123ecda444e04350d3ed0e3390a2fd0d384cf3210d2fd0d3150f3390e31d0a2fcce0210d384c53bd0c42d0a2fd0d385052fcfb3d580e7832679e46299e6299e6899e63960679d6629705f9be62972679e468830679d65f99e6d19c67010679de6398a6380662a086396668b086da1c6821c7021c8721c87206b79f66821c7d9a0871d28719e68000871c08718e871c07d9a2b79807d9a06882e871c08721c671fe8e9f66821c7499e64288941f6871f66721c749fe8ea060121c679f6681f6681a072aa78699e86a2486a1a86a1a86a1a7da2a8519e869c08699e679e486a2486a2486a2486a247d9a2889c086a1a67a1a86a0a9799e86a1a87a1c851ac869c0862168519e869808299e7d9a090e1a67a1a8921a86a1a86a1a869f68aa1467a1a7021a6799e5c21a8921a8921a6b2246fa1a8921a891f668a227021a8699e86a1a7da6467a1467a1a7019e6421a86a1e872146b1c0c0a1a7021885a1467a1a6020a5f9f6682bb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x21a67a1a8921a86a1a86a1a869f68aa1467a1a7021a67a247921a8921a8921a8921a8921a891f668a226021a8699e86a1a8522067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a679f6682938699e86a2486a1a86a1a86a1a7fa2a8519e869c08699e891e486a2486a2486a2486a2486a247f9a28898086a1a67a1a86a148819e8519e869c06799086a1a87a50851ac869c0862168519e869808299e7f9a0a4e1a6799e7921a8921a86a1a86a1a86af48aa1467a1a7019e6421a67a247921a8921a8921a8921a8921a892f468a227021a7022486a1a67a1a86a148819e8519e869c06799086a1a87a7c851ac869c0862168519e869808299ebd1a0b6606dfa0681a06d1206b7a06df98ce037ad8b7cb7b42601f8de2067e31281aec81a0681ade819e60981ea2bcef321481a0602a0681a0681a06818367572867b2889328ca328ca328ca1f6b8b2a67b28703286799e0e32889328893288932889328891f668bca70328ca19eca3287dbc267b2a67b287019e64328ca32a8732a6b32870388cb32a67b28603c85f9f668293871a08721c8721c87206b78367d9a0871c07da1c871a08721c871f6b79f6681a27d9a28721c871a07da527d99e871c0681907da1c68024941f66b21c701f68701c8199e871807fa3a7d9a07d9a09ae2288a2488a2288a2288a227da2a8299e889c08899e88a2288a22892227da22702227022488a2267a2288a0a9819e8299e889c06799088a2292a1c829ac889c0862408299e889808299e7d9a09861a67a1a8921a86a1a86a1a869f68aa1467a1a7021a6799e7921a8921a8921a8921a8921a891f668a227021a8699e86a1a8522067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a679f668293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x8599e85a1685a1685a16859f6f422e67a167021667a247921685a167021685a247da408922e679d285a1667a1685a2e8f99e8b99e859c085a168f21c8b9ac859c081a168b99e859808399e7d9809ae1a86a1a74a1a8921a86a1a86ade8aa1474a1a8921a74a1a8921a74a1a86a1ab7a1a851d286a24869d28926686a2486a248697eb79e6889c086a1a74a14881d2851d286a24749e487ac88518a86a24829d2b798ea761a67a1a8921a86a1a86a1a869f68aa1467a1a7021a67a247921a8921a8921a8921a8921a891f668a227021a8699e86a1a8526067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a679f6682938699e86a248699e86a1a86a1a869f68aa14869c08699e891e486a2486a2486a2486a2486a247d9a2871c0869c08921a8699e86a1a8522067a14869c06799086a1a87a1c851ac86a1885a1467a1a829f69fe1a67a1a8921a86a1a86a1a869f68aa1467a1a7021a679805c21a8921a8921a8921a8921a891f668a227021a8699e86a1a7da6467a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a5f9f66829386a1a8921a86a1a86a1a869f68aa1467a1a7021a67a247921a86a1a8921a8921a7da227021a7022486a1a67a1a86a148819e8519e869c06799086a1a87a1c851ac869c0862168519e869808519e7d9a09fe1a67a1a8921a86a1a86a1a869f68aa1467a1a7021a67a247921a8921a8921a8921a8921a74a24999f668a227021a7022486a1a67a1a86a148819e8519e869c06799086a1a87a1c851ac869c0862168519e601ca869808299e7d9a0b661a67a1a8921a86a1a86a1a869f68aa1467a1a7021a67a247921a8921a8921a8921a8921a891f668a227021a8699e86a1a8522067a1467a1a7019e6421a86a1e872146b21a7021885a1467a1a6020a679f668293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x380e0318e0300e0340e0300c0320c0380d03a4c6318c5314c5319792d82b4b5812c9792c5842bc9a7c429561f2088b62d42a500b0388202c040fc1f07c1f00a5f1521127c1480a1f0098237c1f07c1482c1482cc0c2d5485b5482c14807d482c09afc1480a148520250894852148521417bc0b4a9415014153941389410794109c7ccc12bd6f5a90f5a1cf5bdcf6bd6f5bd6f616ca2048a2014a2280a21bca22f8a22fa42a3089eb7adeb7adeb7ad5053d444a944501445394438944075440846c40a5282a428289290a0a900fa820f290a0a90a0a84a4a88a428ea32880ea86a235e5f282a0a84a0a82a0a82a1282a1282a0a8289282a1284a0a82a09ea6b2827aa8283bd2f4bd2f4bd2f4bd2f4a1cf53d2f4bd2f4a1c9b3d2f4980631d6f4bd286a6c74bd2f4b2c9b22af499e5b19e5c99e761ac5919e751a0579b7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x5214852148521fa5603052148521487e512521480a1415380f4a9412d141539417e1417d5410c89acd9364d9364d936381364d94152032438d63a536359364d9364d9363150e5190e0c5364d936359364d8d643952438f54d94130136438d63594109d51438d64d9414d908c350d4350d4350d4350d3ed15428cf434e0434cf448f24350d434d64490d434fb43912428cf3a50d434cf4350d429f733d0a33cc75e50d3810d434fb4390a358e0434e04310b428cf434c03eccf3ecc04ff4f4a8b4538d3535f60b827cd93656d364d83008d4e5412a2d14e34df50b44ae09b26c9b26c9b0449b26c9b21ca7a1c9521c5a21ca721c69a9ca6a1c178ec9b26c9b26c9b26c9b26c1705a8729c9b26c5fa6c9b26c7026c9b17e87288871ac74a6c9b17e9b26c5fa1ca921c6726ca226c8717e5fa8810aa2871ac672289b2889b211f99c0f99c0f9be6f9be6f9be6873e8f9980f998c603e6603e67021c6826c603e6f9980631d6f9be68726c74be6f9b289b330f499e5b19e0699e1617e5919e589a057a11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x21a62a1a8698a86a1a62a1a6329062a1a8518a7aa1a1ba1a86a1a86a2486a901b22a851d286a1a62a1a86a1a1aa228521a6021a8698a8522062a1463a1a87a900fa14749d2a421a8e603521410d91568903574be439410d10d3edaf505414292f504d63ed413456881203505410790f43541359038090c4290b504d63fe013ed413d4fd3ed1733cfd434c04250186a1a21a81a1ca2223029f6a2288a221497a886b1f6a21a2b440901a88a203a87a1aa21ac81c04852167fc027da88671fa7da2e67a88869c2733850021e87a1a87bfe87b7c87a1a87bfc87b868525e8799e87a5e8737087a5e8521687b2670a5e7d9f687a146b21e8799e6165e97a5e97aa697a5e97aa697a5e97a5e97a5e9798a7da1c97a1e67aa69798c97acc86a1e67aca9b2aa97a1e86a68872ca617850021a8719e8a8668721cffa1c86a228737c8721cff21a9921c67a1c8721c9b22a86a1c7d9a09b21a7005487370871f66726ca0b2670a6c8721c871ac7a61a8aa90ad282a0abaa0a1a88ac6fb21ca421a9928267a82a0a1cb0a2a86a82fe99e9b21a70282afb70a0a6ca0a828723a617f8a9860b73f614b105a8665a310fc1ee5808b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x7e8721ca9c1cf984af8c165987808168591625807c29a1a86a1a86a1a86a1a8687a1e22a8519e869c08697e86a1a8921a86a2486a8888a1a6322486a1a5fa1a86a148817e8519e869c05f99086a1a87a881221467a1a7021885a146b21a6020a5fa886826bedf308df182cb02ccb55b4b20d56c0e03f7706baef9844f8a690621a9a16c5a968591c41a15e1d0b09a268a9c169a268a9a68a9a689a1c105268a9c1270412f5aa69a21caf2165b2165aa165a216592161ca1658a8857971b387081a1c582a6a21f6a2410de36f03a887dad0a21a0a221aa21acb2a50b3a88a204297a886b2a686a687da888e99e86a886b2688718088c0c72ea6702a6a9aa6a9aa6a9aa68727ea9aa6a9aa6871a09e2a6a9980631d6a9aa686a6c74aa6a9a5e9b22a9a19e5b19e5c19e5a17e5919e751a0579cb86a1b01a1a8686e86a1467aa686a1a86aa686a1a86a1a86a1a8698a1a29086a1467aa68698c86acc86a1467aa7024061021b0121b00a1ca99c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x6799e5f99e6299e6899e6399e629be5f98a6f99e689a09998ebc9ca5f97e6719c67088679906718e6398a689a2821708721c8721c8721c81ade7da1c7d9a0871c0871a08721c871f6b79f6871d2701f66819e8721c681fe8e9f6681a259a88941f68717e7d9ac60228871c07fa3a8199e871807d9a068239a9aa6a9aa6a9aa6a9aa6a9aa6a9aa6a9a24872bca9aa6a9adca9be48696c868868696a8696886964869c50a95e59f850021a86a1a2121a86a1a67a1affa1adf21a86a1aff21a86a1a8699eb321aa9a1a8685486aa686a146b2a68523a86a146b2a68698059a82706a6a9aa6a9aa6a9aa61daa6a9adc14a1ac421aed21a2121ab6a1b0a21a1b96109903a4290a4290a407e1da90a4290a4290a4050a4290a0b1009bb4a0adaa0c28a086ca0c26a08824aecea428220a0687282684210928308a827d87c202a6a09f6b42826828286a826b2ca942cea0a8213a5ea09aca9c2086a826b2687da828e99e869fa67a68871808ac1e846a6a9aa6a9aa6a9aa6a987ea9aa6a9aa6a9adc1321a58a1ac821a1ea1a08a1ab6a1ac79eeb612b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x4390e4390e4390e5d9783ed0e3ecd0438e0438d0340b84390e438f53ed783ed0e304e03ecd033d765dcfb438d03ecd034582438e0511283ed0e2fcfb358c06050e380ff4757633d0e300fb2fcbf4d70d33d0d4350d4350d4350d3ed15428cf434e0434cf435124350d4350d448fb34511428cf3a50d434cf434cf4350a440cf428cf434e033d0d4350f4390a3590d3810c42d0a33d0d3010733d0d30135cbd2f4bccf4bccf4bd2f4bd2f3ed7443ccf4bce04bccf4bccf4492f4492f4bd124bcfb4391243ccf3a52f3152f33d2f3152f33cfb31d1033d0f33cc74bce033d2f4bd0f4390f358e04512f3812c4dd0f33d2f300fb33cfb30162d99664491259966599665996633cfb5c5c333ce9598cf5996659966449663ed0e70ccf3a566598cf5996670ccf598e05996670d0e70cd6598e0711aa70ccf300c8598c03ecd03ecd0487665996633d6633d6659966598fb5c5c333d663816633d6633d125991259966449663ed0e381c333ce9598bf598cf598c5598cf70ccf31d66599c3439c3358e045166381c46a9c333d66300fb340fb3413ffcdf37cdf37ccc07cce07cdf3439f47ccc67cdf3319f343936449f37cd0e4d9f3301f33010e3413633d987a4c52d8c5054bf378c5118c55f0c72bceaf01c0631c0601c0681c06019060180701a07498c7018e6299e602f25b02cedb026f2f2be30857934ca328ca19eca19eca328ca3287db30ca99eca1c0ca18aca32862b287da1c74b2a6798ebcb2862b286297e2332862b28679f668a1c68328ca32a8732a5f9c022b287032ecb32a67b28601f6681f668275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x10d33d0d434cf434cf4350d4350d3ed15428cf434e0434cf434cf4490d434d64490d434fb34511428cf3a50d3150d33d0d3150d33d0a31d1033d0a33cc7434e033d0d4350f4390a358e0434e04310b428cf434c03ecd03ecd058b0d435124490d4350d4350d434cf3ed15428cf3a50d33ccf1210d4350d3590d4490d3ed11428cf3a50d434fb4c8cf428cf434e04350d43d0e428d638114434e04310b428cf300c8434c03ecd03ecd04eb0d33d0d434cf434cf4350d4350d3ed15428cf434e0434cf434cf4490d434d6448df4350d3ecd14450a33ce9434c5434cf3ecd14c8cf428cf31d0d4350f4390a358e06050d3810c42d0a33d0d300fb340fb34149d4d533815354d5354ce04393f54d533815354cc63015354d12438d04d95354cc054d534393654d534bd364553433cb633c4833d2d2ccb233cb1340af3bf533015354d5354cc054ce054d534393f54cc63815354d0e31d3c54d534393654cc054ce0438d04d8e945534314b6314b82fcb231447314b131caf3ab0d33d0d434cf434cf4350d4350d3ed15428cf434e04350d358bf4350d3ecd14450a33cc75e50d3150d314bf11d0d3150d33cfb3450e3410d4350f4390a2fce001d0d3810c42d0a33d0d300fb340fb3413ff01c0601c0601c0681c060180601c0681c0631c06398a67980bc96c0a170c0964bc962c215e4aa1c8721c87318f39f6871f66821c8721c639f6f39f6871d2701f6871c0681d6f5a507da1c6b1f68718c701fe8e9f6c61a25b1a2969b459160589a2579a25c1f3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x5bd0e3413e5bd0e341775bd0e341285bcff3410e5bd7a34153438e05bd6f5fd035bd535bce05bd67821bc5be075e16f4350333d650e02d4be1b449534356f3a534446064370e4390e4390e439035bcfb438fb3410e3810e31d0e3ecd15bcfb438e0380fb340cf4390e31cce12cfb5bcfb438e93404a3eccf34579438e0511283ed0e2fcfb2fcc03210e380ff4750333d0e300fb33ccf5136f4f9675bd535bd0e341295113e5e91d5bd031256f5bd03821925be1e5e16f4350333d655112f86d1254d0d4d111818bdfd9f67d9f67e2067d1f67d1a27d99e7d1f67d9f67d2067d1f66799e7d1a2639f4689f6a21fe7d1f6671f47998c821f6679f47d9a07f1fa7e18e7d98a7d2027d18e639f47d9a08ba1b86e1b86e1b86e1b86e1b3021b449918761b3021b86e1b86e1b380e086cc031a1c3ee1b86e1b86cc086cc03190486d12645b03021b86d913a61b4494486d9133ccf3e8fb33918449124491244912301123a512448c844912448c0380e92fd12448c0449143a512604c0448f5448f53d5142a76f40d0d40d3e40cd040d935be1a40cfc3ed6f5d903428fc31d2f3ed295110f644e9435444fa1940d934490340d7a474bdc0d0340d0340d0340d031f68742d0340c67c0d0340d0340c7d99e6840c701c10340c5fc0d0342c63a1d0b40c67c0d0343067a1d0b40c60a070bc2d031e0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x4d9364d9364d9365bd67438e94d9364d93633d36438d059d364d8d64a15e7ad51439363a50e5bcd02d8d005cd02bcce2c8b02c4d0128d6fcdf37cdf37cdf37cdf3439f47ccc07cdf3301f343936449f37ccc0318eb7cdf3439363a5f37cd944d9987a4cf2d8cf000cf130bf2c8cf2c4d02bceac390e4390e4390e40d6f3ed0e3ecd0438e0438d04390e438fb5bcfb438e9380fb340cf4390e340fb4a4fb438d03ecd034579511283ed0e2fcfb358c04510e380ff4750333d0e300fb340d04af0e4390e4390e439035bcfb438fb3410e3810e3410e4390e3ed6f3ed0e3a4e03ecd033d0e438d03ed293ed0e340fb33cd15e50e381444f8fb438bf3ecce301143fd1d40ccf438c03ecd03412bc370dc370dc370dc370dc3660436893230ec36604370dc370d9c0704387dc370dc370d9810d9810da2460228c8b60604370dc3670436892890d9f47d99c7d9a06719084a069f2de81a6881a1cb79f70fb2481c3cbb21c94a06859f862ae6a227ca226f0da249a2f48ea068199e7fa069a1f6602410b98fb7a0686a069f20668206c9adf0d1f6b7aec81a1497a06679f694a8887a1a8199ea227d0ca14c998081af48ea06819805eedebfa067e160a9a067dadf0437881c0ebb1f6b4206869f862aca81a1c1725f0da24a9a1a9a1f68ea1a8199e9a21c602230318f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x21a67a1a86a1a86a1a86a1a7da2a8519e869c086a1a6b22486a1a7d9a288a14679d286a1a6297ebca1a86a14871a08519e63af2869c086a1a87a1c8517e7021885a1467a1a601f66825e6025786a1af140086a1affa1a8699e86a1a869f688a1a851ac86a1a86a1a86c4286a1a6b2cc86aa68721aa9a1ac998ca9a1c87185a9980a9aa6a9aa6a9aa6602a6701f69faa6a9aa6702247d9a29e2a6a9aa6602a6631f68722a9a21a67a6a6018a5b18a5c97e5918a7118a271a2579d58699e86a1a86a1a86a1a869f68aa1467a1a7021a86a1a869d2891f668a228519e74a1a8698a5f89c86a1a74a14871a08519e869c086a1a87a1c8517e869c0862168519e6020e67a1a6024db7afe81a1a8199e819f881a23029f6b7aec81a1497a06679f6b43ec87a1a8199f1021c8521681a067d9fa7da2e67a068698063edeb7adeb7adeb3af0b7ade1d860b7a1ab7a06c4206c4a065a310c3a067ba06c6a06269178721c8721c8721c81ade269f6871f6681a2871a08721c871f6b79f6871f6681a28721c681f6949f6871a07d99e68af2871c01d2507da1c179f66b1808a21c701fe8ea06679806421c601f6681a09ae1c8721c87206b79f6871f66821c7021c63a1c7d9a2b7a1c701c0f5a507da1c6b1f66821c631a0759fe8e9f667a06601a25b1a20c1b459160589a2579a2259f3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0xf9be6f9be6f9be6f9be6873e8f9980f9be6603e687446f9be66018c75be6f9a1c9b1d2f9be6ca26ccc3d26796c67838678a45f964679626815e72ede79adeb79e6b7a8279ade819e6b79c0819e65f2de79adec631681ade63a06b7a0628ade81b1479a06b7a06b79e681a04b7a8220adea0a8219282b7a06602068199e81a066799e8e61c6821c8721c8721c81ade289f6871f66821c7021c6821c8721c7dade7d9a28721c871a07da527da1c681f6679a2bca1c70080941f6870627d99e871c27fa3a7d99e819807d99e871c09361a86a2486a1a86a1a86a1a7da2a8519e869c08699e86a1a86a1a8921a7da1c89214679d286a1a67a1a86a148819e8519e869c086a1a87a1c851ac869c0862168519e869807d99e7d9a09361a86a248921a86a2486a1a86a1a679f68aa14679d28698a86a1a62a1a7da228519e74a1a8698a2809e86a1a8521c6821467a1a7021a86a1e872145fa1a7021885a14679806421a601f6681f66826ba9aa6a9aa6a9aa6a99c0a9aa6a9aa6a9aa6a9aa6602a6a9980a9aa6a99808726c9b2a6a9c449b21a5b21a0d21a2821a5a21a59a1a58a1c579c1a99c0702a6a9aa6a99c08727ea9980a9aa6602a687278a9980a9980a9980a9a2470266871a09b1d2a9aa68726c8aa686796c678326789e59964679626815e7cea6702a6a9aa6a9aa6a9aa68727ea9aa663180a9aa6871a09e2a6a9980631d6a9aa68726c74aa6a9a5e9b22a9a19e5b19e5c19e5a17e5919e589a0579df = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x701c0701c0601c0601c0681d2999c0641c06018c601c0679d2601c06418070190679c0709c27a9c26798054a1a86a248699e86a1a86a1a869f68aa1467a1a7021a67a1a8921a8921a86a24869f688a14679d286a1a67a1a86a148819e8519e869c067a1a86a1e872146b21a7021885a1467a1a601f6681f66826ba9aa6a9aa6a9aa6a9aa68727ea9aa6a9aa687278a9aa66018c75aa6a9a1c9b1d2a9aa697a6c8aa686796c67970679685f964679626815e6de1a86a2486a1a86a1a86a1a7da2a8519e869c08699e891e486a1a86a2486a24869f6889c08519e74a1a8699e86a1a8522067a1467a1a7021a86a1e872146b21a7021885a1467a1a601f6681f66826b8699e86a2486a1a86a1a86a1a7da2a8519e869c08699e891e486a2486a2486a2486a24869d2891f668a2260214679d286a1a67a1a86a148819e8519e869c06799086a1a87a1c851ac869c0862168519e6021a6020a679f6682c58699e86a2486a1a86a1a86a1a7da2a8519e869c08699e891e486a2486a2486a2486a24869d2892667d9a28898086a1a67a1a86a148819e8519e869c06799086a1a87a1c851ac869c0862168519e601ca869808299e7d9a0aee1a67a1a8921a67a1a8699e86a0667a1a8519e63a1a67a1a86a1a86a24869d281a228519e74a1a8699e86a1a8522067a1486a1a2121a878668521a862168519e6826686a06c42068e61a67a1a86a1a86a1a86a1a7da1c8519e869c08699e86a1a86a1a869f663a22869c067a1a8697e86a1a852205fa1467a1a7019e6421a86a1e8721467a1a709fe85a1467a1a6020a679f668257 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 7 0x10d435e28b50d4350d8ad0d4350d4350d434fb4390d428d64350d4350d8850d434d65990d54d0e43553434c643593319534390e3330d434e94350d448e94350d4350d5bd15428e93410d3a50d434e94350d4356f4350a3a4c03210d3a50d4350d5bd11428e93a50d434e9429103a50a3a50d4490f5910a3150d4496f3d56f31d2bc350d86d0d43553435b24350d54d0d4361b435124350d4350d314fb43953434c66c10d4496643553434e04390d54d0d4390d380cce4ce03819364d9364d9364d0a434e964ce064d9364d9364d3633d0d64ce064ce064cc064cc664cc064ce0435123a4f264d933819364ce04da2564d9342a195462440fff3a5ff7fdff7fce97fdff7fd19380d07fd12381ff7fce97fdff7fdff3a62a8b22a7fce97fdff7fdff8a22b8a9ff7fdff464c642a2a7fd123e8fa8a9ff3d313c530da14854508521a8536513a151321486b60851c0e1a1486a1486a14679f686c3689214c99ea86a14869f67da147da146799ac9b2660180c9b26c9b26c9b26c998063232851a0c9980c9b26c9b26c9a6c6798a9b18a85326c9980c9b2660326603267026d12b26c9b267ab26702330ca6c67b26602a312225 = true := by decide +kernel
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
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x8699e86a2486a1a8699e8699e86a1a86a1a7da2a8519e869c08699e8922686a248698a62a268698a8697e892268698a8699e7d9a2889c08698a8699e6781686a1a67a1a86a148819e8519e869c0679868698a8699e929ae8699e86a1a87a1c851a47019a862168519e86980829a47d9a0e0e1863a18702188621886218861fc63a188c18e8619e8c18e8619e8618e70190861c0861c086180861c08618c7f2047f98c8c18e601908619e63170862186ba1886230921ae8c18e8619e638148c18e8619e6398886218919fe8c1ae861a48c19c861a47e18a62a3063a18629fc689fc68a306398e622306398e583d38598a85a2485a1685a168598a8599e85a167ea448b98a859808598a8922885a2485a24859c08598a6b2428599e891e48599285a247e9e6901c085a166921662a1667a1685a2e8f98e8b98a859806297a859a48599e85a168f23a8b97e859928b98a638128598c6297a7e18a62a2e62a166320e629fa63bb58518e851d2852148521485214681f88623263a1467a3263a146798e042146398e5c21474a1474a146ba14631d28e214639f85aa0a63a146798e792148518e852148ca3663a3263a146798e66a3263a146798e03a1485234802326721467a326ba14692308ba146298c6220c639f80020c639f868ba1cf2d4cf33ccf314cf314cf0180533cc7310cf320cd458cf010cf314d2314cd33cf200ccf33cc83c8c533ccd314cf31ccf334c7310cf308cd2dcbf33cce354ce334bf30cc7314c7310d539d2b434c5435124350d4350d434c5434cf4350d3ed15428c5434c0434c5449144351243512434d2434c535913434d6434cf448f23ecf3444c64350d3150d3150d33d0d4350a440c5428c5434c0314bd434d2434cf4350d43d0e428bf434c03ecd142cc54310b428c5318c4414c53ecc76df0531d0531d054150541505414fa3ed0631d0533d0631d0533d0531cc72e10531d0535d0535d053d50531cfa31d022d50531d0533cc73ad05414d741505418fb3450631d0533cc74250631d0533cc700905415083ed0635d053490635d05348fe41d0631d053150631d05314fa344c7371c1fd9a27d9a27d9f67d9f67e2067d1a27d99e7d1f67d1a27d9a07d9a2602087d9807d9e67d9807d2048198c7d1a28116a7d2047d99e601d67d9f6689f4809f4639f6679a2009f47d9a27d1a27d9a0689ce801fe7d1ae7d99e7d1f66b9f46d9f6681f8639f6629fc7e9f8001f6639f46898e6e38c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x10d33d0d4490d33d0d33d0d33d0d33d0d4350d434fb4550a33d0d3810d33ccf3c90d33ccf2e10d33d123c90d4490d4490d4490d448fb345113810d3490d33d0d3150d33d0531d2f33d0d3150d33d0d3150d33d0a31d1033d0a33cc73110d4350f4390a2fd0d3810c42d0a33d0d3010533cfb341cbe7a5a67a5c6799e6299e6299e6899e6396e67a126783e5c17062a266922662a26679e468a5a679d66919e0598a6798e678026919e6b9ae6b99a679866398a6399a6297a63a12689ce90a1a5aa1a8921a86a1a74a1a86a1a0f21a62a1a6783a8aa146921a70a1a6922489a1a8921a8921a8921a8921a8921a62a2489a1a691a40e2005aa2264a1a869a486a1a8698a8699e6903685220692145fa1a609a461a1a679d287a000a2145fa1a60a1885a145fa1a60a146ba0063a145f9ae66a1a6498a5820a692006abe78699e86a2486a1a8699e8699e86a1a86a1a7fa2a8519e869c08699e891e486a248699e892268699e891e486a2486a2486a2486a247f9b6889c08699e8699e86a1a6921a86a14881a48519e869c067984961ae8699e8519e6399a869c0679848699e74a1e942145fa1a60a1885a1467a1a6020a679fe673b58796a879c087a1e87a1e87a1e7d2588d18e8799e8d1ae879ac879ae60256879c0879c087980879c0879c07d24e929808d18e60190879a4601e887a1e6ba1e879f48d9ae8d18e8799e6b8348d1ae8797e6b99a87a1e7d9a0682346721e692468f2346ba1e62a346721e5fa106b9f46d234671ae66a346b98e6e3c98716a871c08721c8719e8719e8721c0c8307d82e871f66ba1c6b21c6b9c07a21c7021c679ae5aa1c679c07921c64a1c6b9c07a1f664a00649f66b9b69521c7021c67a1c679ae0b21c871ae7da527da1c6b9f66721c5f9ae66a0062a1c679f66b98e0aa1c5f99e612000a2507d9a0681f66b9b60621c5f9fe8ea006aa1c691f66b9f6671ae66c2d8516a851d28521485214852147d2188c9ae851ac8c98e8519e851ae6b970851d2851c074a38851ae851d2851d27d24e829ae851a46ba2685214701ae09a14852328d9ae8c9ae8517e6b99a8c98e8519e6b824852148d1f66da14691c066a308ba32672145fa326ba1462a0c6b9f46da326b9f4689ae08bb581ac5f9ac5f9ac5f9ac079ac671886b1906901c6b17e669a48997e6b1b6691a4732265f97e6699a0697e5f9ae5f99a671885f9846696e5f97e671ae0619c5f99c6697e5e99c669b67399a9325d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x8699e86a248699e8699e8699e8699e86a1a86a1a7da2a8519e869c08699e679708699e891e48699e892268699e891e486a248697e8922686a2486a247d9a2889c08698a8699e7d9a29919e8519e63850869c0679848699e62a1a62a1a67a146ba2067a146798e66a1a7019e6121a86a1e872145f9c066a1a7021885a1467a1a6020a691f66842dcf3b8cf4c4cf33cd233cc533cd133cc72c0cf2cccf09cb82e0cf3c8c544cd2099132e4c544ccf3c8d13b8d23acc533cd133c1631c2533cc202cb0348d235cd735ccd04c0d33cc335cd231ccd314bd35cb3344e75390d3150d4490d3150d4350d4350d434c5434cf3e915428c5434c0434c5449144351243512435124351243512434c544914434cf448f23e902444c04350d3150d33ccf429103150a3150d300c52f50d4350d3150d3490f3ed0a2fd0d3010c42d0a3150d3190a31d1f31d0a314c73110d318c52f505314fa345dfc34cf43512434cf434cf4350d4350d4350d40515428cf434e0434cf33cb9434cf448f2434cf448f24351243512435124351243512404d1444e0434d2434cf430c742ccf428cf31c24434e033cc24350d33d0d33ccf4291033d0a33d0d380cf3090d4350f4a50a2fd0d3810c42d0a33d0d3010533d01341dac28c7428e04290a4290a4290a3e90c464c7428cf464c7428cf428c7380c8428c0428c9428e0428e0428e03e902414c0464c7300c8428cf300eb4290a35d0a428fb33cc7464c7428cf31ce74290a3e8fb464c7428d2464d7428cf46117464c7428c5464c7428c5418c73e8d1464c731cc4464c731ce77571033d104491033d1033d1033d1033d1044110440fb4c11b33d103811033ccf08d1033d123c91033ce03ad1033d123c910449104491044910448fb3450e381103491033d103151033d1b33cc72cd10380cf309103491033d103151033cfb33cc746ccf31ce7440e033cc24411046d0e46cbf440e04911f46ccf440c03ecd03ecd080b9e7219e7919e679a46798a679a26798e5819e6419e110421019e7918a899a48998a8999e791a2721a0759a46782c6299e639666798400960691a46b9ae6b99a679866b98e6399a6297a68966689ce9d21463a1474a148521485214851f48623263a1467a3263a1467a14639d272a1463a147aa1474a147aa14749f48120a67a146798e792148518e852148ca3663a146798e62214852347da326ba1467a3263a1467a308ba3263a1462a3263a1462a0c639f468a32639f468b47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x10d33d0d33d0d33d0d4490d4350d4350d434fb4550a33d0d3810d3150d33d0d3150d33cfb3453233d0a33cc73110d33ccf3c90d4490d4490d4490d448fb345113810d434cf4350d4291033d0a33d0d380cf3210d4350f4390a3590d3810c42d0a33d0d3010533cfb341a3c34c5435124350d4350d434c5434cf4350d3ed15428c5434c0434c5314b843512434bf3491343512435123ecf3444d24350d3150d3150d33cc50c10d4350a440c5428c5434c0314c34350d43d0e428bf380cd434c0434c5434cf43cc7438d0434c033cc34310b428c5434c6414d23ecc77070d33d0d33d0d0bd0d4490d4350d4350d434fb4550a3490d3190d348cf0b90d33d0d3490d33cfb36d1133d0a348d73350d3491244d0d4490d2fcd244d0d3490d348fb36d113810d434bf348264350d429103490a3590d384d23990d4350f438d7428d2434e12fce64310b428d2434c9414d23ecf57430d3150d4490d4350d4350d4350d3150d33cfa4550a3150d3010d314c52e50d4490d4490d3490d33cc53c8fa409113150d434c54350d434c5434cf429103150a3150d300c530d0d4350d3150d3490f3ed0a2fd0d3010c42d0a314c63350d3190a31d203150d318c52f505314fa345b7c34cf434cf434cf435124350d4350d4350d3a5034550a33d0d3810d33ccf0b50d33d0d3490d33d033450d33d0a33cc73350d33d123c90d4490d4490d3490d33cc53c9032d5113010d434cf4350d4291033d0a33d0d380cf3210d4350f4010a3590d3810c42d0a33d0d300cf3210533d033cdc6fd9a27d9a27d9f67d9f67e2067d1f67d1a27d99e7d1a27d9a07d9a2688587d9a27d9e67d9b67d2048196a7d99e689d67d9f6689f4809f47d9a27d18e7d99e688567d1a27d9a06896e801fe7d1f66b9f4639f6691a2151f46d9f6681fc7e9f4639f8629f8019f6639f46898e599f4689f4689a273ba08899e8899e8899e8899e88a2288a2288a227da1c8299e889c08899e678528899e889a48899e8898a8899e8299e639668899e701d6889c0889a4889c08898a889807d99e689d688a226922288a0a871a08299e889c0679ca88a2292a1c829a4889927fa408299e889808299e7d9a0679cae0e1a62a1a8921a86a1a86a1a62a1a67a1a869f68aa1462a1a6021a62a248a21a8921a8921a8921a62a248a21a67a2489a1a8921a891f679a227021a6798a86a1a852206921462a1a6018a61a1a86a1e872145fa1a6021a62a1a67a1463a1c682146298e6221a6318a61a1885a1462a1a6320a629f663bab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x21a62a1a8921a86a1a86a1a6799e7e22a8518a869808698a8922886a2486a2486a2486a2486a248698a892288699e891e47e16a8898c86a1a62a1a86a1a62a1a67a148818a8518a869806297a86a1a8698a8699e878328517e86980862168518a8698c8518e9118a8518a639888698c6297a8298a7e17ced61a6799e20a1a8919e7921a6799e2021a67a1a679a41fa1a67a06679a21f21a67a146798e1ea1a7019e6421a6799e5aa1a8921a86a1a86a1a6799e818788aa1467a1a7019e6421a67a247921a8921a8921a8921a8921a74a2499a065aa226021a8699e86a1a8522067a1467a1a7019e6421a0f21a87830851ac869c0862168519e6800c869808299e819e7157ecd13ecc03ecfb3ecfb3f1030f0fb33ccf3e8d13ecd03ecd1301043ecc03ecf33ecc03e90240cc63e9023ecc03e8d1408b53eccf344b83ecfb344fa404fa3ecd13e8c73eccf3443b3e8d13ecd0344e7074ff3e8fb05cfa31cfb348fa03cfb340fe31cfd3e8c73f0c53f0053ecc73e8d13e8d13e8d131cb03e8d13443a7cd1533ccf2d515448cf3c91533d1533d153491533d153151533d0c33cc70e515380cf3211533d15449154551545515454fb33ccf430cf454e0454cf448f245512455124551245512455123ecd1438e04551533d154550c4c0cf430cf454e033cc8455154b10e430d6454e043122430cf454c03ecd03ecd076b0a31cc72d50a31d0a4290a4290a428fa4310a33cc73110a31cc72e10a31d0a3d50a35d0a3d50a31cfa4090531d0a33cc73c90a428c74290a4651b31d1931d0a33cc72dd1931d0a33cc70e10a4291a3ed1935d0a33d1931d0a33d1845d1931d0a3151931d0a3150631cfa3451931cfa345c1c34cf33cb5434cf434cf434d2434cf434c5434cf3ecd1434cf434cf4351233cf24350d4350d4350d33cfb4550a33cc73110d33d123c90d4490d4490d4490d4490d448fb3451133d0d434cf4350d4291033d0a33d0d380cf4250d4350f4390a3590d3810c42d0a33d0d3010533cfb341bcc34cf43512434cf434cf434cf434cf4350d4350d3ed15428cf434e0434cf33cf2434c543512434c5435123ecd1444e0434c5434cf434c5434cf428c7440cf428cf31cc4434e033cb7434c5434d634837434c5434cf428c7438d0434e033cc24350d43d0e428d2434e04310b428cf434c0414cf3ecd07579e1b19e7919e6798a6798a679a26798e5819e6418a5c1a48998a5c99e791a21619e7598a6906a1a0666299e639a01919e5b8625b9a4679ae6b9ae0719e6198e6298e0218a5e98e599a273a56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x1c0701c0701c270180701a0701c0241c06018c601c0681d2709c0641807019e70190709c26b1ac679c26216c051c8621d866964621d47395e70268602689a2689a2689a1809a1c09a268872729a180701d69a2689a1829a2688921c9a9c09a2686026860268702689a2169c1809a1809a1c29a2689ba6c9a1809a180871a09a98081a686296c62a4262968691646288e629626395eb661a6799e7921a86a1a86a1a8699e7da2a8519e63960869c08699e6786c8699e8698a8685e8698a8699e7d9a28899e8699e8699e8698a869a48698a869d26788c7d9a2871a0869c06799086a1a67a1a86a148819e8519e869c06796e86a1a87a1c85020869c0862168519e869808299e7d9a0e361a6799e22a1a67a1a6921a67a1a62a1a679f668a2267a146798e5821a6799e7921a86a1a86a1a869f68aa1467a1a7019e6421a67a247921a8921a8921a8921a8921a891f668a2267a1a8699e86a1a8522067a1467a1a7019e5ba1a86a1e872146b21a7021885a1467a1a6020a679f6683838699e86a248699e67a1a86a1a869f68aa1467a1a7021a67a247921a8921a67a247921a67a2490a1a8921a8921a8921a891f668a227021a8699e8698a86a148819e8519e869c0679848698a8699e8698a8699e8518e9819e8519e63988869c067a1286a1a87a1c8517e869c0862168519e869808299e7d9a0efe1a6799e2221a8919e7921a62a1a67a1a62a1a679f668a6467a146798e5821a7019e6421a67a1a8921a6799e86a1a86a1a7da2a8519e869c08699e891e486a2486a2486a2486a2486a247d9a2889c086a1a67a1a86a148819e8519e869c06799086a1a87a1c851ac869c0862168519e869808299e7d9a0ed61a62a1a8921a86a1a6799e86a1a7da2a8518a869808698a8922886a2486a2486a248698a892288699e8917286a2486a247d9e6889c086a1a6921a62a1a6798a21a1a86a14881a48518a8698062986869d286a1e872145fa1a60a1a62a1a67a1e63a1c682146298e6221a6019e59a1885a1462a1a6320a691f663bd38699e6796a86a24679e48699e8699e8698a8699e7d9a28a99e8519e63884869c0679908699e86a2486a1a8699e67a1a869f68aa1467a1a7021a67a247921a8921a8921a8921a8921a891f668a227021a8699e86a1a8522067a1467a1a7019e77a1a86a1e872146b21a7021885a1467a1a6020a5f9f6683b5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x54d3f5215a5054154d3c58d0e5885454d57504c05050e585414fd535055330136580e0505414d95f5550e5795d2d8192d55d2d15d2c15d34d5d2c55d1655d2c0fed21363593a521363595c5215b359534d8e05213635951521283593616153504e04fd485694850457521534f1595605354d57520e0521485213f381535214813556555412c1412cc182d5412d1412c14134d413dd412c158cd9364d9364d936381364d941520574d8d64d9364d9364d8c543946438524d9364d8d64d9363590e5490e4d8d6504c04d94113151438e94d90e504ce2cc174a8ce2d0ce538ce34d4e534ce15930d4d5354d5354ce054ce054d5354d534393f54ce0380eb54d5354ce13015354d0e4d8c054ce054ce0380c854d533815354d0d550e054cc054cc0384c854cc054ce0438d04d8e954d53439364553433cb633cb533cb433c55348b233cb1340af5ef364d9364d9364d9364d85414d0e149364d8bf4d9364d8e04d9362fd0e511364d8bf4d9362fd0e5490e4d8bf511365104a5450e3a5362fd0e5115053cd74a8d72d0d7538d734d4e534d71452bf01c070184701c270180701a0701c0281d6279c06018c5e980701a074980641c0709c26b1ac6b1c26216c0b1c86216066a986216273a966da7294a0a90a0a24a4282a409aa0a90a0898a4282a1292a2290a3a8ca2a8825a8825286a0a82a1282a0a82a0a84a0a82a1282a0a24a0a82a09d2a09665b0285a9aaa01aa581aa711aa249aa5825f9e1c09e1c09e2789e2789e2789e2789f27e9e1c0701909e1c09e1c29e1c09e1809e1c09f1a09e1c09e1c09e2789e278602789f1809e2789e1829e27888a7a60a789e2769d22a9a99e5b19e5819e5c19e5a1a45919e589a057ac5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x2a6702a6702a6a9aa6a9aa6a9aa6a98d033a7ea998270190a99c0a99c2a998ca99c2a99c0a219c9e1c0a9982a9aa6602a6a99c0a9a889e2a6a9982a9aa686ad460aa6a9a5ea20968aa685996c690cc690386916869164691625815eb66ce32a06870c8a9a887da889e2d2a21f6b42886828886acaa21c2942cea22882525ea9a8870a1a9a1f6a223a67a1a7d99e9a288319665b2005aa005a20059200712002ea0057a0031243e0380e0380e1380c0380d0380e0184e0300c6300e0340c1384e0320c0380cf380c8384e1358d633ce1310b606cee310b4334b2310ea39caf38180d62fcd62fcdf358bf3585f178d6338c4358c82fccd358bf358bf3585d348d72c0d6398bf2fccd2fcbf338bf334ce310dc2c0bf308bf2fcc337cce35449338c4350ce2fcce334cd354dc2fcbd4d32f4bd2f4bd534bd2f4bd534bd2f4bd2f4bd2f4bcc53ed0e4bd0f33d534bcc64bd66435654bce04d9554353443cb643cb543c5c43cb443cb243cb13ecaf43c5b3fbc0701c07018070180701a0701c0729c06018c601c068182709c064180701a070190709c06b1ac6b1806216c0d1dc6216866964621627395e702d9ac5f9ac5f9ac5f9ac6d1ac671886b190691b86b17e6917e6b1b6691ae6e1ac7317e5f99a5f97e6d17e6699c621b85817e6117e5f99c671a86a19c669b86717e6719a5f97a6d1b861a4b9b26ca9a6c7027e2c26c9b2a69e26c8726c9b26ca9a6c7026c9b1d29b26c9b18a872c8a32049b21c2926ca9aae9b1c09b26c9faa62726caaa1c5b21c5aa1c2d21c5a21c5821c6996058a1c58261 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x1655956538165381653816538165595655950e5d56538165380e0594c059565301654393644965380e032165380e03216530165318e141165301653810e341363a5653016538165301653810e33d6a381655952f4d9745cccf2d8cf08ccf1d4cf2c0d22c8cf2c4d02bda3db8e03816e5b96e5b96e5b8e0439725b8e05b96e5b96e3016e439365b8e05b8e05b8c05b8c65b8c05b912380f2438d04d8e95b96e3816e5b96e5b9664d9715c0cf2d8cf390cf1d0cf2c0b32c8cf2c4d038d44db96e5b8e05b8e05b8e05b8e05b96e5b96e439725b8e03816e3016e5b8c05b90e4d8e95b8c15b8e05b8c05b8e05b8c05b8c6385045b8c05b8e0438d04d8e95b96e599365c57033cb633c2133cb033c73348b233cb1340e3577c0701c07018270180701a07018077982601de701a074a6660182391de38980701a0749ca609825f97e5f99e5996c11040380de59964581625815e7521c8721c8721c87206b79f6871f66821c7021c6821c8721c7dade871d27021c871a07fa3aa22507da1c5f9f667a1c709a0641fe8e9f667a06601a25b1a2721a2581b659160589a2719a237257a9aa6a9aa6a98d6a9aa6a99c0a9aa6a9aa6a9aa6a9aa6a9aa6a998ca9aa6602a6a98da32290a9aa6a9aa6702dca9aa62721aaf21a5b21a5aa1a3621a5a21a5921a7121a3016057a39a998ca9aa6632a6a998ca99c0a418ca9aa635aa6a9aa6a9a24a9aa6702a6a40d49faa6632a6a9aa6a9aa6340ca9e2a6a998ca9aa66321ab518c97a9026a1aa41ac581ac5983c5a9acb69ac591ac2f960b6289b3a90a08d481a1ca09a09fad6a09f6338c8a9a827dad0a09a0a0a1ab2a8270a50b3a82a089897aa6a09c28aa1a9a282709f6a0a3a67a1a7d99e9a23a70aba5983a5aaba5a2ba592ba712ba2f2ba582ba34a89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x2a6702a6a99c0a99c0a99c0a99c0a9aa6a9aa68727ea99c0a99c0702a6a99c2632a6a9a1c68278a99c070190a99c070190a9980a998c70a08a9980a99c0871a09b1d2a9980a99c0a9980a99c08699eb51c0a9aa697a6c8aa686796c67970678fe6796069164679626815ed46a6701c0a9aa6a9aa6a9aa67021c9faa6701c03e2a6a9aa670aa6602a687278a99c0a99c0a9980a99c26317aa9980a9a24701e4871a09b1d2a9aa6872ae702a6a9a5e9b22a9a19e5b19e7719e3f19e5a1665999e589a057abba99c0701dea99c0a99c2a99c0a9980a99c0871a09e1c0a99c0702a6a9aa6a9aa6a9a1c9faa6702a6a9aa6602a6a9a1c9e2a6a9a1cab9c0a9aa697a6c8aa68679666796667a62679686b166679626815e9fea6702a6a99c0a99c0a99c0a99c0a9aa6a9aa68727ea99c0702a6a99c260184a9aa6871a09e2a6602a67021c682ae702a6602a6601c277aa6602a67021c6826c74aa6a9a5e9b22a9a19e5b19e5c19e7699e3e9a45999e589a057acfe01f0e0380e0304e0300e0340e0300c1310bd300e034078304c03047b3bc79300e0340e9394c1304bf2fcbf304b32d8272e07a2d0b32c8b02c4b02bcef60180709806318063180639806317a778f26018c6018e601c262184601c2709ea6098c6318e6317a5f9825996c5d966131725d9bc5d9625d15e72a1c8721c8721c872ecbc1f6871f66821c7021c681a03c21c8721c7a9f6bc21c609c0bb2ee7da1c681f66821c701a064288941f68717e7d99e871c2681907fa3a7d99ebb1806896c689dc689686d966581626895e688eeac6a6702a6a99c0a99c0a9aa6a9aa6a9aa68727ea99c0a99c0a9aa6a9aa68921c68278a99c070190a99c0a9980a99c2a9980a99c08699e9a9c0a9aa6702a6702a686ad4702a6a9a5e9b22a9a19e5b19e5c99e3b19e5a1a45919e751a057ae3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x4390e4390e4390e40d6f3ed0e3ecd0438e0438d04390e438fb5bd0e3a4e04390e340fb4a4fb438d0511283ed0e2fcfb33d0e384d0320ff474fb33d03300d12d8d12d4d15f8db2c8b02c4d12bcd12353af01c0701c0709c0601c0681c07011c7018063180701a07498070190601c0681c0641c2709ac6b1ac709885b0565a988bf19a59188589ce579c08721c8721c8721c81ade7da1c7d9a0871c0871a08721c871f6b7a1c749c08721c681f6949f6871a07d99e871c068190a227c7da1c5f9fe8e9f667a06601a25b1a25a9a2a01b66f2fabe1a2579a246275e0380e0380e1380c0380d0380e0320e0300c6300e0340e9300e0320c0380cf380c8384e03d4d633cc0310b60a8b531140334de3117c39caf381034f96f40d3440d0e5bcfb4d57b5d90e4a50342d7340cc05113e511374d1033017a474ff40cfb3a4fc2d8fc2d4fc2d1002c8fc2c0fc2c4fc2bcfc228effd9f67d9f67d9f67e2067d1f67d1a27d9a07d1a27d9a07d9a27d9f67d9f4819f6681a07d1a2812f27d9f6689f4809f47d9a27d1a27d9a06891a7d1a2811607d9a0801fe7d1f66b9f4689f66b9a2461f46d98c459f6681fc7e9f4689f8451f8449f6639f4689a259b3cd0340d0340c73408821cd1340d12c0d0320d0218d031cd734485344d0394eb344e75e4c734077344d0344d01b8d1310842c0d03086235cdb35c5136ccd20c82340c2344c7204c431cbd344b320135701c0701c0601c0601c0681c0701907018063180701a070180709de601c0679d2729c2701ac6b19e601885b0525c1885a19a59188589ce579c0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0xa9980a9aa6a9aa6a9aa6a9aa6602a6701f69faa6a9aa6702247d9a29e2a6a998c6092aa9aa6702a6602a67021a871a0a9aa6a9980a99c297a1c8aa688699e9a9806296c629726296869164629c4629286895ea4f3cb533ccf33cc533cc533cd133cc7310cf320cf250cf314d2314cf394f2344cf31cc43d0c533ccd314cf31ccf334c7310cf308bf33cce35cce334cf308c7314c7334dc31ce7314bd485c0701c07018070180701a0701c0641c06018c601c0681c0601c2779807019e709de709c06b1ac679806216c1696a6216866964621627395e702debfa06a9a06602067dade9e2d2bb1f6b420686aca8198081a1c2a25ea9a066021a9a1f68ea1a7d99e9a206601f85b1f85a9f85a166591f8589f8499f8579f844207b7a1c6827cb7a1c682eeb7a1c68250b79fe6821cb79f6682a69f1c0b7adebfa06b7a06492a6b7ace9e2d2bc2de86acab79c0328a697aa6b79c086a68b79c081960819668196a8196859964819ee8195e8190ea4e1c8721c8721c87206b79247da1c871a08721c871f6b79f68721c871a07da527da1c681f667a1c701a0640c8941f6870a47d99e871c2681907fa3a7d99e81980681906896c6896a6896859964581626895e68922a761c8721c8721c87206b79f6871f66821c7021c63a1c7d9a2b7a1c701c08721c6399c481f6b79f6871d26811e7d99e871c06811ca22507da1c5f9f667a1c709a0641fe8e9f667a06601a25b1a2161a25a1b659160589a2579a2432cfb7a7cb3adea9ade871a094a889f2f48eadeb7a069e2f6bc2de86acab79c0a225ea9ade7021a9a2065b206582065aa065a2005920658a0657a06429d5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x13275a0875a0875b08758f65e92a75920c19de64304c0af2821665b0665c16659160589605792ae93a4e93a4cf3a4f331cd0394e93a48e3a4cf314d031cd023ce9358d6604d03a542358f5358d033ce72d832600e72c0dc2c8b02c4e72c0db54cc054d5354d5354d53301533815354d0e4fd53384e054d53438c74f15354cc63050454cc054ce03009854d534353633d5354d2f4d953301533812f33d363a5154d0c52d8c52e0c52d0d22c8c525cc52c4c72bd4ef01c0701c0709c0601c0681c070130701806317a601c068182601c064180701a070190709c26b1ac6b1c26216c1816a6216866964621627395e72b3ccf33ccf2fccf314cf344cf31cc433cc833c9733cc5348bb44cc533cd1348c7334f4314cf334c533cc733ccd31cc4370b033cc22fcbf338d7338cd370ce2fcc7334c52f4d139cc52f52654d5354d5354d5354ce054d5354d0e4f15354d5354d5354d5354d5354d533050e4d95354ce15b936434b6434b34342f43496434b4434de434b1438af3bfc0701c07018070180701a0701c0641c06018c601c0681c0601c2821de3c9807019e749ca709c05f9ac679806216c171706216866964621627395e752a6a9aa6a9aa6a9980a9aa6701807da7ea9aa6a9aa6a9aa670224a9aa670180641f6872a6a9980a9aa6a9aa686ad4602a6a9aa6a9a5e8722a9a21a9a98a5b18a5c98a5a17e5918a7118a5a9a257a6b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 8 0x15338153381533815354d5354d5354d534393654ce0380c854ce054cc054ce054cc054ce0438d04f0e054ce054d5354d5354d0e33d3c54d533055354d0d5a8c154d534bd364a13433cb333ca033cb833cb4348b233cb1340b058bc0701c07018070180701a0701c04f9c06018c601c068182601c064180701a070190709c06b1ac6b180621f21d96a6230c6696462162739c670340d0340d031cd02f8f3278d1340c8308d139cdd340e7340c73d4d13ccd1340d1274d02c0c7340e7344d0344d039cd1311852c0d030869338da33856368cd340c2344bd31cbe310c72f4d1310c44d55354ce054ce054ce054d5354d5354d534393f54ce054d5354d5330153439364495338153381533015331953301533810e341363a55354ce054d534356a3815354d2f4d9154d0cf2d8cf2d4cf270cf2d0d72c8cf2c4d02bd5de01806318063208601d663180639806318c63208601d6631806398063208601de709807a9ac632086320862af2632086298cc096c1b97066964c0960c0962c115e81aa6701c0a9aa6702a6a9aa6a99c08727ea9980a9aa6602a687278a99c0a99c0a9980a998ca9980a9a24701e4871a09b1d2a9aa6601344caa6a9a1a9b1d2a9aa697a6c8aa686796c6786c679366796859964679626815eac700c0318c031904300eb318c031cc0318c6318c031cc0384c03d4d631904319043157931579314c6604b60d4b8334b2604b0604b1608af36d34631c2631c28218c759c2631ea631824c18c60a086317a6098c67182709c27a9acc09c2779c28217ec09acbc9ac709665b0685c19a5a19a5999a589b8579f2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_112 : wideChunk book at2 at3 0 112 8 0x6799e6799e6299e6299e72b065f19e639885d19e6219e629ac6299e4999e63988679906299e6218a6798e6798863988679845f99e670b263988679846398a639887398e6218a5ea38a99c0a99c0a99c0a99c0a9aa6a9aa6a9aa68727ea99c070190a99c0a9980a998ca9980a9a247021c68278702a6701c0642a6702a6602a6632a6602a6891c07921c68278702a6a99c0a9aa686ad4702a6a9a5e9b22a9a19e5b19e2099e5199e5a1a45919e711a057b3de0380e0380c0380c0380d0380e0320e0300c6300e03c8d0380c0380c8300e033ce0320e1380d6358cf300c42d8a22d4c42d0cd2c8c4388e72bce5701c0701c0601c0601c0681c0701907018063180701a07018070190601c0679c0641c2701ac6b19e601885b0805a9885a19a59188589ce579c0e0380e0380c0380c0380d0380e0320e0300c6300e0340e0300e0320c0380cf380c8384e0358d633cc0310b60fcb5310b4334b2310e239caf381c0701c07018070180701a0701c0641c06018c601c0681c0601c0641807019e70190709c06b1ac67980621661f16a6216866964621ee7395e702a6702a6702a6702a6a99c0a9ade702a6a99c0a9aa6a9aa6602a6892de9e2a6a9aa6a9aa6702a6892de492cea9aa6702a6a9a1ab51c0a98d6a9a5e2c22a9a19ec419e5a99e5099e5a310c399e7b960c6a7fb79e6b7ade79adea09e6b7a0679ade702de79adec631681ade63a06b7a06492de81b1479a06b7a06b79e681ade79a82352dea0a822ba06a0a0667a06819d28197cc4078c497c5a310c397c7b97c5817c4f289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_120 : wideChunk book at2 at3 0 120 8 0x10d33ccf4350d4350d4350d33cfb4550a33cc72c10d33d0d4350d434c5434fb4450a33cc73110d33d0d33d0d3150d2b90d3150d3a4cf2b4fb3450e3410d434cf4350d4291033d0a33d0d3810d4350f4390a2b10d3810c42d0a33cc02ad0d300fb340fb3418fe799e791886799e6299e6299e509a26798e58154679366798a4b18a5c99e6899e639887298a678fc6299e6399e3a18e6219e610d8678b82d1526699e6118e6298e621505398a5e9a2599a273a60e0380e0380c0380c0380d0380e0320e0300c6300e0340e0300e03bcc0380cf380c8384e0358d633cc0310b6114b8310b4334b2310b139caf3815338153381533815354d5354d5354d534393f54ce0380c854ce054cc054ce054cc054ce0438d04f0e054ce03815354d5354d534393c54d533815354d0d5a8e054d534bd364553433cb633d8e33d2133cb4358b233cb1340af58b5354ce054ce054ce054ce054d5354d5354d0e4fd5338153381533015354cc054d0e4f153380e032153381533015331953301533810e341363a55354ce054d534356a3815354d2f4d9154d0cf2d8cf110cf298cf3b0d22c8cf2c4d02bd71d4ce054ce054ce054d5354d5354d5354d0e4fd53380e032153381533855331953301533810e3413c381533815354ce054d5354d0e4f15354cc654d534356a3195354d2f4d9154d0cf2d8cf2cccf2e4cf2d0d6378cf2c4d02bd62f01c0701c0601c0601c0681c07014a7018063180701a06098070190601c0681c0641c2701ac6b1ac601885b0865a9885a19a7c188589ce579c0a9aa6702a6702a6702a6a9aa6a9aa6a9a1c9faa6701c0642a6a9aa6702a6602a687278702a6702a6702a6602a6632a6602a67021c6826c74aa6a99c0a9aa686ad4702a6a9a5e9b22a9a19e5b19e5a99e5219e5a1a45919e589a057ad9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_128 : wideChunk book at2 at3 0 128 3 0xa9aa6a9aa6a9aa6a9aa6a9aa6a9aa68726ca9aa6a9aa6a9aa6a998ca9aa6a997c8726ca9aa670adc9b21a5b21a59a1a5aa1a5721a5a21a6f21a58a1c579e9a9aa6892a689224a9aa6a9aa6b3a7ea9a24a9aa6892a6a9aa6b3aa6a9a24a9aa6a9ace9e2a6892a6892a6702a65f2ce7ab2267aa6a9a2486ad48925eb21d25b1d2589d25a9d2569d2b6b20c799c57a758922489224892247022463a24891e489224792246322463a24891e4891c0609ea891c0891e474a247918a811ca5b1ca5888c5a9cab6976c7b04579d5 = true := by decide +kernel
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
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x8c64184641866417a641ce6408a22190619cc61990219ca619841917a611866199a6699a621665b02272160581665916058960719a18470982709826f9c2609c2209825e9c26408070982619c2609c2609c2609866487e1f1926098261982609825e982611861e97e60986609846f97e6a8625f9825f99a6a9885996c0696a5e1685e1645e1c45e0785815eabf80e0380e0380c2380c8300e0300e0338e0380c2380e030ce0320c1384c0380d7380e0308e0308c0304c3300e033cc130cbf334e0308c1308df2fcbf2fcc0374b6030b5374b4374b02f0de374b1330af4fdd9ac5f9ac5f9ac5f9ac6d1ac671886b190691b86b17e6917e6b1b66919c621a45d97e5f99a5f97e6d17e6699c6217e6119a1d17e5f99c6a1a86717e6719a5f97a5996c0596a6616866164661626c95e66072a438358bf358bf308d6320bf358370d8ce0d4d62fccd358d20d0d6320d2358bb35cd835c33358bf308bf308cd0c8bf2fccd338bf338bf334d52f4bf308d50c4bf338d4350ce2fcb32d80a2d4cc2d0cc2c0cc34cb02c4cc2c15c6799e6799e5f99e6299e689886798e6219e6419e6219e5f9a46299e689a063988678606297e6698a6798e5f99a63988679846205e5f97e6719c6719a5f9865f17a5e9745b00c5a9745a1985917465994579745829cc0300c0300c6300c62f4c0320c6300c7300c02f4c0304c93182e300c8318c031cc0318c130cc62f4c0308c6300c5304c4304c3300c2304c02fcbf2f8bd2f4bb2d8052d4bb2d0bc2c8bb2c0bb2c4ba2c13f5a5a8585c056150521404e1304a120465804459842101705c03e5a83c5a83a5c8385c8365a8345a8325c0300b82c0a82809824088205801e5b81c5b81a06016050120400e5800c0280801804580025980058290 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x1c0641c0641c0701c07019260980701a0749c072984281c064192619c0641805e9c0641c0729c064992601c0681ca75980649ca601c0679d272992701a46b1a0601ce5b1ce580325c1ce5a1e059160589ce58292c0300c0300c6300c62f4c0320c6300c7300c02f4c0318e1318bd300e6318c031cc0304c22f4c6300c5304c3304c02fcbf318bd300c2314c433cd4314c62ecb6060b52ecb42f0b22ecb02ecb12e8af4e9c0701c0611c0641c0611c06418270180701a0701c0279c0641c0619c064180709cc601c0681926017a70184681ce70184609845e9805e9c06117e669c0611826097e5f97e609ba5b02e5a9ba599ba58178599ba589d057aba9c26984641867797a641ce6409825990619cc25186640927297a611ce61064619866699a669865996c0b1dc7696859966581625815e6af00c0300bd300c6300c6300c62f4c0320d1300c02f4c0318e1318c0318bd300c8344c0318c02f4c03aceb314c02f4c1300c62f4c130cbf338c5318c5310c1310bb2d8152d4bb3b0bc2c8bb2c4bb2c0ca2bd44701c07018470190701c0601c0601c0681c07009070190701847018070980701a070182619c06119e621c06118070184601d67599e70184609c05f97e679806e96c0a16a6e9606e9685e1646e9d47415e9fb3ccf33ccf314cf314cf344cf31cc433cc833cc433cc5358c533cd133cc7310cf394c52fccd314cf340c2310bf33cda338c7310bf30cc7314c7310c52f4ba2d8132d4ba2d0cc2c8ba2c4ca2bcba2c13a701c070184701907018470190609c0601c0681c07008e70190701a870190601c2601c0681d260986701846017a7018460986701846017a7018468184621826097e5f97e609ba5b0245a9ba581ba58178591ba589d071ab0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 8 0x701c070184701907018470190601c0601c0681c0701907598070980701a0701805e9c0619805e9c06119e621c06a1805e98277986359805e9c06119e621d26a182701a45f99e601ba5b0425c1ba581ba58178591ba589d057ac4d4641846417a6417a641ce640ca730be640b27297a618d2340ce5e984621a833186611b8669885e9665b0405c1605a1665916058960579b5e0320e0320e0380e0380c0380c0380d0380c030ce0320c02f4e0320d039ce0320e0320eb300c6300e0340e0300e0320c0380cf380c8384e0358d633cc0310b6310f607cb5310b43c4b2310b139caf4e98060180601826018c5e9806418c6018e6018032980649cc7a18c6018e6498c601866317a60184618c86318062980619826097e6918c619806118a6219e6a17e609665b03c5a9785a17859178319785896057a92c6320c632062318e1318e1318e1318f5318e1398c2184c6320e130cc6320f5370c6320e1398c6324e63d0c9324d7324e1384e63984a384e1358e1398e1384d2358bb348c92ccb63c4b3074b93c4b43c4de3c4b13c0af56180301806018063180631806317a6019068980600be6018c64980641e468980631806198c6018c5e9806118a601866098063186609865f9ae6298c62988631885996c0e1725e1685e1645e1c45e0bc5815ea2380c8380c8380e0380e0300e0300e03c8f3380e0320c2174e0320e130ce0320f339ce0320e0320e0300c9300c83c858380c0380c8300e033ce0320e1380d6360cf300c42d8c42c01b2d4c42d0f12c8c42c4b02bd4e681a0681a0639a02e0b6689a0688b468190680b26818e6b9a22c1a0729d6639a0249a2681a26808668988681842b8ac1f1ae6d9ae199a2621ae618aa2a1a2639a2620a65e9665b0345a9605a1665916058960578a428ab0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_24 : wideChunk book at1 at2 0 24 8 0x380e0380c8320c0380c0380d0380e0308e0380c23807c300e1300e0340e0300e0308c02f4e033ce0308c02f4e030cc02f4e0308cf310e0308c1380bf2fccf300dd2d82b2d4dd2d0dd2c0bc2c8dd2c4e82bd44700f6701906017a701906017a70190681ce70190701c0701906418070180701a0701c0641c06018c601c0681c0601c0641807019e70190709c06b1ac6798062166621f21516a621d866964621627395e9fb00c0300c0384c8308c6300c7384c02f4c0304e1318bd3007a318c031cc9318c130cc62f4c0308bd1e4c6300c5304c3304df300bf2fcc62f4c0308c5310cf350bf318bb2d8292d4bb2d0bc3e0bb2ccbb2c4ba2bd4e700f07019070184701906017a70190681ce70190701c0701c07099061180701a0701c0641c06018c601c068182601c0779807019e70190709c06b1ac6798062166621661416a6216866964621627395e9fb00c0300c0318c0300c83acbe300c02f4c0318e1318c0318bd300c8170c0318c02f4c6300c62f4c0308c5300bd304c0318bd300c22fc37314c6314c4318bd2ecb609cb52ecb42ccb22ecb12ec772c0af4fdc0640ec3a9c0641c0641843a1c0641c264186399c0641e6641ce391c0641c0389c0701c0601c060190759e6381c0701907018063180701e42d9c0601c0641807019e7019070882701ac1b19e60188581885984c5a9885a166591887b96057af6d0340d0340c7340be3cc70340c8308d039cd031cf5344f3344d03445a3406f31cd039cd1340d1340e7344c4340c239c6e100ce368ce0d4d1310ce30cd1310c7344c42f8bd328b3094b5328b42ccb22c0b1328b03286d561c0361c0641c0611c0641c2619c0641805e9c0641c0701c0701c270180701a064184701907018063180701a07498070190601c0679c0641c2701ac6b19e60188581885b0485a9885a1b859188589ce57a7e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_32 : wideChunk book at1 at2 0 32 2 0x380c8308e0380c0380c038071340e03806a380c0188c0180e0340e0380c2380c8300bd208e6300bd38081320803405a3a4e5300e0138c0380cf38046108e00ec3833cc02ccb60b4b51fc7e2c0b42ccb22c0b12c0af54dc0641843e9c0641c2619c0641805e9c0641a0739c0641c064184701c0601c0601c0681c0701907018063180701a0701807009a601c0679c0641c2701ac6b19e6018859988598585c1885a16659188589ce57a92 = true := by decide +kernel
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
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x108400f83c0e8380d8340c8300b82c0a82809824088200781c0681805814048100380c0280801804009665b0005a9605a1665916058960579be = true := by decide +kernel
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
    if code < 66 then
      decide (next code = some t) && wideEdges book next width ts tail
    else ExplicitSingle.check t (book.symbols[code-66]?.getD 0) && wideEdges book next width ts tail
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
      · exact ExplicitSingle.sound cut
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
def book : Codebook := ⟨[],#[0xa7,0xab,0x18b,0x97,0x187,0x5b,0x57,0x147,0xb3,0x375c70c,0x145820c,0x228e794,0x1268a2c,0x2692084,0x65924c,0x20c184,0x155c70c,0x32da690,0x323,0x163,0x278f34c,0x70c184,0x53,0x63,0x113,0x123,0x303,0x33,0xe3,0xa3,0x93,0x143,0x114d258,0x318410c,0x114d268,0x92ca68,0x35d1458,0x59678c,0x14b,0x3186090,0x313,0x334d268,0x153,0xf2ca68,0x4b,0x10b,0x2b,0x8b,0x37da690,0x30e28b0,0xa69258,0x334d258,0x186090,0x1a3,0x8f,0x193,0x9b,0x4f,0x27975d0,0x20b,0x223,0x659268,0x35d30e0,0xcb,0xd3,0x6b,0x73,0x5975d0,0x67,0x11b,0x10f,0x117,0x2f,0x213,0x37,0x127,0x87,0x17,0x27,0x1b,0x47,0x107,0x125870d2,0x10e690e,0x10e794a,0x145a690e,0x10e690a,0x145a690a,0x18734de,0x92eeb0a,0x125870ce,0xc7,0x20f7d82,0x20875d06,0x10e6906,0x20f9e06,0x20f5d02,0xa2f9e02,0x20f5d06,0xf,0x124f5d02,0x20875d02,0x2aae794,0x37d924c2,0x39e124c6,0x35d124c2,0x35d124c6,0x37d820c2,0x35d20846,0x39e020c6,0x35d020c2,0x39e0a2c2,0x35d020c6,0x35d20842,0x10e6912,0x125870d6,0x10e7952,0x10e794e,0x145a6912,0x18734e2,0xc3,0x2eb2884,0x92eeb0e,0x2eb28e0,0x207,0x2a8e794,0x1268a0c,0x124f7d82,0x124f9e06,0x124f5d06,0x1459268,0x10ca68,0x31e1868,0x52ca68,0x269010c6,0x279410c2,0x26914586,0x26914582,0x269010c2,0x2eb092c2,0x20f5d0a,0x20f5d0e,0x124f5d0e,0x20875d0a,0x20f7d8e,0x20f7d8a,0x20875d0e,0x20f9e0e,0xa2f9e0a,0x124f5d0a,0x20f7d86,0x20f9e0a,0x289072d2,0x75f1846,0x31e30d0,0x70d2586,0x70d2582,0xf2e8b02,0x70e0906,0x278e0902,0x39e30d0,0x243,0x30e2890,0x9a6890,0x20f9e02,0xa0f1e06,0x70e0902,0x3f7c70c,0x126820c,0x30e2090,0x70c268,0x92eeb12,0x3b,0xa2f9e0e,0x124f7d8a,0x124f9e0e,0x26924c,0x10c268,0x269258,0x1860e0,0x1868e0,0x72ca68,0x4928e0,0x6594d0,0x124f7d86,0x124f9e0a,0x1d7c70c,0xa0f1e0a,0xa0f3e86,0x28871e0a,0x28871e06,0xa2f5d06,0xa2f9e06,0x1f,0x72c9a4,0x334d4d02,0x375d4d02,0x334d8e06,0x3b6d8e02,0x334d4d06,0x334c1842,0x375c4902,0x334c1846,0x3b6c9a42,0x20f3e82,0x20871e06,0x20f1e06,0x20f1e02,0x20871e02,0x39e020c2,0x39e020ca,0x35d020ca,0x228f34c,0x35d124ca,0x37d924c6,0x39e124ca,0x33e820c2,0x31e20846,0x31e020c6,0x31e020c2,0x31e20842,0x20f1e0a,0x125870c6,0x318475ca,0x318475c6,0x72e8906,0x72e890a,0x27ae8906,0xf2e8b06,0x31866d82,0x31846582,0x35946582,0x338c6582,0x39a46582,0x278e0906,0x10e6902,0x31866d86,0x31868e02,0xa0f1e0e,0xa0f3e8a,0x28871e0e,0x20f3e86,0x20871e0a,0x334d8e02,0x70e090a]⟩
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
theorem g4_0 : wideChunk book at4 at5 0 0 5 0x442211088442209587c7e211052c4220a58825530a58f9c123108847d311f47c411f3499c7e20954aa40a6d21c148a55229148a44aa7d9c705223d486e52295486e522952a5961a3d48a44aa619c715223da2d8671c148906b9c12a5d31710884422110882561f1f88442206e52a2a21104aa611f1047a9621108fa623e6e884d2671f384412a952e956e070381c0e07033e593648b81c0e0703814b3647b38dce052a95c0e067b3a6ce05a3666c707033ce08f70155a45229148a4522553ece5229148a45225586a5671c122a45225530ce5223da2d867291ae9847931 = true := by decide +kernel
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
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x33198cc6633198cc6647e20cc4833198cc52b22209166331209246331988f6444198cc8fb2d94c93819ce0c638310de6248130e04b34d1d8ec763b1d8ec763a988f475211d8ea423a982ea823b1d48249191d8ea60e0a08ec7638a08dc68e0513813ce04f37934e04c2e92cd3e71619c8f673399cce5a3459ece679619c706724d9c8f6723d9c8f5a2e9ae90679612048671619cce5a2559ece37b3cb4ce38351a6cf6733cb0ce37254e070681616859679619e582c00128cc26130984c261289c4aa612a5d4c23d305d4c26130954e255308f47a54ba704c260ba954da55305d4a9c0b2834c23d34994aa60de9538a40f69847a5d2c94382612095381c116c7a3d208f4823cba8f48241208f2ea3d248f2c1b8e090419449e5040935064c4212c86d62b158ac562b158ac4aa622e705623d5870562b158ac56254e090562b11e8f562b0deac5645cb0988b9c1588f3812158ac8ca622e71562396f188b9c158904a974e084ac11eb0582c160b0582c130b3582c12490582c130ab472c160904923160b04c17540b0582bd40ae569c0a2708b1c09e6f269c0985d259afb259379c2b2592c164e8592c964b0592c9bcb252ac9646e592c9646e4aa616515382c164926f37d64a58aaca2a70582c9bd144c2c96098899c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x91a46468f91c8e472391c8d9f259224646a591a45220191a96468f91a96466e91a964890671c51e7891c8e472348b3d225d9224646a5489ee472367b3a489191a9568d9921c24690679811e8191a3d3b671619c8f673399cce5a3459ece679619c706723d9c8f6723d9c8f5a2e9ae906796120486723d9cce6aa559c7048b3cc0ce38351a6cf6733cb0ce3733dac6f681616859679619e582c20528ef379bcde6f379bcde6eb85bca56f379bca570440e0de6f379bc8f6ea4620906f37a3ede4ac41227648b71225347989204d3792cceca27128a44a27128cc4e2b2449490a5538da6633528ce5a96142954da69969a6cc8122a44a26596c967250bad866241af174badd28d3382559c703a70a8542a150a8542a150a8542a150a8523e150a8542a150a854291f0a8542a150a85296150a47ad56b0a8542a148f854294acf5aad56a6c23d1e9047a411e5d48a412090479c122924917524704820cce662b204c4862620c964373198cc6633198cc6633120cc47a5138cc4833198cc663311ea5662411ec84e33198906633120cc482490ccc47b219acc6624d988e529ed988f4a32d90703832992942eb31208b7311ecc6633198cc663319ca466331208f6624198c85233198904923198cc47b2148cc6633996ca649c0ce702b1c0c86f31a409870259af = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x521c148a55229148a4522912a9f671c1488f521c0e0565229548a5521c54a785229548a54a965868f522912b0138338e0a4479c090a45236530ce38a3d02a447b45b0ce3829120d737a54ba96b9ce0e752b9dcee773b9dce95803f4e0e747b9ce0700139d4ae752b9d4ae752b9d4a952ca611ee7739c1cee77e9c1ce8f38121cee77ea61fa7173a3dfefe7e9c1ce904a9752a5d46d48705229548a45229148a44aa7d9c705223d48703822948a55229548a5522952a5961a3d48a43829148d7509c148a46ca619c715223da2d8671c148906b9c12a5d4132a954aa556a945a25568594a9c168954aa5568945a254e0705a164b0b42ca5534975a254b4b4301b88e95382d12a5d5c2dd6a584a9b9da955a160b0b45a16568592c20d685845b44a25128944a2512892aa75128944a24aa994aa25129144924aa6148a24fa792aa6481b8ae6e761bdd66e321b800597518293c15bb2c6733948ce84b39c0ce97b3948ce973764cce48bf59ccf2c2919ca467375aa956733cc0a46ea959ca4674b51ca44aa852a9567338e2ce671c0f374295d0e8743a1d0e874339c2e8743a120e8702454892743a1d0e847b8122a4493a1d0ce5225542913b244029134a3cc690269bc9669b7658ce672919ea4944adbb2852b3a528f9433a548f5a4a19d2947a9250a55249dbb2667245face6796148ce67375aa9567b819ca46725542ce671d3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0xa4382914aa45229148954fb38e0a447a90dca452a90dca452a54b2c347a9148954c338e2a447b45b0ce3829120d738254ba582b968ea58331649e74e954aa552a414a5852a954a90479814a8f529614a584811d0a453e120ac862800c964369148a45229148954fb38e0a452290dca54529148954c23d488f52a9148d94c3391ea447b45b0ce5235ce2952c15cb0ec2d004b0562cc58e04b39510884422110882561f1f88442206e52a2a21104aa611f1047a9621108fa623e6e884d2671f384412a952e961f2583f969b858631649e70259c2fd2c3f51efd7ebf5fab47fcc1fb302c3f4e0fd47bf51efd47bf51eb45d25521302c24090fd2c3f5fb304acc1fa6f98181fa70994c660fd98161fa6e5a1b8dcb42cad0b3302c4c0b0580225182a3e0b0582c151f0582c160aa547b3d1e7082c160a8f82c160b0547c151f0552a3cf109844160b0582c151f0552c1e0d0582c151f0552b3d9d0547c1520d45a33d225843948a452a9548a45229148a4382553ece3824548705229148a452a912ac3671c122a4521c148a467408e0ce382911ea45236530ce38a911ed16c338e0902429120952ea54ba89290e0a452a9148a45229148954fb38e0a447a90dca452a90dca452a54b2c347a91486e3780d48a467260baa4479c090a45236530ce37a911ed16c338e0a44835ce0952ea1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 6 0x14aa552a9520a548a954aa548295227147a94b0a52c9648e763a9f0906243135024b21b48705229148a4522553ece52291486e52a9148952cb0d9c7048a9148d94c3391ea447b45b0ce522552a5d2c15cb0ec2d1a4b0642c93ce04b38310884422110882561f1f884414b108829620954c2963e7048c42211f4c47d1f1047cd2671f882552a902c15cb07f2d14cb0c42c93ce04b3734aa552a9520a52c2954aa54823d22a547a94b06e2c240ae85229d88a6721145064b21b0a852954b0a85429210a674154b0a852954a7b8542a150a47c320d0a8542a150c85c2a14ce52346148f2ba3cae8f3b23cce90289c0966c214a5854294b0a854294b1f82c2a14a5529ee150a854291f1f9ac2a150a85432170a8547e21348523df28f2ba3cec8f33a40a270259a7 = true := by decide +kernel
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
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x70381b8e06e38164e058381b8dc6e38164e058419c0e2702f980b0714e960dc583717490484115c0a563c9a504522f13d026b3272a594aa412a954aa556a945a1652a705a1652a705a1652a5d4a96520864aa412abe4aa4168be4a24968595d13d2a70482316859492192a702caf52a952cad178b437254e0595dad0b0ba02a54e0b42ca54ba59252e52eb43ea5516b445a5516b43f254bab8372dcdcb62c25cdcb52e254b0b42c96004b42c96494b42c96094b42c96409072c11e8f582c160b0582c11e9859ac11eb0582c160905826156b047ac11eb0482c124b0482c14a8f45260baa048ac1608f582c1647058ac160af502b95a70289c0a070279c09c00269c0985d25a638f47a3d1e9047a411e5d47a412490479751e90472193a034823ce08348a391e6f389c120432893ca043279109a43261289662ead1eab47aad56ab55aad56ab55a6140ab47a3c90ab47aad1cab492ad20ab47aad1eab55aad56ab4c23d22ab55a4d56ab561c140ab55aa94096549c0a270011c0a070271f49a7026174969463d1e8f47a391e90479751e8f00a3d2092212411e5d49a411e5d4223d1c8e389c4e28e219449e502193888a821930944b305c0e06e381b8e05938160e06e371b8e059381610670389c0be602c1c53a5837160dc822893ca07926a08985e25a049e5e389bce26f3c1c4f66f3896ce25a219c4906f221c4de44389a0de712d9f4b44438924de78379e088a8379bcb479379688679279bc8a6f221bcf05a3c968f25a37968886f2116cf26f23247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x3311e8f6633198cc663319c5d523311ecc6633198cc6429122cc47b311ecc4833124cc483311ec8382914a9145331988f663311ec866b3198ce65b299270339c0ca70291c0c86331240987025a638f47a3d1e9047a411e5d48a412490479c12290472193a0a4823c907048a391c5d471c1204333998ac4332110c4422610c9662f3198cc6633198cc6633120cc47a5138cc4833198cc6623d4ac84e33198906633120cc483311e90243219acc6624d98906623920484a32d94c9641c128703719cdc6537190fa624913124092592d3647a3d1e8f4723d208f2ea451e0847a4124424823ce0914823c905d47a391c60471c52043339998e4332110c6422610c9660a3d1e8f47a411e9047975228f03a3d20924823ce0914723c907047a391c60471c1204333b198a4362110c4422910c965e66130984c26130944e254ba9847a5530982ea6130984aa712a5d4c23d30982ea553695482611e5d24254b2984d2652a904c238ba484aa60de954825120b74ca611e8f2c944b24f2c938fc4d25930b24f2c92d485323d4c8f532994ca6532994ca64c2814c8f479214c8f532394c92532414c8f4c23cbaa647a994ca653299308f5323d4ca649a994cc3502454ca66128132c13815ce072382f4e06b3e94ce0522e93d3ac7a3d1e8f4723d208f2ea3d1e0647a41249047975228e47921208f2e921068e471c4e2714710caebb2b10d80445f90ca44a25994 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x1bca552b79bcde6f295bcde6eb85bca56f3794ade6f379c0a46f295bca56f295bca552a29bc906f23dba91521b9bcde6f3794add48b7dbcde673792aa1489d9227448b89227347989204d3912d31d2a954aa552a9520a548a954aa548295226f52a951e8f242448e714323d4a605297cde7a3b1d4f87a34914c442269109660b79bcde6f379bcde6f37920de52b75c2de48379bcde6f2954ae04ab79bcde6f241bc8f6f295207b6e9b9bede6f3791ede52ae1bcb42dad1ba915a174e27b371d8dc74371ccd2624913524533f12d3652a954aa552a9520a5382954a0d52a954a9047a44dca55298104a54823cc08e2f9c4f4766e1d0f4732298884bf2212cbcc8a45229137244ba912ea45229137244ba582e91d22704897d225d48ae8c05d3721894763a9d0866240934f24b3d1a4bcca27128a44a27128cc4e30db6954e36998cd4a339429438255369a65a69b2a44a1c1289965b259ccc4836128704badd2ad33825148905a82d6a6d5a9ad72695a92d6a0c4371e8947a3d1e8f44a3c8a0b47a41128f3c17d1e8f47a251e8847a21208f44a41128f441c11e8f44a3d10905f241128f441c11e904423d105f2a980d89044a3d105f5f17cd85f36236ce2c3391ece673399cce2c338bab568b3cb0ce3833cb0ce38338b08f243391ece47b391ece3723d12ce2ea3d18b536b5d24cf2c24090ce3823d10ce671619c6e671c19ed62c33cb0ce3833cb0ce3816086ce45b38fad55cb3cb0ce3eb3cb4ce38350dcd33733cb0593cb38dc6e21b48b0d137340b0b530b3cb05821b3cb05822401 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x4aa552a955aa5168955a1652a705a2552a955a2512a70382d0b2954d25d68952d2d0b0953896506b44a97570b75a1616a6e76a5568b42cad0b0b42c9b90cba2bae8fee3399acc8ba272e8285925a6ce070371c0dc702c9c0b070371b8dc702c9c0e27030180b0714e960dc5837160dc844115cd6ec3cbad04642f3a886e92f11e8f47a3d208f4823cba8f47a751e90492411e5d47a411e71479211c8f389c4e0902195cd67f2192c886921990944e2f3209049241249049240b2904924924904904d205948239207148120be6037248dc924095cd67f221cd02644092cbc4f2f348a46f38548a451291d0a45229144a45237948a552290dca452290dc954c2919c705129124de6fa914ae752338e0a252379b2985228930e6671c99c10670499c6b6718d2a0045b4aa552a954aa548294c0a5528454aa552a411e91371094aa548294f6603d91d1c8f301c4be713d3941e7c3d3908a63212a0884b33bc0e06e381b8e05938160e06e371b8e059381610670389c0c06038920f65837160dc5838a75045707158f26941148bc4f219acc9e70419c8f673399c91672459cce5a3459e58671c19e8b671c59c8b47a259c8f672451e896722d1e896723d9c8f5a38dae90679612089671f51e88672459c914583d9cce67b5916cf2c1f81cce3833cb4ce37a2c88ce45b3922d53f254fccf2d1f8f2ce37a4488d469b3d16ce3733cb4ce37ad0fcd93eb4116b42db3cb48b2233cb4582241c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x19cce673399cce5a3459ca548b399c58673399ed62c33d9c5867a459ca52c2299cce6aa559ece67a459ca56a34d9e916733d22ce52b4168cf2c2d1205f7c97cfe7e3a17ccaba28160965836a5aa552a954aa552a414a5852a954a9052a28b0a5452954a8f47a44f4a547a9522a52d2408ef8243dd127c2431d0c500b92cc152a954aa552a9520a52c2954aa5452954a5852a294aa547a3d22a547a9522a52ca408ef6241fd1274243150c560b12cbcd2a954aa552a9520a52c2954aa5452954a9052a294aa547a3d22a547a9522a52c2408ef5243b112f4243cd0cf20aba4bcebb5daed76bb5d68956835da0586ba95aed72d35daed04a965a0d72c34122d75296114d76bbc52ad06bb4122d752ae1e0d06bb4122d752ad120702fa14be7f3f1d0be655d140b0722c2f528f0369c11470381b8e06e38164e058259c090700c228ac70451b9107d441b9107045164da70461b8e017371c0b0700b160867022855d27d3822d168b221c08c5837160886e21160e45925250ce2c3391ece2c338b0ce673399cb468b3cb0ce3833cb0ce38338b08f24338b08f243391ece47b391ece47ad174d74833cb09024338e08f45338c0ce2c338c0ce2c33cbed62c33cb05f41338e05821b399cd54ab3cb0ce3833cb4ce38351a6cf2c338dccf2c338dcef2c338dcd02c2d0b2cf2c16086cf2c16086f2e90e0705229148a4382553ece5229148a4372912ac3671c148a437290dca437291227077254b2982eb38b0a43829148d94c339488f68b619ca46b29120582b960fe58401ace658321649c7025a63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x52a954aa552a9520a52c2954aa53d9e03ca552a3d1e8c3823114a552a411e5a52a3d4a5852961204742920fe893e120ac86280609669a552a954aad528b44aad0b29552ad12a954a96568bc5a254b2b447a554a59452d12a594d25d68952d2d11e955296514b44aae16eb447ad54ab54aad0b0b4482d120905d3e5747f719d0da655d13d746d2c92d48521c148a55229148a4522912a9f671c1488f521c0e01d5229548a5521c54a785229548a54a965868f522912b0138338e0a4479c090a45236530ce38a3d02a447b45b0ce3829120d737a54ba582b960d68b07960cc5927ab4e73839d4ae773b9dcee773a5600fd3839d1ee7381c038e752b9d4ae752b9d4ae752a54b29847b9dce7073b9dfa7073a3ce04873b9dfa987e9c5ce8f7fbf9fa7073a412a5d4a974b0572c06d16dc2c318b2bb52148705229548a45229148a44aa7d9c705223d48703822948a55229548a5522952a5961a3d48a43829148d7509c148a46ca619c715223da2d8671c148906b9c12a5d2c15cb06b459d4b0662c93d31c7a3d1e8f4823d208f2ea3d1e48462412490479751e8e47921208f3823c908e479c4e2704810cae157610cd6443a90df84a27994c361b0d86c361b0d86954c35ce0c347b0ce0c361b0d86c34a9c1868f61a3d1ec3619bd86c36ba60bad73830d1e702430d86fb4c35ce2c34725df4d73830d20582b960da5835a2ca65833164047025a75ce2c160aece48a3c8ece47b391ece47b391ece30338b0b45d34520cf2c24034ce3816086ce2c2448ece48b3922ce48b3922ce48ad174d73833cb05d23b38e05836b399c58673399ed62c33cb0ce3816086cf2c338e0ce673552acf2d338e0cf2c338e0d469b3cb0ce3733cb0ce37340b0b42cb50b0b42cb3cb05821b3cb0580cc01 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0xa552a954a90529614aa5529e0f02252a951e8f22a454aa552a3d1e9152a3d4a5837161205742a24ae893b224ce8d2890c9662e14908542a150a854294aa55a416150a4842a150a85242148f85295207886436150a854291f0a47c294a903c432170a854291f0a52ad56ab4852d0b0b42ca49f2922ba48ec0b33a48a2922b964969b60aa5529e20aa582a960aa582a960aa582a420aa582a960b0582c154b0582c159ca548c160aa582c160b0552c26110582c160b07834160ace523452a8f0d23df28f2ba3cec8f33a40a27025a5ba510a954aa53da954a90529614aa552a414a7848a954aa547a3d22a547a94b06e2c240aef844c1112e54499d1a512192cc1528814aa552a954a90479614aa5529e14aa52c2954aa547a3d22a547a3cb06e2c240aef64495d12764499d1a572192cbcd229148a452290e0954fb38b0a447a914aa452a914aa452a914aa448a9606952ca611ea447a9548a43829148ce811c19ca43829148d94c33948d16c338e0a46ba54b0572c1b4b07f081d0b0652c940e04b50f48705229548a45229148a44aa7d48705229148a452a912ac35223d4aa4521c148a467408e0ce382911e702429148d94c338e0a447b45b0ce3829120ce38254ba580d160da5835a2cea58291649e7025a7ea4382914aa45229148a4522553ece382911ea4372914aa4372914a952cb0d1ea4521b8de1f522919c982ea911e702429148d94c338dea447b45b0ce3829120d738254ba582b960d68b3a960cc5927a75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x1c0e06e381b8e05938160e06e371b8e059381610648389c0b46030120e0482c1b8b06e2c9b90c822b9acfe7934a08c85e2790c966726130984c26130944e25530952ea611e982ea6130984aa712a9847a3d2a5d38261305d4aa6d2a982ea54e05941a611e9a4ca55306f4a9c5207b4c23d2e964a1c130904a9c0e0592b964da590a1f8a60c049649e5925aaba247a8944a25128944a24c29d44a24924144a24c1754ca251241248c5128930a048a8944a15027d3c70109c03a70121bc227004174026bf81c0e270371c0b2702c1c0dc6e219b8e059379610670389c4c06038920f66038960dc582ca11050435bdcf2e441190bc4e2192cce446231188c46231188a62251148446229088a6140a588c452092464462298502462311882821f0e38080e01c3808cde0d3801cba0634fc0e071381b8e05938160e06e371b8e0592e9610670389c4c0602c1c53a6038960dc594321904570d9fcf27341310bcc02192cc9d21c148a452290dca44ab0d9c585223d48a55229548a552295486e522454a7b4a965308f5223d4aa4521c148a467408e0ce5229148d94c33948d16c339489068a54b0572c15cb057391d8b0672c944e04b50f448f47a891ea247a8944a251289449853a891e8f242891ea2482891ea2482891e982ea891ea247a8944a251241449853289448f5128948a347a8944a15027d3c702b9c09670369c0d67d349c0a45d27a7e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 2 0x148a452a9548a45229148a4382553ece3824548705229148a452a912ac3671c122a4521c148a467408e0ce382911ea45236530ce38a911ed16c338e0902429120952ea54ba582b960da5840049c458291649e7025aa28f47a411e90479751e90482411e5d47a491e58371c120831107c3c8112a0c14840190d = true := by decide +kernel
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
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x70381c08670419b8e06e38164e058219c09070219c1066e389b8e059381608670241b90270219b90270219610470219bce05a2d160867022960dc58219b88458219b8846c2b884da6a349b0a45527a7481068141a05065e41a09064434111061f422083c832210cf2794110c3a8240a090282408710057359fcd67335990964e2592cc96ce26f389bcf0713d9bce25b389688671241bc887137910e268379c4fc7d2d110e249379e0de7822068de6f2d1bc885a219e4326f229bc886f3c168f25a3c968de5a221bc845b3c9bc8c7239060f86a359a8c654002a8b9ecf07b3c1ec847b3d1ecf0163d910f615241e4d0783c114f0143d04cf0453c1e4f077221a4ec753a1a4e6693114c9a7225991e070381c0dc703710ce047309c0b04338120e043381b8e26e221c08e12381608670249b8e04337108e0452c1c08658219c08a6f221c08c5a2e160866f23160846e21160866e211b02210369b0d66a3492c96a3fc9045241089042241288e450712088490692094682111418422282c864523118944621908a46733194a46431988a44c2592cc85d2e974ba582e984be5925174905925174905d25174b0602c97cb20a2e91cb24a2e824b05d25164ba59211748a4a04164865e039748a5c2d16c8c5a2216c885a22164845821164865821154ae062b15496542992ca4aaa9208a48211208448251208a04241189246241280642228088445218048a462291088432113ca24f2813c9c002692c984b2598f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x47a3d1e8f4823d208f2ea3d20924823cba8f482390c9d202411e704891d1c8f379c4e090218dc602f218fc881621838940431730984c26130984a2712a984a975308f4c17530984c255389847a3d30982ea5536954c1752a704c23cba484d2652a9837a54e0984717490974b254e094481646c59171643e7e0a8481a59051647c9b23d1e8f47a391e90479751e8f1ea3d2092212411e5d49a411e5d479211c8e389c4e28e218d05a26218f0881a2183094023051e8f47a3d1c8f4823cba8f478ed1e90492411e5d48a391e484823d1c8e389c4e28e218cc5825218e888142182c94082f3c07270219c110703c1b910703c1b8d07021964aa70229c08670371c4dc702c9c0b043380e0dc70219b8e0583810cb04338114de702d168b04338114b06e2c10cdc422c10cb24a141b4d880391a4d8522a93d47c40dcf0883c220f036229b06a88440d1108844a20668744221108944a1d1089441b0d06c4695d0a572b9c8ec113395ca27225994e03238228e070371c0dc702c9c0b03138120e030450bce08a37220fa8837220e08a2c8b8e08c371c05a6e38160e02c2c10ce045158a8fa7045a2d164438118b06e2c110dc422c0a4b24a1415c426b0c1d420660313d5545228f68a3da290c8a13a28f68a131ed1448450948e8a12221148944a1d10483da1cf623431b50a6d3f9f0e86d32958a02225994 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 1 0x2891e8f5128944a2512891e9853a891ea2512894490512614ca247a891ea24828924a2482894a8f45260baa048a89448f5128948a347a8944a15027d3c701c9c06470209c0401b0b9c01e5d02a63 = true := by decide +kernel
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
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x81208a48211208448251208a0f241189246240388e422283484452191418462291088432102c14090401c0c050200c040100191 = true := by decide +kernel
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
    let code := s % 256
    let tail := s >>> 8
    if code < 22 then
      decide (next code = some t) && wideEdges book next width ts tail
    else ExplicitSingle.check t (book.symbols[code-22]?.getD 0) && wideEdges book next width ts tail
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
      · exact ExplicitSingle.sound cut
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
def book : Codebook := ⟨[],#[0xb3,0xab,0x18b,0x27,0x2b,0x8b,0x17,0x87,0x57,0x33,0x47,0x6b,0xa7,0x1b,0x97,0x9b,0xa3,0xf,0x93,0x5b,0x4f,0x4b,0xe3,0xd3,0x193,0x67,0x53,0x63,0x117,0x2f,0x213,0x10e690e,0x124f5d0a,0x20f5d06,0x20f5d0a,0x20f7d86,0x20875d0a,0x10e690a,0x20f9e0a,0xa2f9e06,0x124f5d06,0x20875d06,0x127,0x8f,0x2692084,0x155c70c,0x3186090,0x334d268,0xf2ca68,0x70c184,0x186820c,0x1068a2c,0x45924c,0x145924c,0x492084,0x1268a2c,0x20c75c,0x228e794,0x20c184,0x65924c,0x35d124ca,0x35d020c6,0x35d020ca,0x37d820c6,0x35d2084a,0x39e020ca,0x39e0a2c6,0x35d124c6,0x35d20846,0x114d258,0x10c258,0x186090,0x10b,0xcb,0x10c268,0x114d268,0x59678c,0x35d1458,0x4926d8,0x269010c6,0x20f5d0e,0x269010ca,0x279410c6,0x2691458a,0x26914586,0x2eb092c6,0x10f,0x27975d0,0x334d258,0xc3,0x37,0x3b,0x1f,0x70e0906,0x70d2586,0x70d258a,0x10e6912,0xf2e8b06,0x70e090a,0x278e0906,0x147,0xc7,0x1860e0,0x223,0x124f5d0e,0xa2f9e0e,0x20f7d8a,0x20875d0e,0x20f9e0e,0x334d4d06,0x334c1842,0x375c4902,0x334c1846,0x3b6c9a42,0x334d4d02]⟩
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
theorem g3_0 : wideChunk book at3 at4 0 0 1 0x1b8d1b939b9b9b9b9b9b9a9f9c0d1b8e1b8d13999b939b939b939b939b939a989f0e1b9b8d1b9b9c1e8d1c0d1b8e0d0f1b9b9e1d9c0d9b8e1d1c9c0d1b8c9b0d1a8fa0e = true := by decide +kernel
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
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x272727272727191c2327272a2727271c1c235e27272a1c272329271c27281b1a26255d5b5c255b4148244418432cd3a093939393938c9398139393a093938e1213919393938e0e11938e1398158d18a82819281928192620238ba1166a634a64ea6a6a6a6a6a66ab4a834a638a6344e66a64ea64ea64ea64ea64e6a32b234a6a634a6a6a860b0a834a638343ca6a6ae76a836a638acaaa834a632a4346a3e60a06084689e6096620097e727272727271927302727273327271c1e2723273327271c1c23271c2723271a3129501e51324e1e4a2f4642422cda1a2b1a2b1a311a301a2b2b2b1a311a30211a1b1a2828301a1e302b302b30212b2d5042512e4d2d492c4517422cb393939393938c93919393951393938c93919593938e0f139194938e139413930d92a827a712a6922411220c21166e0e0e0e0c8e0c8e0f918e0f0e0c900c8e0d118c8e0f0c978e0d0e0e8e8f8e8d0c8ba625a50ba48c2411218ba1165e0e0e0e0c8e0c8e0f8e0e0f0e0c900c8e0f8e0c8e0f0c8e0d0e0f0e8e0d8d8d0c8ba380230ba28c220ba18b21165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0xe120e0e0e100e0c8e0f8e0e0e0c8e120c910e0d0e0c8e0c8e0f91900e0f900d0caeaea02ea02ebd28192392a2165e846e84ee8e8e8e8e8e8eaf2ea46e84ee8464ee4e84ee838e84ee856e84ef0327038e8e8e8e846ea3eeeea46e84e4654e8e8cce8ea46e84eec78ea46e832cc50e6383eba3edc34b6569e680097e727272727271c271f2727272727721c7027232772272719271a27201c1f271a19715d706d335c2a4e32466e442cd191919195918f918f91919195918f980f94918d1193118f91b7940f91950f948d0b2eb7368badafa6972292a21669d049c9c9c9c9c7070c09c9c9d049c9d04709c8c9c9c9c649c8c9c709cc09cc4c58990c988c975b130c91c5d0cb3651a65276565656565656638671a651c651a27336527651c6527652b65276719381c65651a65651a676b671a651c1a1e6565666a675e651c6968671a6519661f651930623061345b2b4b30004bf393939393938c8e18139393999393998e1391939993938c938d138e1398138d0c94b20f30192e15250f2331a1966d0d158d158d188f980d1595958d180f98108d0d8d988d980d0f1815981597981596b130b0172dafa496a28ba1965 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 6 0x210709dca109e109e109e109e109e1082109d987e207212107212121210721072109c71061a1e121212121072109e1a1612121072109d98e21072106606120c8d98c0651c657465888140c001304e4ee44e4e4e4ee4384ee4464e4e4e4e4e384e464e4e4e384e3e46324e3e4e344c66f866ba66c854a08e8e528c59b71a3727373737373737353f381a371c371a27333727372737273727372735313e1c37371a3737383d1a381a371c1a1e37373c3b381b371c3a39381a3719361a351f30473045346e306331424bdc1c1c1c201c19241c261c1c1c1919191c411a1c191c191c2628191c4126201a19477c405d40627a5032472d452cbc181c0e1c1c1c1c3b1d331c33181c0d1c0e1c0e1c0e1c0e3b379b0cb3180c8f1c0e1c1c411ab31c0d33141c0d40c0331c33181c15bf9c15bf183b18b318331818109323beb71330b7a1180025ee0e0e0e100e0c8e130e0e0e0c8c8c8e198d0e0c8e0c8e0d0e0c8e1513100d0c8f0bbe203691303da88f2322a2965 = true := by decide +kernel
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
theorem g1_0 : wideChunk book at1 at2 0 0 7 0x9d049c9c9c9c9c649cc09c9c9d049c9c709d048c9c9c9c70708c9c709cc0acc0645450c848c83cc82d00185c00b36e346e4e6e6e6e6e6e6e6a7e70346e386e344e666e4e6e4e6e4e6e4e6e4e6a627c386e6e346e6e707a3470346e38343c6e6e787670366e38747270346e326c346a3e602a6022681c6014620a97a727272727271927302727273327271c273323273327271c1c23271c272327301929141e10320d1e092f0413002cda1a2b1a2b1a311a301a2b2b2b1a311a30211a1b1a2828301a1e302b302b302b2f2d1211102e0c2d082c0317002cb393939393938c93919393951393938c93919593938e13951194938e139413930d928787069286120391010c00166e0e0e0e0c8e0c8e0f918e0f0e0c900c8e0d118c8e0f0c8e0f0d0e0e8e8f8e8d0c8b8585048b840c0391008b80165e0e0e0e0c8e0c8e0f8e0e0f0e0c900c8e0f8e0c8e0f0c8e0d108e0e8e0d8d8d0c8b8302820b818c010b808b00165 = true := by decide +kernel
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
theorem g0_0 : wideChunk book at0 at1 0 0 1 0xe0e0e0e0c8e0c8e0f8e0e0f0e0c900c8e0f8e0c8e0f0c8e0d0e0f0e8e0d8d8d0c8b8302820b818c010b808b00165 = true := by decide +kernel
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
