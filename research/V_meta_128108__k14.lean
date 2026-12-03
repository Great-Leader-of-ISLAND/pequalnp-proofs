import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_128108__k14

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
def target : Nat := 4554616783274785408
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
namespace BudgetB11U2
open SixInputPrefix SixInputCompact MorningSuffix
def shortCode (s : Nat) : Nat := if s % 32 = 31 then (s >>> 5) % 2048 else 1173 + s % 32
def shortTail (s : Nat) : Nat := if s % 32 = 31 then s >>> 16 else s >>> 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 1173 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-1173]?.getD 0) && wideEdges book next width ts tail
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
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 6 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0xb,0x7,0x13,0x23,0x43,0x83,0x1b,0xf,0x103,0x33,0x2b,0x17,0x27,0x4b,0x63,0x53,0x47,0xc3,0x8b,0x93,0x3b,0x87,0xa3,0x183,0x73,0xe30080,0x1f,0x203,0xe30824,0xe30860,0x113,0x10b,0x37,0xe3,0x6b,0x2f9e590,0x2f,0x5b,0x67,0x2f9e180,0x123,0x171c124,0xf1c590,0x61,0xcb,0xc7,0xd3,0xf1c180,0x4f,0x107,0x143,0x31,0x2f9e388,0xb3,0x9b,0xf1c388,0x57,0x11c1060,0x8f,0x259e388,0x37d71c0,0x5551c0,0x239e590,0x1c3,0xe1,0x171c180,0x590430,0x49,0x193,0x133,0x379e180,0x1e71454,0xab,0xc1,0x29,0x7b,0x303,0x3f,0x31c590,0x17551c0,0xa7,0x1c1,0x1755060,0x69,0x97,0xf3,0x163,0x51c388,0x18b,0x71,0x91,0x89,0x153,0x1a3,0xf1c554,0x35,0x65,0x31c3698,0x6f,0x77,0xeb,0x121,0x25,0x51,0x2fa6180,0x11b,0x1c9,0x243,0xf24180,0xa1,0xc9,0x59,0xbb,0x223,0x31c1060,0xdb,0x12b,0x39,0x283,0xe7,0x213,0x824180,0x37d7180,0x5f,0xcf,0xb1,0x1e3,0x25d71c0,0xf551c0,0x2e9861c,0x2fd71c0,0x129,0x20b,0x187,0xf1d754,0xe5,0x14b,0x15,0xb7,0xd1,0x181,0x3fef3c8,0x171c324,0x2f9e380,0x1754180,0x1f6d3c8,0x37d6180,0x9f,0xe9,0x111,0x147,0xe30880,0x171c430,0x171c630,0x109,0x10f,0x11c3698,0x2fb71c0,0xa9,0x141,0x61c180,0x2d,0x117,0x2e24180,0x55,0x75,0xa5,0x125,0xf351c0,0x1e68a24,0x19,0x45,0xc5,0x1d3,0xf1c380,0xf1c524,0x1755080,0x33cb698,0x3698e30,0x95,0x1c5,0x381,0x13c9260,0x79,0x7f,0xaf,0xd7,0x127,0x161,0x1f76590,0x2f9e580,0x189,0x1b3,0x1d1,0xe3061c,0xf1c580,0x2f24180,0x33cb6d0,0x99,0xb5,0x173,0x403,0xf2ca60,0x11c171c,0x1755124,0x1755180,0x1755430,0x1f6e388,0x36d1454,0x16b,0x19b,0x1a1,0x383,0xf1e590,0x13c1060,0x1e71460,0x2e9e590,0x369861c,0x4d,0xb9,0x131,0x13b,0x149,0x151,0x185,0x191,0x241,0xf1c280,0xf1c680,0x1f24180,0x2e98630,0x3fa6180,0xd5,0x1e1,0x221,0x249,0x2c3,0x524180,0xf1d1c0,0xf2d1c0,0xf36590,0x13cb698,0x171c524,0x171c580,0x171ce30,0x1755460,0x259e180,0x25a6180,0x2e9e388,0x2f9f1c0,0x2fa71c0,0x33c9260,0xad,0xf1,0x115,0x15b,0x165,0x1cb,0x263,0x323,0x31e590,0x51c180,0x51e388,0x524080,0x524860,0xe1c080,0xe1c180,0xe1c554,0xf26180,0xf2e388,0x1156590,0x179e388,0x17d71c0,0x1f671c0,0x259f698,0x6d,0xcd,0xd9,0xfb,0x159,0x169,0x2a3,0x5571c0,0x630080,0xe1c524,0xe30660,0xf251c0,0xf6d3c8,0xf9e180,0x1671454,0x171c380,0x171e180,0x17571c0,0x1f54180,0x2f1c180,0x2f9e188,0x2faf1c0,0x2fb7180,0x2fef3c8,0x3698630,0x3754180,0x379ce30,0x3ed3698,0x3fd6180,0x85,0xbf,0xdf,0xef,0xf7,0x1ab,0x301,0x389060,0x3c1060,0x51d1c0,0x61c524,0xf1e180,0xf35154,0xf71454,0xf9e590,0x11c1030,0x161c124,0x1660830,0x1661080,0x1690430,0x1756590,0x179e180,0x179e590,0x17d53c0,0x1f653c8,0x2590430,0x259f1c0,0x2ea2180,0x2ea6180,0x2f9e190,0x31c1030,0x3fe73c8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xc0000000c0,0xf00ff000f00ff,0xf333f000f333f,0xf555f000f555f,0x15001500150015,0x2a002a002a002a,0x3f003f003f003f,0x3f003f007f007f,0x3f00ff003f00ff,0x3f3f3f003f3f3f,0x55005500550055,0x55005500ff00ff,0x55007700550077,0x55007f0055007f,0x5500ff005500ff,0x55555500000000,0x55555500555555,0x5f005f005f005f,0x5f5f5f005f5f5f,0x77007700770077,0x7f007f007f007f,0x30f33ff030f33ff,0x505055505050555,0x50505d5050505d5,0xa0a0a2a0a0a0a2a,0xa0a0aaa0a0a0aaa,0xc0c0ccc0c0c0ccc,0xf0f0aaa0f0f0aaa,0xf0f0f3f0f0f0f3f,0xf0f0f5f0f0f0f5f,0xf0f0fff0f0f0fff,0xf0f0fff0f0f5fff,0xf0f0fff0f5f0fff,0xf0f3f3f0f0f3f3f,0xf0f3fff0f0f3fff,0xf0f5f5f0f0f5f5f,0xf0f7f7f0f0f7f7f,0xf2a0f2a0f2a0f2a,0xf3f0f3f0f3f0f3f,0xf3f0fff0f3f0fff,0xf5f0f5f0f5f0f5f,0xf5f0fff0f5f0fff,0xf5f5f5f0f5f5f5f,0x1515151515151515,0x1f1f1f1f1f1f1f1f,0x2a2a2a2a2a2a2a2a,0x3020302030203020,0x3030300030303000,0x3030303030303030,0x3377337733773377,0x3737377737373777,0x3a3a3a2a3a3a3a2a,0x3f003f003f003f00,0x3f2a2a2a3f2a2a2a,0x3f2a3f2a3f2a3f2a,0x3f2a3f2a7f2a7f2a,0x3f303f303f303f30,0x3f3f00003f3f0000,0x3f3f2a2a3f3f2a2a,0x3f3f30003f3f3000,0x3f3f30303f3f3030,0x3f3f3f003f3f3f00,0x3f3f3f3f2a2a2a2a,0x3f3f3f3f3f2a3f2a,0x3f3f3f3f3f3f0000,0x3f3f3f3f3f3f2a2a,0x3f3f3f3f3f3f3f3f,0x3f3f3f3f7f7f7f7f,0x3f3f3f7f3f3f3f7f,0x3f3f3fff3f3f3fff,0x3f7f3f7f2a2a2a2a,0x3f7f3f7f3f7f3f7f,0x5500550055005500,0x5555000055550000,0x5555555500000000,0x5555555555000000,0x5555555555005500,0x5555555555550000,0x5555555555555555,0x55555555ffffffff,0x5555557755555577,0x5555557f5555557f,0x555555ff555555ff,0x5555777755557777,0x55557f7f55557f7f,0x5577557755775577,0x557f557f557f557f,0x5f5f5f5f5f5f5f5f,0x7777777777777777,0x7f2a7f2a7f2a7f2a,0x7f7f7f7f2a2a2a2a,0x7f7f7f7f7f7f7f7f,0x8080808080808080,0x80d580d580d580d5,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaa2aaa2aaa2aaa2a,0xaa80aa80aa80aa80,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa2a2aaaaa2a2a,0xaaaa8080aaaa8080,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00,0xaaaaaa2aaaaaaa2a,0xaaaaaa80aaaaaa80,0xaaaaaa88aaaaaa88,0xaaaaaaaa00000000,0xbfaabfaabfaabfaa,0xbfbfaaaabfbfaaaa,0xbfbfbfbfbfbfbfbf,0xc000c000c000c000,0xc080c080c080c080,0xc0c00000c0c00000,0xc0c0c000c0c0c000,0xc0c0c080c0c0c080,0xc0c0c0c080808080,0xc0c0c0c0c0c0c0c0,0xc0c0c0f0c0c0c0f0,0xc0d0c0d0c0d0c0d0,0xc0d5c0d580d580d5,0xc0d5c0d5c0d5c0d5,0xc0d5d5d5c0d5d5d5,0xc5c5c5d5c5c5c5d5,0xc8c8c888c8c8c888,0xcacacaeacacacaea,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xcccc0000cccc0000,0xccccc000ccccc000,0xcccccc00cccccc00,0xcccccc88cccccc88,0xcccccccc88888888,0xccddccddccddccdd,0xcfcfcfffcfcfcfff,0xd0d0d0d0d0d0d0d0,0xd500d500d500d500,0xd5c0d5c0d5c0d5c0,0xd5d50000d5d50000,0xd5d5c0c0d5d5c0c0,0xd5d5d5d500000000,0xd5d5d5d5d5c0d5c0,0xd5d5d5d5d5d58080,0xd5d5d5d5d5d5c0c0,0xd5d5d5d5d5d5d5d5,0xddddddddcccccccc,0xdddddddddddddddd,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf020f020f020f020,0xf030f030f030f030,0xf050f050f000f000,0xf0a0a0a0f0a0a0a0,0xf0a0f000f0a0f000,0xf0a0f0a0f0a0f0a0,0xf0c0f000f0c0f000,0xf0c0f0c0f0c0f0c0,0xf0d5f0d5f0d5f0d5,0xf0f00000f0f00000,0xf0f03030f0f03030,0xf0f05050f0f05050,0xf0f08080f0f08080,0xf0f0a0a0f0f0a0a0,0xf0f0c000f0f0c000,0xf0f0c0c0f0f0c0c0,0xf0f0d000f0f0d000,0xf0f0f000f0a0f000,0xf0f0f000f0f0a000,0xf0f0f000f0f0f000,0xf0f0f0a0f0f0f0a0,0xf0f0f0c0f0f0f0c0,0xf0f0f0f0c0c0c0c0,0xf0f5f0f5f0f5f0f5,0xf555f555f000f000,0xf5f55555f5f55555,0xf5f5f0f0f5f5f0f0,0xf5f5f500f0f0f000,0xf5f5f55500000000,0xf5f5f555f5f5f555,0xf5f5f5d5f5f5f5d5,0xf5f5f5f5f0f0f0f0,0xfa2afa2afa2afa2a,0xfafafa2afafafa2a,0xfafafaaafafafaaa,0xfafafafafafafafa,0xfcccf000fcccf000,0xfcf0cc00fcf0cc00,0xfcfcfc00fcfcfc00,0xfcfcfcccfcfcfccc,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00c000ff00c000,0xff00ff00aa00aa00,0xff15ff15ff15ff15,0xff2a0000ff2a0000,0xff2a2a2aff2a2a2a,0xff2aff2aff2aff2a,0xff30ff30ff30ff30,0xff3fff00ff3fff00,0xff3fff3fff2aff2a,0xff3fff3fff3fff3f,0xff555555ff000000,0xff55ff5500000000,0xff55ff55ff00ff00,0xff55ff55ff55ff55,0xff80ff80ff80ff80,0xff88ff88ff88ff88,0xffa0a0a0ffa0a0a0,0xffa0ffa0ffa0ffa0,0xffaa3f2affaa3f2a,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaff2affaaff2a,0xffaaff80ffaaff80,0xffaaff88ffaaff88,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xffc0ff00ffc0ff00,0xffc0ffc0ff80ff80,0xffc0ffc0ffc0ffc0,0xffccf0c0ffccf0c0,0xffccff00ffccff00,0xffccffccff88ff88,0xffccffccffccffcc,0xffd5ffd5ffd5ffd5,0xffeaffeaffeaffea,0xfff00000fff00000,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0,0xfff0f0f0fff0f0f0,0xfff0ff00fff0ff00,0xfff0ff30fff0ff30,0xfff0fff0fff0fff0,0xffff0000aaaa0000,0xffff0000ffaa0000,0xffff003fffff003f,0xffff2a2affff2a2a,0xffff3030ffff3030,0xffff3f3fffff2a2a,0xffff3f3fffff3f3f,0xffff5555ffff0000,0xffff5555ffff5555,0xffff8080ffff8080,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffaaaaffffaaaa,0xffffc000ffffc000,0xffffc0c0ffff8080,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccccffff8888,0xffffccccffffcccc,0xffffd500ffffd500,0xfffff000fffff000,0xfffff030fffff030,0xfffff0c0fffff0c0,0xfffff0f0fffff0f0,0xffffff00aaaaaa00,0xffffff00ffaaff00,0xffffff00ffffaa00,0xffffff00ffffff00,0xffffff3fffffff3f,0xffffffaaffffffaa,0xffffffc0ffffffc0,0xffffffccffffffcc,0xffffffff0a0a0aaa,0xffffffff2a2a2a2a,0xffffffff3f3f3f3f,0xffffffff80808080,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaaaaaaaa,0xffffffffc0c0c0c0,0xffffffffcccccccc,0xffffffffff000000,0xffffffffff00ff00,0xffffffffffaaaaaa,0xffffffffffaaffaa,0xffffffffffc0ffc0,0xffffffffffff0000,0xffffffffffffaaaa,0xffffffffffffc0c0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 13 1 8 #[0xfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 12 28 17 #[0x32ff3eff931fceefe407f397f8c3fcdcfe3bff1dfd983fc60fe5e7f17ff92ffc4ffd,0x8eff467fa2ffc6dfe8aff455f985fd0afe517f41bf905fd01fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 11 194 26 #[0x3293ff5f64ffd2792bf5ee4ffd4c13ff5dc4ffd4013ff5ca4ffd6e13ff49e49fd00343f4ee4ffd3b93fd5824ffd2f93ff5284ffd,0x257f92e77f68e93ff6324ffd8a93fe62a4f7d8a93de4004bfd2792df4004b7d6113ff6144ffd5113ff60c4ffd4113ff6024ffd,0x163f614bcfe80af3f9b8bcfa8a97df801137e8517ff9445ffe003e7f9dc5ffe6e17ff800d2fe3b97fd80059fd8525ff9dc97fe,0x10fd62ac17e85307f9f6c1fe6e307f801147e61183fa1460fe51183fa0c60fe003ebf93060fe40183f800d4fe3b983f8ee60f6,0x851dfd94477f6831dfd8ee73f67f1dfd8ee65f67d9dfd93077f6771dfd8ee71f6709dfd8ee61f66e1dfd8ee5df64b1dfd8ee43f5,0x401dfd9ca77f6709dff800e1fe3b987f9b877fe4b1dff8ee43fd0010ff63a77f68c9dfda2c77f63b9b7da2a77f68a9ddd98477f6,0x8c9dffa2e77f68a9dffa2a777e611dffa1477fe511dffa0c77fe411dfda0277f67f1dff800fefe3b997f9f677fe4c1dff9dc77fe,0x283f80064fe0046ffa2adcfa8ab71fa2adc7a85373fa02dcfe7db73e9b89efe0027bf9b881fe72b73f9b80bfd0002ff63a77fe,0x51263f80103fe0040ef93082fe8abb9f800e8be80bbbf9f6eefe772637a2a807e51203f800fffe8ab95fa14e5fe83397f9f6e5fe,0x38ffa2b017e002a3f80068fe85407fa2a657e0035ff8011efe8abedf9f6a6fe0029bfa14fbfe853eef9f6a2be7d996fa2a987e,0x851b7fa2b0afe8ac29fa14acfe002b3fa1484fe00213fa1d0afe001a7fa190afe8aa89f800ecfe8ac19fa1506be8328afa2a827e,0x36ff80050fd8ec55fa33157e8abbdfa3d157e8ab11fa37157e8aa19f801187e8ab09f800ebfe0035bf800d6fa8ec2afa2f0afe,0x8ec65f800affe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 10 618 35 #[0x491dc9fea00491dfd62ac127bc801824b7d853049ffb152f93de4005f25bec28be4ffd003e49ffa006913ff4ee5f27fac55284f790025096fb0a4a13ff4008927fea50ee4ff5,0x511dc9feb063b93fd4ee7327fabf8ee4ff53b9949feafb3b93fd4ee4f257abdcee4ff54c1dc9feaee3b93fd4ee7127fab84ee4ff56e1dc9fea7727927d400d03bfa9dcba4ff5,0x3849ffadc3b93ff4ee4f24fe801a077fd00248effa000024bf63a7727fac64ee4ff58a9dc9fe3153b93dd62a7727b8800ee4bf53b93c96ea003b92dd5847727fac28ee4ff5,0x1dc96fac23b93ff6147727fea88ee4ffd831dc9ffa823b93fd6027727fabf8ee4ffd003f89ffafb3b93ff4ee4f257ea60ee4ffd771dc9ffa803b93fd5ca7727fab84ee4ffd,0x2809ffb156e13de400dc25bec549e49790012c92fa0000339f40115683c80214d0fd0034145fa0083343f63a7727fec64ee4ffd8a9dc9ff3153b93df62a7727bc9dc9e4b7d,0x512609ffa008193ff4010327dea61044ffd8abb89ef2007712df400e827dec05dc4ffd8aa009ef2004012df5448027fe801fe4ffd8ab949ef2007292df614e527fec19ca4ffd,0x2a09ffb0a8093ff62a6527bc800ca4b7d0035c9ffb157d93de400fb25bebecca4fb98a93c94f20025929f400b327fec55ee4f79003dc96fa005213ff62a9827bc801304b7d,0x852109ffa004213ff61d0a27fec55444f790028896fa007613ff40000597ec560c4f790041896fb0a8313ef60ca227dec55044f790020896fa007193ff62b0127bc802024b7d,0x2e096fa004992df4011525bc802304f7d8ab089ef2006112df400eb27fe801ac4ff98ac289ff3158513df62b0a27bc802144bfd8513c96fa008512df614ac27fe801584ffd,0x9dfa0000137f63b1527bcc662a4f790000096fb157793de63d1527bcc55884f798dc549ef3154313de4011d25be802324b7d000019ffa008a93de400f625be8019e4b7d,0x851dcbfec007c9dfd9b8772ffb001a477f60017c87ea008a965f4010a2cfe8014459fd003b8b3fa006e167f400772cfa8015897fe004292bfc00000b7f614973bfb0012e43f5,0x1dcb1ea005e2a3ba2b0a2fbf002270a7e002b0bffc007617ff801157cbf00000a5fe00429f37c007417efa2adc2fbd000be0bfd00455a4fc0000053f62a772fbb002267776,0x450eeed0a3b983da0c773073001f477f64c1dcc1cce13b983d800d43bfb1dcc043f50018087ea0061163f4010a2c7e8014458fd00418b1fa004c163f400802c7e800ee58fd,0x30417fa008c181f8000069ff002290a7e002b0c1fc0056183b8010a7d5f0020660fe0040cc17c007f983f8010a6a6f001a898de0000025fa983b983b800d43bff000c043fd,0x19487ea007d90fd400431d7a801ea43f50026087ea007710fd4006121fa801b843f50010c6bea006610fd4004318fa800862ef5001c087eb1585305f800005fff455b8c17a,0x3b90c63ca002e90fd52c7721fa8012c43f53b90c5dea003b8bbd4011d21fa8023243f5001b487ea008a90fd4011521ba8022243f50030887ea008510fd400a221fa8020c43f5,0x511dc87eb063b90fd4007321fabf8ee43f5003f887ea773290fd5f67721fa9dc863af54c1dc87eaee3b90fd4007121fab84ee43f50038487ea773090fd5b87721fa9dc8635f5,0x1dcb9eb154b1ddca14963bfb3f92c77f67da58efe400739dfd9c2963bfb3712c77f2001dc59eb1d3b90fd6327721fa8022c43f58a9dc87eb153b90dd5847721fac28ee43f5,0x8ab70eee50a6e1dfd9fcdc3bfb3edb877f26e278efcc004f1df99b877397b385b877f66e1dc17ea003b82fd62a772ebb002247776851dcbbec007c1dfd9b8772efb001a277f6,0x70b74efed0a709dfda14e13beb3854477f67f384efece13b997d9f6e13bfb000ee63f673b84efece14c1df59c27703fa800ee07f57f1dcc3ec008d9dfda2adc3bf9455b87776,0x7da88ef6cfb3b996da2a983bbb2893077e60040cefec00819ded9fc983bfb455dc7776003a0ef6d153b9c5d800fc3bfb001f877b68eb84efec008e1dfda2ae13bfb455c27776,0x37cefac008f9dfda32fe3bfb455fc77f68abf8eeecfe619dfd8007733fb429fc77f6853f8ef6cfe511deda2a7732bb001ae77f600478efed157d9ddda14fb3bfb429f677b6,0x851dcdbed15851dfda2b0a3bbb4295877e6002b0efec00561df9a14773a7b4361477f6001dcd3ed0c851dfda2aa23bbb001d877f68ac18eeed06511de9a2a7739bb001be77f6,0x1dca1eb1d8a9ddda33153bbb455de77768f454eeed15621ddda37153bbb454ee767600460eeed15611ddd800eb3bf3001bc77f600358efec006b1dfca3b0a3bdb45a1477f6,0x3ec87fa00218ebf4009821fe801dc43fd0020087ea007290fd4006121fe801b843fd0010c6bfa003b90fd40043177e800002efd8ec64eeed1d8b1ddda33163bbb001b677f6,0x38487fadc3b90ff4009621fe800ee2efd0047487fa008c90ff4011721fa8022a43fd0045486fa006110ff4010a21fe8014443fd0041887fa004110fd4010121fa800ca43fd,0x80b70efecfb6e1dfe9b89e3bf70013c77ee6e204efece56e1dfd9b87705fe800ee0bfd8aa58eef50a4b1dff800e73bff3712c77fa001dc59fb153b90df6147721fe801fc43fd,0x3fcefed15729ddda14e53bfb3edca77f6001dcc9ed15709ddfa14e13bef000ee07fd00455c2fc00853877800e13bfb0000007fd8ab70eff5156e1ddfa2adc3bbd429b877fe,0x85404efed157f1ddfa14fe3bdf0022afe7e00429fd7c007f1dfd800d73bff455f6777e853ecef7d154c1ddf944983bf70020677fe0040cef7d15771ddf800e83bdf455007776,0x8bc28efed15851dffa2b0a3bbf4295877ee002b0effc00561dfba14843bfb43a1477f600428e9fd15511ddf800ec3bff4560c777e8aa08eeec00719dfda2b013bbb000ee68f6,0x21c17fb1d8c9ddfa3b153bbf4662a777e8abbceefd1e8a9ddfa2ac43bbf46e2a777e8aa18eeec008c1ddfa2ac23bbf001d677ee00001bdfc006b1dff800d63bfd4761477be,0x4293dfc00000a7f62adc40bd001b832fd8ab95b8f4006e283fa2adc05bc8013c0bfd0020417fa008a82fe4011505be8022a0b790042817fa008082ff400e505fe801600bfd,0x39509ed1583395f80000717f0022aa07e0042941fc007da83f8000013fe8000056fd8ab710cf51585371e800dc567f001b884fe8ac05b8f4006e2a3fa2adc4f3d001b829fd,0x40d597c0081a0efa2a98413f0020682be000017bfc008aba0fa2b01773f00000eafe00001d3fd15772617a2aa2403f00000befe00455fefc000029ffa2b0a72bf001caacfe,0x428d1fc008ab5df800004eff000000ffd003ec49fa0000093f400fb567f429f6acbe003ed597c007dbb2fa2aa24c3f001d898de0045606fc00002b3f80103515f0022b033e,0x4290bec00862b3f80115763f0000002fd8ac2a0c7d1583288f8011571bf000009ffe0045550fc000008bf400006d7f0000054fd8ac2a02fc0080ab3f80101427b00214a8fe,0x30159fc005dab3f800ac0ffe800001ffd8ac2908fc0056213f80115423f4561d0a7e004295dfc00852bbb8010a367f0021cacfe0043909ec000014ff4010a56ff00214adee,0x23fa008d359e800d64e7d001ac11f9004295ffc0085143f4011583bf45614867e8ac2958fc008507ff4011d565f0022eacfe002b0dbfc008aab3f80115563f0015874fe,0x67e8022b087e0045612fc008ac24f80115781f0022b007e00455c8fc008abadf800008d3f0022ad67a]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 9 1173 44 #[0x429f24fbd00455a44f7900001a44b7d8a9dcbe4f71851dcbe4ff5003e4ee4ff500348ee4ff58ac29284f7900429284b7d002b1284ffd00455124f7900001124b7d00429124ffd8aa50ee4f7100250ee4b7585250ee4ff5,0x3f92477f5003ed2477f5002612477f5003b92477f5002491477f500001cc77f5003852477f5003712477f58ac29824f7900429824b7d000017e4ffd8ac28be4f7900428be4b7d002b0be4ffd00455f24f7900001f24b7d,0x248ee4b7585248ee4ff500248ee4af500248ee49f5004752477f5004652477f5002491c7775000011c7775004552477f10045524777500455247771003092477f5004292477f5002892477f5004192477f5002491877f5,0x8ab70ee4f7100370ee4b758a9dc9e4971001dc9649750022cee4ff5000019c777500455a0777100429a077f5003f9a077f500385a077f58a9dcba4f71851dcba4ff5003e0ee4ff500344ee4ff5000012477f58aa48ee4f71,0x3a0ee4fb58a9dce24f71003f0ee4ff5003f0ee4fb58ab84ee4ff18ab84ee4f758ab84ee4f71709dc9e4b7500384ee4b7570b74ee4ff585384ee4ff585384ee4fd570a88ee4ff57f384ee4ff500399c277f570a60ee4fd5,0x7d9dcca4fb18a9dc9e4a71001dc964a75002ccee4fe500234ee4ff58abdcee4f71003dcee4b7500290ee4fe58aa60ee4f7100260ee4b7551260ee4fe50040cee4ff50040cee4fb57f260ee4ff58abb8ee4f71003b8ee4b75,0x37cee4ff50037cee4fd58abf8ee4ff18abf8ee4f758abf8ee4f717f1dc9e4b75003f8ee4b757f30cee4ff5853f8ee4ff5853f8ee4fb57f288ee4fb58a9dcca4f71001dcca4b750035cee4ff58abecee4f71003ecee4b75,0x428ee4bf5851dc9e4b7500428ee4b75852b0ee4fe5002b0ee4ff5002b0ee4fe5851dce84ff586c28ee4ff58aa88ee4f7100288ee4b75003b0ee4ff5000016477f58ac18ee4f7100418ee4b7583288ee4fa58a9dce64f71,0x464ee4b75000019e77f500454ee4f71003d8ee4b750033cee4b75002e0ee4b6500454ee4b7100460ee4f758ab08ee4f7100308ee4b75003acee4fe500378ee4ff500358ee4ff18ac28ee4ff18ac28ee4f758ac28ee4f71,0x22a9279000018492fd000021492fd000014492fd000013092fd00000ee4ef500000ee4df58ec54ee4f718cc54ee4f7100000ee4b758abbcee4f718f454ee4f718ab10ee4f718dc54ee4f718a9dcec4f7100474ee4b75,0x394ee4b7585394ee4ff58ab84ee4f7985384ee4fdd00455c24f7900001c24b7d00429c24fdd00384ee4ff58ab70ee4f7900370ee4b7d8a9dc9e4979001dc96497d00455a0777900429a077fd00455247779004292477fd,0x8abecee4f79003ecee4b7d8a9dc9e4a79001dc964a7d002ccee4fed8aa60ee4f7900260ee4b7d51260ee4fed0040cee4ffd0040cee4fbd8abb8ee4f79003b8ee4b7d003a0ee4fbd8aa00ee4f71003fcee4ff58ab94ee4f71,0x8aa88ee4f7900288ee4b7d003b0ee4ffd8ac18ee4f7900418ee4b7d8aa08ee4f710038cee4ff58ac04ee4f7100404ee4b7585404ee4ff58abf8ee4f79853f8ee4fbd00455fc4f7900001fc4b7d00429fc4fbd003f8ee4ff5,0x8ab08ee4f7900308ee4b7d003acee4fed00001bc4ffd00358ee4ff98ac28ee4ff98ac28ee4f7d8ac28ee4f79851dc9e4b7d00428ee4b7d852b0ee4fed002b0ee4ffd002b0ee4fed85210ee4ff587428ee4ff500428e84ffd,0x45614d07900001a0acfd00001a084fd00455a0a279004560cd07900000ee4efd00000ee4dfd8ec54ee4f798cc54ee4f798abbcee4f798f454ee4f798ab10ee4f798dc54ee4f798aa18ee4f7100454ee4f7900460ee4f7d,0x8aa89004f7900289004b7d000017c4ffd00455fe4f79000014e4ffd8ac29ca4f7900429ca4b7d00395584ffd00395084ff58ac19ca4f7900419ca4b7d00001c44ffd00455404f7900001404b7d00429404ffd0000214ce7d,0x2064b7d00001584ffd0040d444fbd00456064f3900002064b3d0040d584fbd0040d064fbd8aa61044f7900261044b7d0040d044fbd000017a4ffd00455d04f3900001d04b3d8ac05dc4f7900405dc4b7d00001d44ffd,0x42a024b7d00405584ffd00405084ff500429504ffd00455ae4f7900001ae4b7d000013a4ffd00455664f7900001664b7d00455484f7900001484b7d0000000b17d8aa89304f7900289304b7d000016498fd00456064f79,0x428d84ff900439584ffd00439084ff500455d84f7900001d84b7d000022ab2798ac2a0c4f390042a0c4b3d8ac19444f3900419444b3d00455c64f7900001c64b7d000013e4ffd00455504f7900001504b7d8ac2a024f79,0x455584f7d00455584f7900001584bfd002b09e4b7d00001584b7d002b0e84ffd00301584ffd000016cacfd8ac29084f7900429084b7d002b1084ffd00455084f798ac3a144f790043a144b7d004295c4ffd004295c4fed,0x1d64b7d00002344f7900001ac4b7900002144b7d004560e4f798ac290c4f790000214cfdd00456144f7900429ec4b3d004299e4b5d00429704b7d00429264b7d00456144b798ac29584f7900429584b7d00455584ff9,0x4292e43f500456104f79000022a4e7900456124f7900456124f3900455e04f39000022a4d7900456004f7900455c84f7900001eccf7d00001364b7d000019eb87d000022acf7900000004c7d0000000cd7d00455d64f79,0x454be43750000226437500428be43f500001f243f500370be43f500001a443f50045614597d000015859fd00001d859fd00001d059bd00454ee597500428ee59f500370ee59f5000012e1ffd000015895ee00002142dfd,0xbe1ffd00000be02fd000000025fd0045614f93e00001f2acbe00454be0b79000022a147d8ac28ee5f760044e147776002b0ee5fe600455f2777600429f277b68ab70ee5f72001dcbe0bf500455a4777600000ee14f5,0x330c043f500180862ef10000230587d000015858fd000015858ed000020658fd000020658bd00001fe58fd00260ee58ed00428ee58f500418ee58e500260ee58e500384ee58f5000017822ed00455585f7e0000226ac7e,0x1a843fd00452147776002b0ee60e60040cee60e60040cee60a670a60ee60c6001dcc007f500000ee12f54c1dcc043e500384c043f500350ee43f5001dcc02ef10000228437500428c043f500001f443f500001a843f5,0x10c6a2ef500320862ef5000019043f500000622ef500428e043f5000022abf7e00455820b79000000013fd0000228ac7e00000c01ffd000015aacee002b0c01fed0040d5860ae0000206d49e0040cee60ae00000ee12fd,0x454862e7100440862e750000220437500308862ef500428862ef500288862ef500418862ef5003ec862ef5003ec862ef10010c742ef5003c8862ef500001e443f500260862ef5003b8862ef500370862ef500370862ef1,0x4299843f5003314443f500330ca43f5000013443f500000c443f5003719843f500454863175004288631f500001e643f5003b88631e5003708631f5000019243f500474862ef500464862ef500454862ef100454862e75,0x1d043b5000008639f5000023643f500455b843f100455b8437500455b8437100429b843f5003edb843f1003d5b843f5003708637f5000008637f500454863575004288635d50010c7435f500000dc43f500455984375,0x3ed4443b500454863a7500428863ab5000019443f500000de43f500455ea4375000014643f5000014643e500000cc43f500429ea43f500455304375002893043e5000020643f5000020643b5003d53043f500455dc4375,0xd243f5004321443f500428863ef50042e1443f50045544437500001d843f5004560c437500000863df5004194443a500454ca437500001ae43f5000023c43f500455f6437500000863bf500429f643f500429f643b5,0x4558843750046e2a437500454863f75000023043750045584437500001d643e500001ac43f500001ac43f1004761443b500428da43f5004561443f500456144375004461443f5004295843e5000015843f5000015843e5,0x3ecee2ef1003c8ee2ef500260ee2ef5003b8ee2ef500384ee2ef500370ee2ef500370ee2ef100320ee2ef5000008641f50047632437500001b643f500000863ff5004762a4375004662a437500455de43750047a2a4375,0x6e1dc862ef1001dc6a2ef500320ee43f5001dc622ee500474ee2ef500464ee2ef500454ee2ef100454ee2e7500454ee2e7100440ee2e7500308ee2ef500428ee2ef500288ee2ef500418ee2ef5003f8ee2ef5003ecee2ef5,0x3852c43f56e258ee43f100000ee2ef5004552c4371004292c43f5003ed2c43f100001ce43f5003712c43f1002588631e500000862ef58a9dc862e7100440ee4375851dc862ef5003f8862ef5001dc742ef500384862ef5,0x1c243f5001dcdc43f58a9dc863165851dc8631e5003848631e56e1dc8631e500454ba43750000224437500428ba43f500001f043f500370ba43f500001a243f58aa58ee437185258ee43f5003f92c43f50039cee43f5,0x8ab70ee43f18ab70ee43758ab70ee437185370ee43f5003f9b843f57db70ee43f16e278ee43e500278ee43e500370e443f500370ee37f5001dc8637f500000ee37f500385b843f58a9dc863575851dc8635d5003f88635f5,0x3f9c243f500475c243f5000023843f500455c243f500455c2437500385ba43f500429c243f500429c243d5003854443f500384ca43f5003edc243f500384863af500000c643f50039dc243f5003853043d5003f8c243f5,0x853ecee43b58a9dc863a75851dc863ab500001fc43f58aa60ee437551260ee43e50040cee43f50040cee43b5003f93043f58abb8ee4375003a0ee43b500454e2437500001f843f500001f843b58ab84ee437585384ee43d5,0x1be43f500001be43d58abf8ee4375853f8ee43b5000023e43f500465fc43f500455fc43f500455fc4375003f98643f500000ce43f500429fc43f500429fc43b5003f94443b50035cee43f58abecee437500000ee3bf5,0x358ee43f500358ee43f18ec28ee43b50045a1443f58ac28ee43f58ac28ee4375852b0ee43e5002b0ee43f5002b0ee43e500428e843f5004361443f58aa88ee4375003b0ee43f58ac18ee437583288ee43a500454e64375,0x8ec64ee4375004762c4375004662c437500000ee3ff58ec54ee43758cc54ee43758abbcee43758f454ee43758ab10ee43758dc54ee437500454ec437500454ee3f7500460ee43758ab08ee4375003acee43e500001bc43f5,0x2b12c77e68abf92c7772853f92c77b600455ce777200000ee05f58ab852c7772853852c77d600258ee07f500454ee2c7100428ee2cf5003f8ee2cf5003ecee2cf100384ee2cf500370ee2cf1000018a77f500000ee41f5,0x1ecee0bf500000f677f58ac28ee5d760044a147776002b0ee5de600455f0777600429f077b68ab70ee5d72001dcba0bf500455a2777600429a277d600000ee15f500454ee5c7500428ee5cf500370ee5cf58ac292c7772,0x370ee48f58ab85b8777285385b877d6003853c77e600370ee07f58ab70ee0b7100278ee0be5001dce40bf500370f677f500454ee0bf100454ee0b7500454ee0b7100428ee0bf5003f8ee0bf500384ee0bf5002c0ee0be5,0x3f8ee07f5001dcca07f5003ecee07f5003c4ee07f5001dc0e06f500000ee06f58ab70ee76728ac29b87772003715877e68abf9b87772853f9b877b68ab713c776200370ee29e5004293c77e600000ee29e58ab70ee7272,0x8ab9dc277728539dc277d600384ee05f58ab853077560040dc277d60040dc277968ab84ee077500374ee07f585384ee07d50039cee07f500384ee06f500474ee07f500454ee07f500454ee077500428ee07f500288ee07f5,0x8ac29c27776003855877e68ec29c277968ac29c277d68ac29c27756853855877c6003855877d6003855877c600429c274d68ab85447776003b1c277d68abf9c27776853f9c2779600385ae77d6853edc2779600000ee57f5,0x8aa8930776600456067776000015877e60040d4477a6004560677360040d5877a60040cee74b6004160677b68abf93077760040dfc77b600455d0773600455f8777600455f877368abbdc277768ab858877568ab85ba7776,0xee55f58ac29fc7776003f95877e68ac29fc77b68ac29fc7736853f95877a6003f95877b600429fc74b68abf9447736003f9d877b600455ae7776000013a77e600000ee0ff5003ed5877e6853ed5877a6003ed5877a6,0x4355877e600000ee53f5004295a77e6000021475f6004315877e600455d8777600000ee02f58ac1944772600455be777600000ee09f500455be77560037cee09d58abf9de77368abf98877768abf986777600001b277f6,0x428ee1fe50045558777600000ee1ff5004595877e6004555877e600455587766002b95877e6002ed5877e6002b0ee1fe500000ee1fe58ac28ee7476002b0ee74e600428ee46f58ac36147776004295c77e600428ee6bf6,0x455e0773600455fa777600455c0777600454ee447500455d6776600455bc777600000ee0af50000234777600455ac777200000ee11f500469ac777200358ee11f100428ee50f5004560e77768ac28ee76768ac29587766,0x370ee43f500454862e790000220437d00428862efd00370862ef9000019043fd000022a2e7900001842efd00002142efd00001442efd00001302efd00001b82ef900000ee0cf5004561077760045612777600456127736,0xc843f500455b843f900455b8437d00455b8437900429b843fd00405b843f5003edb843f9003710243f5000008637fd000000037fd00395b843f50045486357d004288635dd00000dc43fd00454ee437500428ee43f5,0x1ae43fd00455f6437d00429f643bd00454863a7d00428863abd0045530437d002893043ed000020643fd000020643bd00455dc437d00001d043bd0045500437500001fe43f500455ca437500429ca43f5003edca43f5,0x45e1443f5004561443fd0045614437d004295843ed000015843fd000015843ed004290843f50043a1443f50045544437d00001d843fd004560c437d0045504437500001c643f50045602437500000d043f50042a0243f5,0x428ee2efd00370ee2ef90047632437d004762a437d004662a437d00455de437d0047a2a437d0045588437d0046e2a437d004550c43750000230437d0045584437d00001d643ed00001ac43fd00001ac43f9004761443bd,0x428ee2cfd00370ee2cf9000018a77fd8ac28ee437d002b0ee43ed00455fc437d00429fc43bd00455c2437d00429c243dd8ab70ee437900000ee37fd004552c4379004292c43fd00001ce43fd003712c43f900454ee2e79,0x204ee0bf500454ee0bf900454ee0b7d00454ee0b7900428ee0bfd00404ee0bf500394ee0bf5002c0ee0bed0021cee0bf500000f677fd00000007bfd8ac292c777a002b12c77ee00455ce777a00000ee05fd00454ee2c79,0x455c2777600429c277d6000022a077d00000ee07f58ab710c77728ac29b8777a003715877ee8ac05b877728ab713c776a00370ee29ed00000ee29ed8ab7102777200370ee32f58ab95b877728ab70ee0b7900278ee0bed,0x8aa8930776e0045606777e000015877ee0045606773e0040d5877ae0040d0677b6000020674be00455d0773e00455fe77768ac29ca777600000ee56f58ac29c2775e00454ee077d0045614e15e00001c2acde00001c2acce,0x8ac3a14777600428ee6cf60045614747e000021446fd00455d8777e00000ee02fd00455c6777600001b477f600000ee54f58ac2a0277768ac29fc773e0045614fe3e00001fcacbe00455fc777600429fc77b600000ee0ffd,0xee11fd00469ac777a00358ee11f98ac290c77768ac2958776e00428ee1fed0045558777e00000ee1ffd004555877ee0045558776e000015cacee002ed5877ee002b0ee1fed00000ee1fed8ac29087776002b10877e6,0x455ca0b7900001400bfd00455600b79004550e0b7900000f20bfd000016087fd0045610777e0045612773e00455e0773e0045600777600455c8777600455d6776e000022ade7e00000000afd0000234777e00455ac777a,0x455b8a87a00001b822fd00455b8297900001589eee000021429fd00455b8327900455b8a07a00001b827fd004553c0b7900455020b79004550c0b7900456140b7900001580bfd00001080bfd00456020b7900001500bfd,0x16fd000022aa77e000000023fd00455caac7e00001ca1ffd00455ca8476000022ae27e0045614a07e0000158a0ee000014084f6000022a277d000021427fd00001f627fd00455b8ac7a00001b81ffd00455b8847a,0x3ed581fbd00001f61fbd00001f602bd00455d8985e000022aac7e00000001ffd0045606a23e0045606ac3e00002061fbd0045606833e0045606823e000022abd7e000022aea7e000000003fd000000004fd000022abe7e,0x22a227d00000000dfd0045602ac7e00002021ffd004560284760045614a87e0000158a8ee000015084f6000021422fd000010868f6000021454fd000022a9d7e00000002afd000022a0f7d00001f61ffd00429f61fbd,0x21451fd004561cac7e00001586cfe000021c1ffd004561c8476000015c84f6000015c84e600001086cf600002141efd004295a75e6004295a1eed000015885f600002181ffd000022a027d000022a9f7e000000028fd,0x1761ffd00001581afd000023a1fbd000022e1ffd00000da1ffd000022a1ffd000022a1f7d000003e1bfd00001101ffd000003e1afd0045558847e00001081ffd0045614ae7e00002141dfd0045614ae6e004295c1ded,0x234117900001ac10790045615003e00456141f7d000015eacee000015850fd0045558867e0045558747e000015846fd0045580ac7e0045576ac7a00001587ef6000015817fd00455581f7d00000e81ffd00001801ffd,0x22aaa7e000022aab7e0045612ab3e000022a117900001ac2bf9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 8 1145 53 #[0xbf25be8022aac2f93de40115853e49e720000429f24b3d00001f2ac27dec5614772f93dc401157c9dc9ee200853e4ee4fb500455a47727b88022aac4a13de400005625096fa008ac29124f7900002148925be80000ac4493fb62b0a4a1dc9ee20085250ee4b75,0x429fc923bda8022afb491ddc401154c248eee200512612477e50000206923bfa8000103491ded4011577248eee200003a12477b500455248a3bb88000102491dfd400008ab98eee20000429cc77f500455c2923bb880214e1491df5401156e248eee200004557e4f79,0x2148e3bba8022b0a491dfc4011585248eeea008ac292477710042958923bf280000ac491dfd4000056248efca00004292474f50045544923bb880000ec491dfd4011583248eee200832892477a500455248c3bb88021492461ded4000059a48efca008abf9247771,0x429247725ba80158923b93f940115491dc94e2008aa48ee4971000022a923bb88023b15491ddc401198aa48eee2008abbd2477710047a2a923bb88022ac4491ddc4011b8aa48eee200004612477750045584923bb880000eb491df9400006b248efe200852491c7775,0x1167725ba800010a671ddd4011585340eee200003415877e500455fcd03bb880214fe681ded4011570b40eee20085385a077d58ac28ee5d27b880158772e93f9401157c1dc9ee200853e0ee4fb500455a27727b880214d13b93f54000085248efeb1585248ee4f71,0x85385587727e2801c2ac3b93f5400e1561dc9f8a0085384e84fd58ab85447727b8801c2a23b92dd400ec709dc9fab157f384ee4f71853f9c27727ca8022ae6709ddc4010a73384efab1570a60ee4f5100385307725aa80206e13b93f540103709dc9f2a008aa2cee4f71,0x3f9307725ba80206fe3b93ed40115741dc9e6200003a0ee4b3500455f87727b88022afc3b93cc62aef709dc9ee2008ab84ee4f718ab85ba7727b8c5614e13b93dc400e1561dc9fcb1585384ee4fd18ac29c27727aac5614e13b93d4614e13b93c96aa0085384ee4b55,0x455487727b080000a43b92d940000002c4eeeb1551260ee4f6100289307725b280000b24c1df940115819dc9ee2000040cee4b7500001587727f280206a23b93e940115819dc9e62000040cee4b350040d587727d280206773a13ed40105819dc9f6b157f260ee4f71,0x8ac29fc772798c29fc772792cd4010a7f1dc966b0a7f2b0ee4fa5003f9587727da80214fe3a13ed62afe511dc9e62007f288ee4b35003f9d87727da8022ad73b93dc400006b9dc96ea0000274ee4fe500455667727b080000b33b92d940115469dc9ee20000234ee4b75,0x435587727f28022aec3b93dc40000761dc96ea00004556477718ac19447727908020ca23b92c9401156f9dc9ee2008ab7cee4f518abf9de772798c55fcc43b93dc401157f1dc9ee3157f30cee4f718ac29fc7727b8801fcac3b93f962b0a7f1dc9f6315853f8ee4f35,0x429587725b28022aac3b93dc40000561dc96ea008aab0ee4fe100455587727b28022aac3b93d8400ac3b93c96ca00002b0ee4b65002b9587727f280000b6561df962b0a3b9d09ee200561dce84fe500428ee4f237a4561b0a3b93dc4010a571dc9fca00851dcd64ff1,0x455d67727b080000eb3b92d9401156f1dc9ee20000378ee4b7500002347727b880000d63b92dc40000851dc96ea008ac1cee4f718ac28ee7627b8800010a679df540115851dc9ee200853d8ee4b35004299e7725aa80214b83b92d940115851dc96e315852b0ee4f61,0x22a98493c8000000489dfd400000023cefea008ac20ee4f71000022a7727388022b093b93dc40115849dc9e62008abc0ee4f31000022a7726b88022afd3b93dc40115701dc9ee200003d99e7775000019eb83bb28000115679ddc40000001dc98ea00000019a7775,0x8ac29ca7727b8c5614e13b93d640115853849eb20000429c24b5d00001c2ac27ee80000e15613f34010a709dc9faa008ac29a0777900001a0ac3bf68022b0a491dde4000056248efda0000455849279000022b0a493c80000005624bf40000002b125da0000455449279,0x214fe259e80000fe5613ef4010a7f1dc9f6a008aaccee4f698aa89307727b480144983b92db40115819dc9ef200002b0ee4fed004560677279c80001033b92cf40103561dc9f5a0081a0cee4fb500002067427de8022ae83b93ce40000741dc967a008abfcee4f71,0x2b0ee4f25b680000ac3b92db40000572b09fda00002d95877ed8ac29087727b880158843b93f962b0e851dc9ee200851dcd84ff100456147427bc800010a2791bf00115761dc9ef200003b0ee4b7d00455c67727b8c5615013b93dc62b0a7f1dc9e72008ac29fc4f39,0x455e077279c8022b003b93dc40115721dc9ee200000019a777d00455d67727b480000eb3b92db400008ab789ef20000001bc4b7d00002347727bcc5614863b93dc40115851dc9ef315852b0ee4f6900455587727bc8022aac3b93fa40115561dc9eda008aab0ee4f69,0x22aa727bc8022ae55613de4000072ab096fa008ab95084f71000022ae227bc80000007112df40115852809ef20000429404b7d0000158a027f680000a04213fd400000033958fa0000455a0ac79000022ad0423c8022b083b93de400008a9dc9cf2008ac24ee4f39,0x22ab24c3c80001155613de40000002b096fa008ac0d444f390000206a2259e8022b035613ce4000081ab0967a008ac0d064f39000020683259e8022b034113ce4000081a08967a00004557a4f790000000bd25be80001157513de40000003a896fa00004557c4f79,0x4561cac27bc80000ac3613fe40115872109ee200002b9084ff5000015c8427f280000843613fc400008aa7c9ef200000013e4b7d0045602ac27bc8022b014213dc40115852a09ef20000429504b7d0000158a827f680000a84213fd400008aa749ef200000013a4b7d,0xcf566e80000f65612cf4000067ab096ba00002e1584b6d000022aac25bc8022aac3a13de400005613c8df8008ab01584f790000000b5563e80001155b2b1e40115562109ef2008ac295c4f790000214ae25be8022b0a5713da40000852b896da0000428d84b79,0x455b85f21b880001156910dd400008aab0b2fa008ac28ee59750000158772cf280000004a87fb40000002b05bda0000455544f79000022aab27bc8022b095593ce40115854009e720000429eccf1d0000000b425be800010a67ae17400008ac299eb2008aab10c4f79,0x206772c52801c2983b9631400008a97c3efa0000002261f7d000022af9561f00000007c87ef4000089ab0eecc00001dcbe1fe50045614f93b9b0022a772f82dc400008a9dc28ea008ac28be437500002270a21ba80000ac2f90f9400008abe486ea0000429f243b5,0xac0f7680000005687fb400008a2b0eecc00001dcc01fe50040dc277304300206773010e9400e14c180878a004c1dcc02ee100001a877177880001148510dd400005618087ca0000350862ef10000206ac2c5680001033b962b40000561dcb1ca000040cee58e5,0x22ac821f880001156410dd400008ab2086e200003218c43f50000214c821fa80000c85110fd400007db2087e20000320863af50000000431bfa80000c8218d75400008a8c45ce20000428622ef500001b831177880000ac3810f940000004503efa00000015875e6,0xb921fa8022aee218b9c400007410c5d6a008ab70862e7100441b843173880001106e10dc4010a6e10c5de200003c9b843f1004548635173880214431a8bb5400001d0d45dea00001b8862ef1004559043173880001106410dd400007932087ea0000370862ef1,0x4560c4317388020ca2218ba9401157d90c5ce200883ec862e7100429f64317588022a431d0b9c4010a218e85d6a008abc8862e710000220f221ba80214f2218bad400008abc886ea0000429e443b500455304317388014498218bb9400008190c5dea000040c862eb5,0x23043173a8022ac2218b9c400007590c5dca0000358862ef10000000c721fa8022b0a218bbc401158510c5cea008ac28862e71004421443173a80001108510dd4010a5610c5dca00002b0862ef50000158431772800010a1f0bbd401155110c5ce200003b0862ef5,0x1b86221f88022b0a218c5d400005610c63ca0000455e643750000214f321da8022aee218c59401156e10c62e200000006e31f5000022ac921ba8023b15218b9c401198a90c5ce2008abbc862e710047a2a4317388022ac4218b9c4011b8a90c5ce20000454862e71,0x22a431bb8800010a218dfd400007d90c6fe2008ac2886355500454863a1aba80214431d0d65400008a9b886e2008ac299843750000198ac21f28022acc5110dd400008aa6886ea00000020843f5000022a6221b8800010a3110fd401156e33086e200000019043f5,0x206431e5a800010b8190ed401157aa6086ea000040dea43b5000022ae8219a8000115218e5d400006e10c7fe2008ab70863f710045614dc21b880000dc5610f9401157ab7086e20000001aa43f500001b86621f88022adc218ddc400008a90c6fe20000454863775,0x45614431d1a80001156510dd400008aa8c86ea0000001da43f5000022aa321b280001153310dc400000036087ea008ac29ea437500001eaac21f2800010a3310fd401155126086ca00004560643750000000ac21f280001035110e9400008ac0c866a000040d5843a5,0x158431872800010a5690f940000862b087ca008ac28863e750000158431f728022b0b8510dd40000851a887ea000042d5843e5000022aec21ba8000115218f5d4011583288864a0000455ae4375000022a431dba80000fb5610f94010a7dab0874a00003ed5843a5,0x22acb21ba80001157590d9400000046886ea0000455ac43710000000431b7a800011a6b10dc400006b10c6de200004288641b5000022b0721ba8022b0a218fdd40115852b086ca0000455584375000022aac21f280001155610d94000088ab087ca00002ed5843e5,0x4559077173880000993b8bb9400006e1dc5de20000464864175000023a431fba8000119218fdd400008ac2086ea0000454864275000022b0921ba80001158490cd400008abc0866a0000454864075000000115203a800011e218fdd400008d90c7eea0000455e84375,0x429f67717588022af23b8b9c4010a791dc5d6a008aa60ee2e71002893077177280001033b8bbd40000819dc5d6a008abb8ee2e7100001d077175a8022ae13b8b9c4010a709dc5daa008ab70ee2e7100441b877173880214dc3b8bbc400dc4f1dc5dc20000278ee2ee1,0x456147717788022b0a3b8b9d40115851dc5ce20088428ee2e75004295877177280000ac3b8bbd40000561dc5dca0000428e82ef5004554477173880000ec3b8bbd40115831dc5ce20083288ee2ea500455fc77173880214fe3b8bad401157d9dc5ce200883ecee2e71,0x771bfa80000e16410f5401153b8c45cc200851dc622ee500370ee3117708023b153b8b9c401198a9dc5ce2008abbcee2e710047a2a7717388022ac43b8b9c4011b8a9dc5ce20000454ee2e71000023077173a8022ac23b8b9c40000759dc5dca0000358ee2ef1,0x8ac28ee4317388015877218bb9401157f10c5ce20000441fc437500429fc43175a8022a771d0b9c4010a3b8e85d6a008ab84862e710000220e121ba80214e1218bb5401106e1dc86e2008a9dc6a2e7100428ee35176a8000077370bbc40115641dc86e200003f99043f5,0x455b85d21b880001156890dd400008534487ab1585258ee4371002b12c7721f28022afe4b10dc4010a7f258876a008ab9cee437100455c29621b880214e14b10f540000851dc5dea008ac292c437100001589621f280001157390dc401154b10c62c20000428862ef5,0x8ac28ee431aaa8022afe218d5d4010a7f10c6b2a0000455c243750000214e121ea8022a773710dc62b0a3b90c62ca008ab8486316500429c24318e2c55b877218c58400003b8dc63ca008ac28ba437500002250a21ba80000ac2e90f9400008abe086ea0000429f043b5,0x429fcdc21dac55b89e3b90d8401156e1c886e2008ab70ee3771000013c771bf28022a77218ddc400008a9dc6fe20000454ee3775000022a771bb8800010a3b8dfd400007d9dc6fe200001dc6e2fe500455c2dc21b880214e16e10f54000070a7887ca0000001c237f5,0x1d8e121ea80000e16b90f54010a7db84872a008ab84863a7500429c2431d4a8022ae77090dc4010a73b8487aa008ab853043550000206e121ea80001037090e5400006e1dc7fe2008ab70ec437100455b8771fb8c5614dc3b90dc400dc561dc87ca008abf9b84371,0x22afc219ac5614e13b90d5401157f38486ea00853f9c2439500455dee121ba8022ae16210d54011570b7486ea008ac29c2437500001c2ac21f28023b0a7090e5401158538487aa008ac29c2435500429c2ac21e280000e15610f54000070ab0878a008ab85444375,0x22a771dbac561477218e8d400008abf886ea0000429fc43b58aa89307721b28022b033b90dd40000561dc87ca0081a88ee43a5004560677219a80206ac3b90e940000819d0876a00004160643b500455fc9821ba80001037f10ed40115741dc866a0000455f84375,0x22adf21ba80001156f90d562b0a7f1dc866a008abf9de433500455fcc421ba8022afe6190dd400000036487ea008ac29fc437500001fcac21f28022b0a7f10ed40115853f8866a00853f95843a500001fcac21da8022afe5110cd400007f3b0876a0000274ee43e5,0x45614771fbac5614ac3b90d940115561dc86ea00004595843e500455587721f28022aac3b90d940000572b087ca005dab0ee43e500456147421ba80000ac3a10f94011586c2886ea00004295c43e500002146b21fa800010d5610f940115761dc86eb1583288ee4325,0x4561277219a8022af03b90cd400008a9dc80ea0000455fa4375000022ae021ba800011e3b8fdd400008d9dc7eea008abacee4365000022ade21ba800011a3b90dd401156b1dc86e20000000ee36f500469ac7721b880000d63b8dbc40000851dc836a008ac28ec4375,0x8ac29c2963ba90022a963b81dc40115851dc58e200002b0ee2ce500455fc77163880214fe3b8b2d40115709dc58e20085384ee2cd5000022ac53bb880000fe629dfd4000070b14efaa0000464ee4175000023a771fba80001193b8fdd40115841dc86ea0000454ee4275,0x224ac3bb300000772e87f940115853e0ee6c008a9dcba0b710000000772f7a8022b0a689dd5800008a9dc2aea0000000ee5b750045614772e3a80000ac3b973940000001dcb5ea008aab12c7762000012c770ff2c5614fe4b1dcc800008a9dc0ae20000000f677f5,0x454ee7605b88022b0a3b82dc40000561dc17ca008abf8ee0b7100429fc7705da8022ae13b82dc4010a709dc17aa008aac0ee0b6100454f67705b880001153d9dfc400008a9eceeea0000454f6777100002147b3bfa8000000709efd40000581ecefca008aab0ee5d66,0x455b87722388022adc561dd8800006e1dc3fcb15853f9b8773200455b87714b0800010a3b8a79401156e1dc90e31585385b8775200001c27714f28022adc3b81dc4010a6e1dc0faa0000278ee07e5004553c7705b08022a773902dc401156e1eceee20000278f677e5,0x429ce7703ea8022ae13b819c4010a709dc0daa008abbcee077500456147703ba80000ac3b81f940115511dc0eea00003b0ee07d500455fc7703ba80000d73b81f540115789dc0eea008a9dc0e067100001907703ea80001153b819c40000851dc0dea00003ecee06f1,0x1c2770fe28022b0a709d158000070ab0e98c0000429c246d500455d8e13bab00000e13b80b562b0a7f384ee2d158539dc2775200455c27702b880214e13b81754011581b84eeac008ac0dc277160040dc2ac3bc30022add3b81dd62b0a709dc0eaa008ab9cee0771,0x206770fd28022b033b9d0d80000819dc8d6a008ac160677360000001053a5b0022b037f1dcd8011584384eeac008ac25c2771600455c2ac3bb300000e13b87f962b0a70ab0ee8c0085384ee1fc500455c2ac3bab00000e13b87f54011570ab0ee8c0070ab0ee1fc5,0x1fc770fda8022b0a7f1d0d80000853f88d6a008abf9d8773600001fc77015a80001154e9dd980000001dc55ca0000454ee0f7500001f6770ff280214fb3b87e9400fb561dc3f4a00003ecee1fa5000022aac3bb300000003b87f94011581a88ee4c008ac0d587726,0x4561aac3bb300000ac3b9af980000869dc3fca0000428ee1ee500000010a22fa800010c3b87f9400008a9dc04ea0000454ee097500455be7704aa8022b087f1dcd80000001dc1dea008abf958776600001fc770ff2c5614fe561dc98010a7f1dc3f4a008abf9587736,0x15c770ff280000bb3b87f940000561dc35ca0000458ee1fe5000022a770ff280001153b87d9400003b87c03ca0000220ee1fe500000ee1f0d728022aac3b9d19800003b9d03fca008ac28ee467500001587723728022b0a571dd980000851dc3bca0000428ee52f5,0x22a7708b880000003e1dfd400008d1dc22e20000358ee107100001ac7c3bf88022b0a7e9dcd8011585380eeac008ac28ee44750045614770fb280001153b87dd40115561dceccc008aab95877660000158770ef28022abb561dd880000561dc2fca008aab0ee1f65,0x22a6e21bc8022b0a3b90dd401156e1dc86e2008ac28862e79000015843177680001106e10de400008ab2086f20000455842e79000022b0a173c8000000560bbf40000002b05dda0000455442e79000022a98173c8000115551dd9800008a9dc10ea0000454ee0a75,0xac21f680001158190cf4000081ab0875a000040d0643b5000022ae8219e80001157f90dd401158539486ea008ab710c43710045614dc21bc80000dc5610fb4011580b7086e2008ab71024371000022a431bbc80000008a8dde4011572b7086e2008ac2886355d,0x45614ac21b680001155610df400008aab087da000045558436d0000176ac21f68022b0a4210dd400005621087ca008ac3a14437500002146c21fa80001157610df400008ab8c86ea0000001b443f500456150121ba8022b0a218e8f401155126086da000045606437d,0x1589621f680001157390de40115851dc5cf200002b0ee2eed000022b0821be80000008a909f400008ac24867a0000455e0433d000000115203e80001158010dd400008ab9086ea0000455d6436d00000011a21be80001156b10de400008d35886f2008ac290c4375,0x455607705b48022a873b82dc400005821cefca0000454f677790000001153dbc8022aac4b1dda800004b1dc3fda0000454ee0579004561477163c80000ac3b8b3b400008ab14eef2008aab0ee436d0045614fe219e8022b0a7090d7400008a9dc6ef2008ac292c4379,0x22ae1562700000e15607f340000003843f9a008ac29c27756000022a7703ba8022adc561dda800006e1dc3fda008ab70ee296900455b87719388022a9e3b82da40115409dc16e2008aa18ee0b7100456147705bc80000ac3b82fb40115809dc16e2008ab94ee0b71,0x2147728fa800011585119f400008a9dc04fa0000000ee0df5000022afe561f00000007f07ef40115853f8ee6c000045558776e0000000770ff68022b03561dcb80000819dc3f5a008ac0d067736000022b033a1f00000008191af400008ab8558bc0000001c21fdd,0x45615003b9b0022b0a3b87db400008a9dc3efa00004555cac6e0000000ac0ef68022abb561dda80000561dc2fda008aab0ee1f6d0000000ae0ff680000bb3b87fb40000561dc35da0000454ee1fed000022a770fb680000770f86bb4011556210eecc0000210ee1fe5,0x22adc0fbc80001156e089e40000002b053da0000455b82779000000000137e80001155602de400008aa1016f20000455500b79000022aa005bc800000000287f400008a9e416f20000455608779000022aaa3bb700000008a829f400008a9dc22f20000468ee1179,0x842a7a80000008a8a9f40000002b0397a00000003e1cbd0000001150fbe80001158187cf400000045406fa00000022a167d00000011511be80001157287df400008aab140dc0000001401fed000022aa0423b00001158509df40000002b04fda00000010827f5,0x22aae423b000000042077d400008aab908cc00002b9081de500000008428fa800010a56917940000851d43dca00000010a1ff5000000115143e80001158087df400008aab150dc0000001501fed000022aa8423b000011585089f40000002b045da00000010822f5,0x22abb0fbc80000003f07fd400008aab034f200000015e1fed000022a860fbe80001150f86df400008aa203efa0000000f01fed000022a1f0d3c80000008787df400008aa103efa0000456141d7d0045614ae0eb6800000056147f400008ac383efa0000000d81ffd,0x22a217d000000115103e800011584880f400008ac01587c000045558467d0000000ac19fa80001155605de400008a9d03efa0000455801f7d]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 7 455 62 #[0x22b03491ddc40000002b12477e50000206a2491de9400008ac0d2477310000206ac491de9400000040d2474b5000022ae8491dcc400008ac092477710000000a9491df9400008ac29cc77710000000e6561df94011585385247751000022af95613ce40115853e4ee4f31000022aac4493da40000002b1124b6d,0x22aac491ddc40000562491c7765000022aac491df8400008aab1247765000022aac491dd840000002dd5877e5000022b0a491d1c40000002b12474e500000010a4911bd000008abb1247771004560ca2491dc84011585249187731000015892461de9400008aacd2477610045614fe491dcc4011551261247761,0x22ad0561dd840115853f9a077310045614e1681dd440115561dcba4f610045614f83b93cc4011585344ee4f510045558923b93d84000056248ee4b65000022b08491ddc4000000455207771000022b09491dcc400008abc1247731000022aeb491dd84000000469247771000022b0a491ddc40115852b1247761,0x45614e13b93d462b0a70ab0ee4f4100455c2ac3b93d44011570ab0ee4f4100001c2ac3b92d14011585384e84f5100001c2ac3a13f140000853849e46d400455d8e13b93d44000076384ee4b558ac29fce13b93c44011585399c277510045606e13b93d44011581b84ee4f110000206e13b92c54010370ab0ee4f85,0x214fe2791ad001157f3b0ee4f3100001fcec3b92cd400008aa74ee4f6100000009d3b92d9400008aac9307761000022aac3b93d84011581a88ee4f210045606ac3b93c840115819dce84f310000206772791ad0011582c0cee4f310000001053a13ed4011581bf8ee4f310045610e13b93d44011570ab0ee4f61,0x22b0a679dd440115561dcec4f61004555cac3b93d8400008aad95877610045558773a13d840115851dc9e46700000158772791b900115852b8ee4f61004561aac3b93d840000561dcd64fe10045610fe3b93cc401157f2b0ee4f610045614fe3b93cc62b0a7f2b0ee4f2100455fcac3b93cc40115853f8e84f31,0x45606ac3b93ca4011581a0cee4f31000022b033a13ce400000040c9e46bc000022ae15613d6400008ab85584f49000022ad0561dda400008aab124776900000011556249e4000000455589269000022aaa3b93d840000004552277710045614fd3b93cc4011585380ee4f510000214f6679dc5400008533d707745,0x22aac27919e000008aab9084f71000022aae4213d8400008aab1504f69000022aa84213dc400008aab1404f690000000ac5012db400008aa81084f71000022aaa3b93da4011585400ee4f31000022aae5613da400008aad95877690045558843b93d8400008ac289e4678000022afe5613ce400008aab0ee4f69,0x22ac8218d54400008ac28622e710000000ac188bb940000000015845e50000000003a87f94000000450ee1f650000206e13010e140000819dcc02ea10000001145610d94000081b84ee58850000001157c87cf400000044cee1f650000001135610d9400008ac29f24335000022b005613ce40000003d99eac1d,0x1155c90dc40000002e54443e5000022ae8218b8c400006e2b0862ee10045614431a8b94400008a8e86a2e710000001156410dc400008abc9904371000022aef6410dc400008ab218c4371000022b0a6410dc40000003215843e5000022ac85110dc40000003b19043d5000022ac8218e9c4000000454863771,0x22b0a1f0b9c40000002b07c2ee5000022aec218b9c4011583288862e210045614431d0b8c40115853c8862e3100001e4ac218ba9400008ac29e443350000000f25610e94011551260862e61000022b03218b9c40000002b0862ee50000206a2218ba9400008ac0c862e310000206ac218ba9400000040c782eb5,0x22af0218b8c4000000454802e71000022aeb218b984000000468862e710000001156390dc400008ac28862e710045614ac218b98400008aab0862e71000022aac218bb8400008aab0862e65000022aac218b9840000882b0862e650000001105610d9400005dab0862ee10000000ac180bb940000002e95843e5,0x22b037a90cd400008ab715843610000001156a90dc40000004547e3771000022b0a218ddc40000002b08637e50045614431d0d45400008ab315843650000001158210dd400008ac28c443710000000ac3110f9400008aab0863165000022b0a7990cd40000004546e3171000022b08218b9c400008ac24862e31,0xac218d39400008aab0863065000022aac218f99400008ac28d44371000022b0b5610d940000002b0d443e50000001157690dd4000000455b04371000022af55610d9400008ac28cc43710000000ac3310f94000000455584365000022b035110c9400008ac0d584325000022b03218f0d400008ac2e064335,0x22b033b8b9c40000002b0ee2ee50000206a23b8ba9400008ac0cee2e310000206ac3b8ba9400000040ce82eb5000022ae83b8b8c4011585384ee2e5100001b8ac3b8bb8400008aa64ee2e610000001155510d9400000045486367100000011a218d9c400008ac29e84335000022aac218fd9400008aaed584361,0x22b0a3b8b9c40115852b0ee2e61000022aac3b8b9c400008aab0ee2ee1000022aac3b8b99400008aab0ee2e610000220ac3b8b99400005dab0ee2ee1000022b0a3a0b9c40000002b0e82ee5000022aec3b8b9c4011583288ee2e210045614fe3b8b8c40115853c8ee2e3100001e4ac3b8ba94011551260ee2e61,0x45614e14b10d4400008aab12c4361004555877218b9840115853f8862e310045614771d0b8c4011585384862e510045614771a8b94400008abf99043710000001153b8ddc400008ab85904351004561477188b98400008ac20ee2e71000022b093b8b8c400008abc0ee2e31000022aeb3b8b984000000468ee2e71,0x1153b0ddc400008ac28ee37710000000ac3b8df9400008a9dc6e2f610045614e16e10d44000000455c237710045614fe218d45400008ac29c243550045614e1218c51400008a9dc6e3161000022aac2e90d94000000449584365000022b0a7c10cd400008ac29a243550045558963b90d840115853f92c4331,0x45614fe7090c5400008ac21c24355000022b097090c5400008ab855843650045614e15610d1400008ab85584355000022ae15610d1400008abb1c243550045614e1218e85401158539dc24351000022b037090d5400008ac0dc243150000206e15610e1401156e2b0ee43610045614fe6e10cc400008aa78ee3761,0x22aac3a10d9400008ac295c4365000022b0d5610d940000002b0d643e5000022b087f10cd400008abf95843650045614fe5610c9400008abf9584335000022afe7610cd400008ac29fc4335000022aac3b90d94011581a88ee43250045606ac3b90c9400008ac0ce84335000022b058190cd400008ac0dfc4335,0x1153d9ddc400008aab0ee2c610045614fe3b8b0c4011585384ee2c51000022afe629ddc400008ab858a7751000022aaa3b90d94000000454ee367100000011a3b8d9c400008ac29fa4335000022b0a7010d5400008aab0ec4365000022aac3b8fd9400008aab95843650045576ac3b90d840000002b0ee34e5,0x45614dc3b81d4400008aa78f677610000001153d1ddc400008aab0ee0b610045614fe3b82cc4011585384ee0b510000001153d9d9c400008ac28f677710000000ac3d9df94000000455c27b71000022ab03d9dd8400008a9dcba1f650000001123b87d94000000454ee5e71000022aac3b9719400008aa58ee1f61,0xe15611b1400008ab84ee02550045614e13b81544011581b855877060000206e13b87e1401158539cee07510045614e13b8194400008ac20ee0755000022aac3b81d9400008abb0ee0755000022ac83b81d4400008ac28ee06710000000ac3b81b94000000454ee3871000022adc3b87d84000000370ee4771,0x22afe3b808d4000000454ee2a650000001153b87d9400008ac0cee1f25000022b033b918d40000004560a74360000000008291ad400008ab84ee1f650045614e13b87d1400008ab84ee1f5500455c2ac3b87d1400008ab84ee1f450000000e14407f1400008ab855874460000000e13a07f1400008ac29c24655,0x22a773b07d9400008a9dc3e0165000022a883b87d9400008a9dc3e1a6100000010f3b87d940000001fcee1fe5000022a773a07d9400008aab0ee4665000022b0a3b875940000002b0ee52e5000022b0d3b87d940000001dcd61fe5000022afe3b87d940115853f8ee1f25000022afe3b87cd400008ac29fc4635,0x22b034190cd400008ab71584369000022aac218b9a4000000455582e79000000115560b9a4000000454ee21650000001153e1ddc4000000468f87771000022aac3b9119400008aab0ee1d650000000ac3b8679400008aab0ee17610000000ac3e9df9400008aab8ee1f65000022abb3b87d8400008aab0ee1a61,0x11581918f4000000455c21f5d000022ae15607d34000000455c21f4d000022adc3b87da400008aab0ee0b69000022a963b87da400008aab0ee2c69000022aac4b10da400008aab0ee2e690000001155510db400008ac2a004335000022abb5610da400008aab10843650000001155610db400008ac0d58432d,0x1155007db400000045558276d0000001154209dd40000000022a26790000000008aa85e4000000454ee216d00000011556075b400008aab0ee17690000001155707db400008aaecee1f69000022aac3b869a400008a9dc3e1a69000022a843b87d94000000455fc1f3d0000001153b87db400008ac0cee1f2d,0x456001f3d0000001153c07db4000000455081d75000022aae4207594000000455501f6d00000011556089b4000000455082275]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 6 62 62 #[0x45614e12791940000070ab09e46c48ac0dc2ac3b93c0400008aaa9247761000022ab7561dd8400008aab1247461000022b0a49119c00000002b12446e4004555892461dc8400008aab12477610045606a2491dc84011581ab1247721000022b03491d0c400000040d2446b4000022aa9491dd8400008ab99587761,0x22aac1f0b9840115792b0862e21000022af25610c9400008aab0862e610045606a2218b884011581ab0862e21000022b031e0b8c400008ab21584361000022aac188b98400008ac0c9e463800455587727919800115853f89e463000456067727918c000008ac14e84f310000001052791ad0011570ab0e84f41,0x22aac3a0b9840115792b0ee2e21000022aac3b8b984011581a88ee2e210045606ac3b8b88400008ac0ce82e31000022af45610c9400008aab0863461000022aac3510d8400008aab0cc4361000022aac218dd8400008aab0c44361000022aaa218b98400008aab0602e61000022aba5610d840000002b08618e4,0x22aac3b8658400008aab0fa7761000022a7f3b87d840000004560a4635000022ae14407d1400008ab84e81f45000022ae15611914011581b84ee1f05000022aac3b8198400008aab0f67761000022aac3b8d184011581b85584305000022aac3b8dd8400008aaa8ee2e61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 := widePageBank dict 5 5 53 #[0x8aab0861860004560a4f2318455c2ac27919000115562488cc0008ac0d244630]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at9 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound9 : ∀ i t, at9 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g8_0 : wideChunk book at8 at9 0 0 5 0x1001001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe8 : SafeN at8 0 5 := (wideChunkSafe sound9 g8_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ j t, at8 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 5
  · exact safe8 j (Nat.zero_le _) hj t get
  · simp [at8,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 48 0x10010010010010010018403000800c00800800c00c027c08cf8080010010010010018014008004004006fcc8f801f827001ff303e003e09ff807ff3f3e05ef807be01efcc8f817c01000e00bf00df806fc034008007005802f805f805001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_48 : wideChunk book at7 at8 0 48 14 0xc01421017003fc03800800df00f8020018803421017002801001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 62 := (appendSafe (wideChunkSafe sound8 g7_0) (wideChunkSafe sound8 g7_48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 62
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 48 0x210842108421001f0082443363e05a000d0c037c0bcc8f810a647c094fbf80606a0006f817c067e647c809f18c8210c60972148402d8c8202308622000de321042037bf323e062be02620e647c0e4037c08c410173efe01040fd3bff323e2009f00ff1000f8805fc057c621afe12013af809f819af84047c0f4fc047c0ce300df14c8f82c8421886300c157f9006ff8c204b1908210810414c8f818c02fc037c809f7e647c02fc146f84204afc212017842804f803f908420419f084805ff88200be086190422086097f991f02df842043f363e057e1080fc401e647c0056647c084000808c3100c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_48 : wideChunk book at6 at7 0 48 48 0x421084f323e10cf0fcf0f8548601be05e00bfcc8f8c14421084210b02108005fc614a1f04c8f80af840afc2257f323e053e03fe027e12abf9f9f01df981f011f095323e0400066ffc2056647c8054006647c08000cc8f810a7c0553f323e06a647c084214dff81c801008230901540108622000250000fa1085610858100424184780000841184037c1d4000804090206005f84480010006fc240818013e13e5f981f0003f8409fc224ff3bfe047f37be00be12a00097c0c4bf363e10811f834991f20158801e001f001780143e02a2007843100df8860021f008257363e318c737fe2104087c07fc0d43f37fe1000ef834ffcc8f80ef829c0201904301b06201b0003c400f08501bf981f21084083363f363e5294a4203edfcd8f8401202d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_96 : wideChunk book at6 at7 0 96 48 0x841d1ef90840597f8c07dfe00840cc200842000020ba0104210040105d1042100401082e8210801100220612042108401002e8421080010041741000208820083084034410840100414c210840000414c201a647c086614fbf8010dbe057f3f3f3f3e0ea14c8f800e421884304c8f801ac200008c2000c8400000b63100c8001e1007991f021001323e004300000421004046647c084c8f8108420190822023080202302df0236fceff81a8401e10c421880043e00740030840321006f82647c164218843000057c40ea0000200823080cf83fc64108606e647c085323e04b4fbf8000051ef828f7c264fbf8000a3df0034 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_144 : wideChunk book at6 at7 0 144 48 0x190630238c83181684410c806f20883181b842180831081573e301fff80a8805fe3981f059100680efc0942035f181ef8c0c7c117c6087e19b9f0000a4210840100400ba1080b8be00840d43f004107c12ffe02bff0802067181cf8a6c7c40c61084310c03055d3ff812c0f7c605fdf0040a40efc605a077e0080221880207d81bf81cf8813f3e2037f03fcf8420033bf8420001e806be067e4210842041d7c21180008f3f1802103d0821100420c8406b1002102b084420c6304b1806e9ffc0953ffd1ef8c20aa0c832108086004003001e3e401f8f8421033363e202b0c411016d1ef8118461090631829 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_192 : wideChunk book at6 at7 0 192 48 0x2dfcc8f82cf82bb7e10840d59f0842003f015fc157c84210210835fc210800fd5f0840ac21108308412e200f18068220c810821842108021004008fe10e31842418c126411063037053f0234fc0073e08210842108021004147ce00a547c200800fc008be1037ff80a9fe30213fc05cff084006a1080b8320c84202184137c0b4df18109be10800d421080200800e7c1cc210802100420037f08708423084010800d7c21e0033f02f20068424021084210802104bf08001221088218840961084210800305d2fc6102b2fc21000009253ff81384127c0b42101727c60424f8420035000205fe0821080bc000008100815608fe302f90842016 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_240 : wideChunk book at6 at7 0 240 48 0x21080210358fe7e7c20831f840200012630008000c6705f00405c210842118014800c40180070008000c6305510c05c210840000414c201a200d00803002df82a84034401a108421004010040e7c244310c63082082011cdff812c401f9bff02400308c2120c21053108421064202a9bff1815c187e647c1164204205b204204611081081bc82204206edfcc8f81bbfe02e24c8fcc0f82788035497e102f0815fc40bbe2a03f05ff1d01f8421c2df8020561080bbfe02eff842057182dfcc8fcd8f881e421086018420aa0a647c0c60bbe04aef842057059f05bf1027 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_288 : wideChunk book at6 at7 0 288 48 0x300041181b841184037c00ae647c08547be048006208c0844210c41061f05f18c21204209320881081b84034401a210c2056a4bf082df8279023101580000833f8c00bf3f842210012421082ff8208c03000c201a100d003080680184220210806884218820b7e0be220882082cf82f8c197c4410415fc1d421055f037020221200b83100d8803418084201c88201015880344989f02f08197c4300800989f104ac220811c014010171003c065f989f210602108409797c00008c00004010428020c7e000800be100d184610902338c210842 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_336 : wideChunk book at6 at7 0 336 48 0x4201b08420000020550842008000102e882108800dbe0000021282940ebf303e210009fc20e6e77e677e5ffc1d7c097c2af5f100020084010408fc26c100408c0e3e04a0076f8c1c7c3313e2075084200841cfc00d39f800010400a736cbf33be0e3e0dfe043e1578f80001082005dbfc07fc0deff1000010040104077c26c201a0807cd3dfccef836f832f80df855836f800108001080810e0058840332007e92fc40d7e09f180783204642021d7f3f3e06f5f84210351906102b0002108000118200842c014300f8c001042308ce0d310c6046000000088201840b069f0a53f3e042084064001b4fcfcf841069f0844303f084211840105380401040dc2201710421004010531886302b0840b7e072000421000220833 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_384 : wideChunk book at6 at7 0 384 48 0x84002df0390031838f86627c40c2108021073f002f84034208808c201a10806400a10806400a100d002801400a0050028016300f0816fe647c00b21084005ff0041846108401000001038c800080b6321042037084105bf043053efe307bf05befc24081a80010004110461003cf80e15fcf8402101f8043021000210800008400008213280000823082627c1e4200000ac22017039f880072008020001dfc184410840100020bbbf8421035081c7c400026840dfe2991f1000afc234fbf880a800cfbf8108201c0060050034f80a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_432 : wideChunk book at6 at7 0 432 23 0x80180167dfc620371cfbf8680fc40c2100784402e200d1084042005002882100c207e00003101b001cfbf84406e1080642100c84034200e00308005c00c001a0000b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 455 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_48)) (appendSafe (wideChunkSafe sound7 g6_96) (wideChunkSafe sound7 g6_144))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_192) (wideChunkSafe sound7 g6_240)) (appendSafe (wideChunkSafe sound7 g6_288) (wideChunkSafe sound7 g6_336)))) (appendSafe (wideChunkSafe sound7 g6_384) (wideChunkSafe sound7 g6_432)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 455
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 48 0x15bfe0002a07c820000004fbf8013efe008045e32040efe647c18cfbf81cf807303e4180a10a7323e3252afcc8f820f81ff81bf8e817c6067f303f3bbe3294a053e047e01be013e4220f842063e00801a7fe32840108824981f204cc007bf5bfe103bf039f037f180bf8409fce11806b0805f8f81035f031f24dcf88020111cfc0c7c200040bfc1f4320c8510c4057e52010f900b7c642108e21048dbe4204003be11cc0f8c24085cc6318c85190651880afc42185dc045044302bf1849008864088412084010045421483029f28c0419277fc842012f9081fa9f027f09400a6b4232012f946118c2318422100400e58c63214641906047e420c820bb3efe047e5186607c211318c6420c8319083288220857a5195c54010f9007fca033e5114a52948e2904940010f80df84203be509028ffc077c21981f000df842008830c4824280cf80bf84202be0284a528425388bc1004014f8c4320c6027e3110651086163015a119004fc6118ca118c2460444100401154a828c8023e5034a521481523e01fe10cc0f8020085084f9948310c4210c037c6218862288a510bbe10805fceff8460f3194a818c027c832146f294a528679f7f009f20c210039c63190630886470c6420c251843340000020002000c42000014a10842108421088318862108000cd803f887303e21081dc010c023003f8873bbe2100020002f8788699e1f192747c6418c4210c737fe3108417f9e1f080410cc0f84412a981f10c017c00c700c6400c8020c43005f210621867bf37fe214c0f84210045c031900320083108651b8615e30001f804014c0f8822410c007c421cd8f8c20fe014def880205ff10e787c68102efc007c601844208c200910007303e004b089363e24026 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 48 0x3efcdff881cfc210042009defe787c650802100421e310c1e7c64077f10c187c6108d602282110040e7e110041180633bafcdff839f84010038f84f88018c40dfe50610ca220c1b7c15eff06df20402180010048c651835f88136bf9bff290610034a8110a21034f8c452942551ef834f846208c1cc529502067f2832f880510ca52868e6c7d00c7e312088221082942f67f9b1f1942100421087485065f2a018fc80c3f37be1080250940509781004b00940518b080214030144520044238440bb1048190a2294a2194442052a6df04fbf8c4000000a3df00001051ef88184210842108417fc33bfe20842105df00df05bf1394dbe100400bfe101c200000101c200805f80020006108b2822108220886105df188620b147be0bbe004eff8421120950508816fc2513c61214a42867a3df05bf004411041f59f981f10c15fc157c10fc2ad9f14fcf84421902001df0a780632006401062182bf908310c33d7f9bff10a607c2108024e029500182af9004288a3794a5238a1daafcdff887303e108401261f80ef843303e0080224fbf829f807303e4180a13a8f88937be412010fc2240a7e0a3e2190200040842906518c6429084025f2102f42148320ca421080eb19464191d120c8087e419064194651bca52104a6320c830918320c6019082105cc63190612306020c03190815f18c841906404ff20c8320c41768c83190137c8318c6320c821063ca5412647ca097e5294a51bca51bca30f98c127c63238632520f8c8e18c6518c832086ad08c808be51842008c610884010039420c808be4294a219063047f20c6f20c3ec50443047f19421004220884200801cb1822f848c080a2088601884110c21c7df0126f7c804021f843 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 48 0x1323e0a55f9bff04c8fb4297c28fcc143f303f3bbe500040d7e0bbe047e3a31cdef88614fe0c69bff9cdffcf0fa66ffe6c7e747d0210a6ffe6ffe6ffe6ffe627e957c7052fcdff88210042007f47f3c3e208021006607c27d0fcdff8420084ff8408428000308013be310c842059842488a209bf11485210274ef84df884100a607c800802cc000021000267c02188200142061438c210042104bf8864188621204210001da1004133e2184bf8041008e0098021840001020000200145c5000000080129e0034060086202c0011440588022012f8b48531244320c431084340c4310c4313ca21944a509d84010a518062180632008a1108e1103b4104419044288af29443288840c700253c000004314000008a202c447080c111c2521084320c49188421a0621886588c4313ca250ca25285668044100000014240800048451020a14c050090a008000048f8040008200049f9420095f2082043e28e10a827c42108431085413e8188a0134026800256820095f080e00340000820014002040c088780000024fc1303e310000000247c02085f10000cfe1000ff8c18421504f8a6c7c8310c421085413e21cd8f8c4310a6c7c43100033e1004127e21d04f8042104225806608c200008100001000077c6442008247c43a09f00841089601982228400014235800013420000df8dcd014026cc000047f80237c227c40001a22832f8810101a2280cf8d1842a09f14f0fcd8f8c43108531a018fc6218a63b08629a043409ad1b1080208ff10e827c021042258066088187c20000a11ac00009a100005fc73c11bf3c3e10ff37be2084202be10000117e22a27e6c7ca108022087f0842a6500c010be30570220a6c7c8405b0bf363e214c0f9421004210b3880129e00000610c40581a0114405892011004fc4fc21092320c4310a621a0621886278c4f28865129428a00000981f1880000002991f102647c3323e236804d9800004c0fcc8f8800008b3bbe204040116777c566107e202f80a540060ffe4008a37948529433d19453bfe5282cc207e77fc0500df05bf09903f37fe21840100002fc2200831c24a55f00812cdff88652824991f252afcdff8277fd40fbe0f7e0f3e0ebf303e02941afca0d3e013e38f22100ffe0869bff7cdffcf0f83bfcdffcd8f89089bff44dffcdffcdffcc4fd2af8db = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_144 : wideChunk book at5 at6 0 144 48 0x60000000c02324060000d108400004011440388608fe2ba4884298c6310c4210c43124681886220864118c2771806400ca510c05208061086f20861d622103209051892510c8520c6186800000040094f001a0300431000011440588022022f8af900c010c4000000200405a8001204010142209185413e29b1f20c43108429bff10a6ffc420004940001a0000021880004c8f8a647c3323e20af7e607c430c7f0c5f043f0ada0000200bff080e001a7dfc010028f7c147be25200024fc1303e3100000053f881ffc2087e22613c424cd8f8843108537fe29bff00830fc53efe000a784f1093363e210c4214dff88020c3f9bff008307e7dfc000bff1990a827c5363e418862108537fe214dff804183e000a2a67f04c0f8c4000014abe0a55f0802ffc14abe25e0b7f0aff100000052f881f7c2163e1041f115363f37fe310c4210a6ffc429bff14dff880012300000180003428fc4000000f7e1102607c82081807fe2c210849108539e1f1084210a787c4310c5363e5188620005a40158421084201000030000008001533f8000008411840efc60c21d04f88421004610d201880201040100167c02039f15f8000002f7c02a67fa09f018000047f882a7cc2480001040f83cf8800bfe16fe177ee1002e7c40a7e06fe54318c621a4647086418862194621887363e21828f884127e2e648842a09f1cdffa46248c49108737fe0efe310c499b1f9e1f88c4313e7e7c439b1f14c4fd33f933bbf9e1f11420080006bf303e120081ceb7fc200802e7c0101c200340000400104206be00100008b7b7f991f0a1f003af800cfc216be1ae0b7f9b1f10400e7e2981f0818f84000059f88fb5f9f9f0b3f981f09ff071f02ff0d963e15ff323e0b2c7e6ffc5303e108021004f9bff0adf981f084210895ff37fe15be11042008b000a00000028277c400049f82607c62081600037f882202df18b09e210842784df88421504f8a6c7c8310c421036f8842100031210842c8042b204210c0210ac0308561095f080a16040470bbc0000c018046480c01240002842100e22080c10c0afc574910c491892213c6318862194621888219046309880000277fc00981f28820580029dff1040c9dff13900253c00000439ddf10000981f9dff1016200893bbe2b3200020abf21043075cc8f88407300c6400c8010c29fc832086177196647c4204d854fcc8f80a0b2a7e6ffc210042100422420a55f002647c1acdff885303e01034 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_192 : wideChunk book at5 at6 0 192 48 0x21a473c3e324e8f8c42188639bff1083c71fcf0f8402086607c22d3fcdff885303e1004084010a5180621806320002208819e0e1f1844204d0e6c7c8300015f0fcc0f8e607c40014421082cf0fcd8f840318420084613a940301501bfe1bbe40dbf11405108af28005114451bc584f0fcf0f96787c6812063459021210810d0410c8528a8dff9e1f0806308021004230b1bbf3c3e3184220800008c29c1b7f3c3e208421080000d9f0bf003010a300c421940310860008441106f10b04418d0220c62108a510ca410c842076800002607c620001323e2991f0cc8f879c1323e003907303f303e2103284218046106bf86af886010862003ff87d8691cf0fce8f8c8218c6318e6ffc420f1aff3c3e308061080211318861abe324e8f88630846b01141184401039f84401042008c3fff37fe218400bf4fe77fc53bfe000001167dfc34fc22084421043d1f981f1cc0f8842081503e1a3e1188630844209b0842488621080318c0230c44106684210c419fe19be2188439ddf1084218010fc425f3fc630802101df1045303e40863c821866f8c64080620080c7c0309c40100434310c82108821884020c4250c430d70c4348c821886f108451884a18861c200ad08c8193e51842008c2121c010077802b4232520f842128c21100200d1000a0000197e0981f188000002afc40083f082009fe2b28000000400940001a03004310000114405880a110327c5a40000021880000002991f102647c3323e20b4002804d9800000a647c4000045af7f10202008a097e2c680000080129e00000218800008a202c40110127c50500002004a0000000862000022881010044a41f1378063190032008310c31fc8410c33e0294a800c317c80291451146f290a52880a000147be0000000c3f008147be100801ff07c00151ef88009004810180900534080a1010013d085610c02109421084217fe108297fc2101681fc30081a517b0a624886418862108681886218862794432894a13b2900c010c40000003086202d4000902008040096 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_240 : wideChunk book at5 at6 0 240 48 0x10000000061000104c0f884101c33c1ebe010840991f0040861e7e218c629bff08108620f1f1081323e102100430084210044008661084200c384318c62194432246410c63208419bd7c020f1f10800075e7e21cf0f8c6206bebe1e7e100c6110822093e3f3c3e30842206b800000010000004fbfd36f8a7dfc42007e842108421084210842708421384210869f82ffceff8057421080100020004000ceffceff8436c0eff981f1cc0f884228828c20060214601884018843000822088348808500c0540082100a2115e5000451146f1010801808500c4200c4218002208834876c0318c801900418861dbe4208619f00c632006400c8a1886228c2e420601884300c421900310800200600ef8c0320ca01086000042108630c310218c82110431904320c6162100430084210802200433084011840187f86318c62194432246410c6320841ae1004010a5180621006210c00110441a4407303e1dbe004fc3f303e3981f1084208bcfe010842102aca1c7e1afe0981f24c0f90819fe1ae10846004faf884207d363e320c62008031842c001cfafcd8f8c37fc0010c8000861abe1a7e16fe00075f9121d3e20068f8c337c8342908310c442070f84093c3e210c842084324e8f926c7c429e1f2b84310c4424c4fcfaf8d1ebf9e1f1840208a607c220082f4fbf874f8402084420848e7f108401025e7f9b1f0806310420084614ec7c1323e0866ffc5303e108420e6647c000872f82fe5f9f9f981f0590020e1f981f1cc0f88641082dd10e6c7e6c7c9363e328c28c000277fc00981f188009dff0ceff874c1323e003947303f303e21032802180461071f8873bbe2000420053f87d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_288 : wideChunk book at5 at6 0 288 48 0x180000020a77f00000018000006614fbf8043c21084210802101f1112314d8f8860007c84210922008407c421112300a7afe6c7c4300014efe2ae10842108029ebf111239b1f10c000e580000020a77f04fafd33f82607c4208182136fc000b7f9f9f9f9f087ff85bfffa55f0d9f0b3fa05fa05f0b9075f827e7c00b3000000000004009f7fadff14fbf88400fd0842108421084216842108421d3e173f3f3e012b8c39fc02981f0081df5f88020fdf1082c7c0009f3c3e310e787c639bff104e84210c3afc42187df8862108430058f80414f0f8c649d1f1906418c6318c737fe210809e1f18c93a3e320c8318c6318e6ffc42101d7e204c8f8015cf0f8c220cc0f84220870843107ef87df8842182647c2ffefcf0f8c6104c0f8420084417b18861f7e324e8f88630846b0114108802981f088020840117d8c649d1f18c235902114c0f84210843be0080001800000060801303e2104070ef0849108421092210c5363e3180461805200047fcf804204c8f801ac210c41efe210843182647c2cfcf8041efe210000ea787c439e1f18c40e7e7e787c6100c401044127dfe787c630802008822600800018200000030400099f1084101c40c2124021084212442104bf8c63008c3009e000948421085810842d08421084e1084af8001fe00000000c2000010070f849f82607c42080e24610842124421084214d8fd04f8c5363e3188620005040008000800123e21082068588421084210a827c6318862000314000040000200dff08ff006df88410343ec210842108429e1fa09f18a787c6310c40008cc4019040108020ddf0dbf00c400d1888318893c3f3c3e2210641286218c3bc010c020000200800fa18c4310c43109431084136000061000008003108000a50849188421084220c601186210001c20086011842000440086610802308030f50d23188432886448c8218c6410835c000002000410006210407005c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_336 : wideChunk book at5 at6 0 336 48 0x42200420380410842008421080000df100210842000420080022fe1000011043fc010840108420c83a097df008af8043fc5c11718802115f00421100270002200442100010080013b0000040208b22a29f15e3f8844fcbc1086f88e84a2100421080110844fc0210dc018c3018030284447c02118032e18842113f1002200c01105385812842223e1084210b065bc3f0802010108c210842c08c2108c210a3084210887f8421100210840008021c210842110ff08430084215802108401084216002008a784610842160461084211851840108220800100400084da2000000000208802080e00802008718023040003c02008c100002304001004100020089d84000802380000084011800104010043d6278ac00000010846000021be3109c06884d100e331856e2000437c0208c22080213a17e308c63102b84400842108001080200084f840000441109323f9edcdfce3f885fcccf803f86a885f842108001080270800000c33401084210841907415afe0109f0083f8b821a31004213e10844009c011004200042118424c8fe6c27fb33bf2ffe20be00be1aa410c43184801108419884205b840086118c2400040210414e1190417c10421084220fe1084400842100020087084210883f84210842b004200842008021ff08c2320481004417c82188401867882f840708162000010840200021af184432044308440004213708c23204820ac01008401857c4204c0f88420614c0f88621026802304000000230400080023040008021fe208421080210800030401004210d510020388410882100401080200cb80200000000c200000018200eff0cbf04c0f884101c55c000000018400040210820385c8000080008042104070910043008c207e21ceef88001003b7c39e300063000203e01cf5f8840300c600006108403000210813efe187e0100601ef08424884210802108831886210a827c0010b3d7f717e0000060000000013efe183e010338421384210882138434efe114eef80270842700021002957c2ffc2373103f00e607c42103b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_384 : wideChunk book at5 at6 0 384 48 0x318c6518c8920ca310acf888318c366218acf802358c231904119c8200840204222b18c8320c832880418c213719005100831841a4a108561084230841ec20c55fca32104d7c85123f210832103cd5fc04153ff8440db18c93f3e419062abe420c8263e318c3c403080012044000042100415aabe020a9f904106d84619f9f2046470483151f20c8410c6318868a8f840700053fc40128010844310041ee946570a6f9052fca28be5114a529485214a27fe2760a6f8451fc20149f0104f7c2e52fc2293e1180028fe1000200bf0a28be00960287e1141f000a5280a12cf6f94a22982108b684ac2144ffc2013df104a5294a0384850ac801967b7ca508bdc6218c4efc62191e41944518c619f1904efc012306300ca3014242104121c211158c631804323864180a318c2173180432380028c63084384210842118421084210082b08c21080835984942273e100c20aa20846218c621081c5290626fe26be4194a529447fca520c852090f8989bf80820d3ff881b4d7e9ffc53efe400420c24604030048c2102108f4651cfcf944c7ca5ac1f190a5290a529441e1210a267e1010a0384850ac80114a5294222a63e30006000818423584430b02018c210b20ca40948521485210642102e509433f3e5214b00948e2856429485294a5294a26a5fe42d04f90ae214852096fcd8f944afc49fc8247f363e5ac1f294487ca529447fca5a03fac1f26d44b7c01282295f840253e508c20ee4fe110021a7ff125f284bc4308c0408c6306923f1002004fbf901de4121f080210800301484110c109021da1447fc439f7f288c22944157194641906411df20c8320ca321485a03f2118422452477c2237e12000100422c235844108021188e10a108421084e1080213840109c200843a422004210840008401000457c20000220ac223a100421084210641d04bef8045fc0233e2e08b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_432 : wideChunk book at5 at6 0 432 48 0x31960320c8333e323864197f20c8c19065194ab2944cfc830bf583e4ac1f18f3cbf8caf900008400004584210842108c00183da9f7f00064fc020884dfc015f27e0009af800406d93f00c6e10c64053ff80420b3085810842c09181084210840308421580a16048c510487c2303323e323e3084637c2042323e101c000004009c0317e1008020f71043323e4282aa12842408c7f84a1294452846020464614a22e118ff0802038441008e000407108021000227194641906418df20c8320ca32144cfca52108e711c415d8df08c5f8020200010294240cd8f94a267e1294ab29603294a1f612144cfc201940709024008a5286b8d6010c0a0842318c21627c64981f24c8f94230fe111df0d7000313e0088001184300022380030002000802108c111c46fc011a384630cc8f848c0902222c630fe12308220843100629230fe101c2038802004210804700840007fc0100d431100310820184296318061184020880218064185f08c20104a02894c830be10800008003094401040408422188e23e8421991f204b00902222ca1294450880510d8c8320c83010630904418c2be318c830918301061190630af8c8320c8307e4190641897f8c61a28c8320c631908220c6127292647ca303e5295c528de4290a5a09f294466317ff18c8e18c82fbe318ca3210630ef8ca320c8320baf906419065194a42899f91ce2104fe4179f0048c28c2000c050908208421da1064179f2944520c62f7e419063177f210444317bf0046b19420004641044028421db18bcf8023584a200861080a318c21c611b043177f080a2104a0090415900218c6111d08c6416ff182ab6f906404fcf94547c234c8f8c82e7e2e3e2d7e315ff23a647c93f3e529455fc557c4dfc4afc477eb07c7edd7c5a7c64000a00770842108b3f8421100210840100401c2e7e108aef8001003bb8f84650802237e0090809bdf0c98b7f8b6f8b5f8022d3e2cfe3143f08d6400054fc53fc4e7c80129f165f163f200587c2123b5ff15df08020083686418862159f290537c82b7e24fe42108321093a3e29eb7e121020149f18c14ffe4125f086f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_480 : wideChunk book at5 at6 0 480 48 0x4000def80220004610c00088e000c000800010b1f8022ba108421384211002108400080219610842238421080000847ddf8c0000aff83186efc0110842180033046000cc118043304577c011491b9f1b7f1826dcf846d7c01010000810806dfc6d7c200004200829c210842160421085810042353e10842b24c8f84210b00108056fc68c21024094036806018c60100a41888250464484811470ac210ac2308561085635b421604270082138063159f08b684210842108698fc2108560284210040510908128c8300c6001484210240908e08768421084270842208421084200040008798421084e108422004211040008658561084210ac010ace10856248421084e0500211006b08b5800a9f7f00c9f804110455fc218e1084210c021090a1004050ad02408461188a11846cfc6408c0408c8c19045c211b3f080e00082038441008e00804100044c2108424084210842050c2108560991f0840a192777c22cb19464190641adf20c8320ca32146c7ca52108e711c415d090a363e100ca0384812004529435e647c6bfc6108d6f84084035fe009c0009c0357e10000010802101adf08d5f8020200010210858108469fc20084200846a7c210042c00a6f89f84210842108d4f842124c8f842108d3f842100cff84200840297e34e1384210842353e0084e1084e10ac0600421080c00844600a4f84684270842108469fc0109c210ac46004270840600561018028fe119708421804a1084234be108468fc687c2180430034a1804b0694517c2372138421084234be0084e10856248021384203002b088c0143f08cbd1f80221092010860004621886608a0f80222e11a1f000e508002008401057c210cc8f9467fc60ee119ff080e00004009c0001ca100840107f842108564084210ac215806180421580a10b08c5104efc22ee048118440180630140520c441282323c24088fc63204011ac4318c0018c215f18c632040010c64199f191c1000a318c2216108421084233be11cd8f8421080232fe100402561084233be109c21084270042708caf842108020139f15d044210866fc219b1f10d6210c431083bc2218cdf8402184a301c240900318708d6010c0a0842318c216318c6118c2010c94c7e308ca028c63198222a108c6320c83091830106109063186f84204830806418c05210842114120484238246099 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_528 : wideChunk book at5 at6 0 528 48 0x94210ac2108461083dc6324fcf906418f2f9063257af8c630f1e5f09078fc010634a32b8787c83bfe51d9f288a52948429680fc2113b0787c23b7e108eef8093f7e173bfe11ddf981f08023b7e1004200d50a3b3e2095a3afe3abe1004a5280a12888f80a60842008b6c6218c74fc6220ca228c210b18c83a7e20914318065180a12002438420088ac6518c747c832146b294a52d01f94a1dfa3e120c21082bc6318c02191c320c05184210b98c02191c40146108421c239fe100c20ab08c235842208c030842136108421604241b8210842100c2108485084046118c14d4651cfcf96bd7ca51cdf19465290a529441d214737c4129c8008ca0290a028420087c846b088616040108421401104206a110001084018002184213611020008030004308421361084210b02108e5f842124c8f84210802108020183f15d081204a318063000a422881204847043dc21084210842104c8f842108420991f08020991f13f08430084a1084210841323e108430034a10960d28c0f845bc2c08421204210842100c21085602842462882ffe114f084090201806301405211442282420bef84847044fc2c0b0210902108421080610842b014212314120bef8458c280a300c052108120424c210b12006300084090240858c231867e7c81191c120c717c84208631881a509433f3e52c02523825230a4290a529443561084211842b0843008402084211ad4109c0518bdf8458d810842120421805610840308421580a10918a20bcf8458d610ac2b084211842108601384020856108c727c21080a359862e41c9f0048c28c2000c050908208424090e22ab0842108c210843009c201042b084638fe1084051acc2c718e3f8023584a2008610840518c610ed0800a00c020882107b084210c0210842104c8f84210040104c8f88a851c3f2027e7c717c02ebe15e10842377e36fe10842008020173f0e5084210842158421804010842100421189f0842c24c8f8b8f8c2842b08421104210ac210842100421080200805bfc5142b084211c3f08561084697c21581435fe1084233be050c8f842383e37bea1b7f16df16bf092884e1084e1084e10842108021080000e9084211c1f084215842108021084011bff5842100b2f8ae = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_576 : wideChunk book at5 at6 0 576 48 0x21bf981f192647c867c85fc857c84fc82fc22361bf00c2400c84204210958c65190632106433e418c6423e318728c200048100000000401051867c05180209e10642fe528c9303e42d01f906318024208385fc049b1f00400df19463215f20ca52146b294a52906f94a2065080000902000060000414615f010600801661184220086308c211808319830d2906427f40be4194a5296dd7c8329401214841fe28a13f0126c7c010037848a0846009181080211e90a429277fc847e80fe6c7ca528d652107f94a52906f94b6ebe529680fc76423e1080008a32107f882108025014043042009041d614837c02014e3214a501880294346328c8320c8417e419064194a4290b407e47388a61082ba0bf04d8f8482004010601982208c2218c011847c64190641808318482204215f18c641848301061190210a58c8318c8413e4190641d01f8421a28c8320c6318c822042127292647ca40fe5295c528de5190a5a09f0844663205f18c8e18c8e18c6518c81086cc65190641907ffc8320c8328ca521680fc84231827f2100f8824514610046028401084010ed0832100f94a229063203f20c831d7af8422221901f882330ca10042008805084010ed8c807c011ac251004308405184210e308c641f9f991f06bf7f981f20c53f3e5a4bf0856991f1907f7c7efc7d7c63dff303f3bbe324fcf94a51e7f1e5f1d1fa03f084797ffc7cfe607c60094211bfbe11edf08021083bfdf8465084200cc0f90137be17f1f9f1f7f1f5f1047cfeacfc63afe308d6008f1fd27f8c73fc13f7e3dbe41f1f04fdf84200927f7f8f6f84210841b4320c4310f4f9083c3e41ebfa03f21084212747c2114febf0908108eefcc0f8c147be49fbf087ac6319464194621e9f11061085dc431e9f104661846008ce4100420102100445631946419063cfe41907407e31868f3f84a3981f0841b6319064190651008108426e3210a2010210834 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_624 : wideChunk book at5 at6 0 624 48 0x487e10802004f8c6308c211004308d632120f8425014611ac6330451e31846b18440190212946308430e318c6118c2010c8483e32046b280a319821089481190907c4108c01290002848c200860102c004846085748320c8419065294a52108b7c831ac3ac2118c641906120c041842418421aa1080090621948311484211202102c004847088a13d8cb01906423ff191c3211ef906460c8328ca5235f29680fc8473e31ad63a23df23bfa05f0042018001461084210842318420f7211cf8c0400c40288a010084610640ed425284446fe528563090052948d7ca4294a23237f080401000306d080a1000012040000800100410cb0948d7c230902100480200a172540fcfbf919fcc4f8c0463e427e1b7233f18c0e467e0118423084000862108617b09423231f204850ac8029485294a1c631f080e0018000800010000106381210011886128c452108920c2b21083fc422ea07c649f7f2531f8c8bfc600905f873c0500c8bfc850188210ca4294a19e22ff008c210840108621082c631806000842180661908b7c030144518d622b2116f8c000080511402010841808230840457e119089fc897c1ec210842453e1084400842100020087088afc211114f88420804b1840230c201284308421149846119024080244fe410c4318c33c89fc203800b1000008420100410d78c221902518c2107384a11912f90242856009445294a50e312f8407000c2000200004000821a223f981f192647c887c043fe000fff87788fc0110862208777c200a1846318464090230110f90831886318c3dc43e1080208b18c2308c22008632107f84a028c660ed84a5284643fe4090a15900529485294a510b0ff846000013fffc23bbf303e10042109708421084877c21092647c210840100401175f12b0842121df0842109c2158021080210802293e1089e842b08561084610ac2108420105611ac487c210146b30b1a01140100000004310000314a20118e100435d7c2293e1200010040 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_672 : wideChunk book at5 at6 0 672 48 0x108028c6410c23114840102c004847083dca81f9f7f24ff989f1809b7c85fc36e118464090230136f906310c630cf26df080e001c000042100040106684d3e110844d7e51106208f0f8659afe607c64991f269f0930f8a92fc92fc4208eff8a1849afc010002001c0011821000c011820001401182208eef8463424d3e00800001c00118200800d008c10800d1004608823b7e11974a128099fc997c98fe627e80fca1294927ca22bca5295e52860528ecf8875c24cfe00800001c0012820080048fe011820001a2008c110475fc235a101c997c020802101c4110041104e100eaf88f8498fc20001a110402000070000210041ff28461261f182b84987c203800001c00080006844100002100424f204801846310ca128c45210892102c21074fc42661084210842104c8f84210843303f323e10041323e2961084212842108421981f991f08421801a5084b0696777c22f60e607e647c97fe627c5313e43fe3a3e1f719464bfe204d2ff800d001400180000000008020083bc2325df0820cc8f9496fca159005294a529431519433bfe5282c8c967ca12848dfc60fe1000967c2038000300001040208000008401180010a780001000410400300000082b408806cc8f9033bfec257f255f253f989f991f094a524ff24df182627c8bfc857c76cafe101c0200046004000080000836cabe000006001a0100000004000a5e7c0010f80000062253f10006000048fe20184900002108c610852f3e018069c4408c22251f283480947c00080005004101c003000000400000424e8400100013848000006000020c5401000c00000010c0000821624ff0006504527f800230849108431084300031d284a4088937ca5291af8c23014652943ec9be00880300c18c528892fca493e209480194a5194a1ca4bf0000600000001a010040000020083e52124f880000091fc0200a5e7c0003445128c2113f009af28062e31908108d6218c61004210af8c810886308d63211ff84a018c210e38c63190810086318c8e08405184210eb22fceff887363e487e0091ef91bf8001f245f004420002477e11086208e7f86f822108410886110090fc62108621071 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_720 : wideChunk book at5 at6 0 720 48 0x10a12803323e2991f094a4b7e5115e5295e5286052903f885dc2048008c4309462290892102c210817c421a10812002310c25188a422404205800908e108fc2320464090200946f906218c619f095011945f902428564004a5214a5287b852946208ca40b001208274210b1215e308c4020580090418b184601942210864484a2114630ac63203f108fc6108ca510c252082b2082b1804418c61fe1024014611886128c4521124205842100f88486318c2309041100431846b190a47c21280a31984ce4291f1048a28c2008c050802108024110e22b18461288220086308d632147f842501463308fc651fe008d612880218421014610843b4410014000041084210a89f08c851be517e2084785287f981f14fcfd25f847ffc314ffe4f7f313f407e4e7e2257f113ef8823fbe24b2938f88957c5313f303e4212647c23f7e216109c2108421080215842108421080000fd0046108801108431047e7c2be513e1287f00c99fc24ebe358c444d25f84967c64a7e48be222680fc9ffca17c8e283f989f22680fc8afc88fc243be3efe437e3ebe2357080050be0080070000d0082000042080422004600a2a0fc01108400940f848208f8f86593ffcc8f84211eff081080e4ffe000420380410840710441088270807b7c51cfbe4f7e30473ef840700800128000000210001a24f3e008080002f8424f7e4f3e100801004420083142137f889afe607c6324c8f928f8c4208f5f890c6308c0318c8f2044210824108631856318f4f884f42108421080210842b04c8f8421085940bf3f3e104eff8b4842108481084210840d184210ae817e647c21231449ddf08bda3981f991f112ffcc4fcc4f910f8f3f87d84211809dfc8310c630911cc8f884204b8cb323e2102684610080050481004001042b464ebe309480aa10849d7c20080410002008041008e010042261084084c8f843323f0273f271f5cc4fcc8f94210900487e467f313f4c7e433e38a10939f84070882011c0008020008020f50849c7c20084e00040008002104020003fc240842b0900126ff1846020c640d70049bfc013802109c20004070002020820008e84a0080200002008006008c10800a180460882508a1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_768 : wideChunk book at5 at6 0 768 48 0x10108218845184842159f88842bbf0e30000573e0a05f18800000adfc012b5f0800563e272008ae7c411084112c0112c4308c0220000128002aff0845c601846019002195bf9064104630cf5bf88540be10841bd014a0195af9002295e5214a5294a55be20ab5f10e817c2108c1e540001002500000004310160008a059c442abf12f0802106018883114a521004510842abf20845e018c8320c2460c0418041185c840100311062194832008a210842008403045632b464191c32159f8c8563e41906450ca3295e52956f908557e33ab1f2aff086817c20184264a55be01848121c0020481285c88642abf08c4308ca00802943cf6677caa7c8afc167ca8fc30c01084210841907412fbe02a7f0114f8b821a553e2008a9fc210880138022004e200042108c266647f3457fd99df97ff227f057f0d52086228c24210854be1232152f8821004201802438404004365323f99c9feccefcbff912f82af86ca404cef8865284a3090001008570839441000000044a71f100a0100a53880522842d47f303e2188421fff08f51f804608000000460800230400008c1004001ddf08aac94e3e208401080a021821000800d9084210842208c14d7e0e82677c0543e029df223f21df163100022a1f08001384013800208060100021130cc8fd35fd15fd15fccefcbff94df910f886800002004a000000086202800114105080a214ffa853443214ff84220046508487004019a2a7ffa6bf9c9feccefcbff94cf90ff87ba5290333be0194a5094a520485704210f94ef82607c620000029bf114cf8410fc0202008a77c411084112c0330460000800002001df10422a700c6300c8010ca6fc8320ca5fc630e54df885303e10032c0529403299f200451bca4294a52be52881a67c43981f08400de10c0210ac212842108421014bf84202bc21014a57c5452fe10840ec5295f0882038c0120424c01084206a00000002308421103f80e40002118021084411e149fcc0f8c9323e4efe225df1082413e20610240146310c2311480205800908e107b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_816 : wideChunk book at5 at6 0 816 48 0x42708421084ba7c0109c2109c21380c008441084402e7f00460dcbf99c9feccefcbff970f83af86884b97c2108400c82d97c141fe02e3f016ff839fd57f8adb87c40000b7fc0010000100401041c7c3f601073d2ddf2cdf97ff251f06ff0d7084b77c21084e0084210840108020007a831668afe8afe677e5ffc97fc1afc39414d7f393fd2dbf2d5f97ff24df0d740528065b7e5200a579485294a57ca52956f892b6fc430842118318999c9f989f99df97ff24bf067f0d90b67e607c84210b9a7bf9a5f2ccef965ffca493e5065f16b2d9f084210842006414cbe0a0ff016bf8091fc187f82b294540be528c60c6817c7323e5296af8cb4fc2a5294242d5f008a52b8a1294a308421cad5f00c030027c8518cb4fc8329565294a5a03f295c1ded3f0906108460c72d1f10c6086cffa05f14c8f9692fcaffcb27c3459fe00800a00000004149fe00040010c2000001084b1fc22eb20cb37c0511080d6cdf0800002800000005000000000084220688133be31827a0180000014100001084814e7dfca520c125212677c83294a5294a597e4214a52c03ec2965f806502820200a52102ce32908320c8593e4190641946529680fdc42121013f64f84b1fe817c0108423c610846308414e308c640086318c858be1080a3198000f7084210842108402050ef83a02b9f04bef80b0fc917c677c5dc40008b0fc0158021004e00084348022180001098866c7e877e8afe8afcadfe6b7e5ffc90fc436000c018049000000084200c0611922288021ac4cc200060008c0000021004008430e318c8583e1080430806420ff280a31980011700a877e727fa57fe56bf2ffe46fe1c288000104200001088200853a5284affc02294a52b825094a5184210f95ff80740be01801bd00400080201040000c0110424106ca800051002500000004310000114105100a03142215ef8b590802288010ca2294841108429ff0e18c6308c6308803215ef8c642046b014a308d62520022190af7c2110c2329021010e02288020080609f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_864 : wideChunk book at5 at6 0 864 48 0x66727fb33be617e4f7e15fe16b9ece7f984f93cf856f986f85b985f984f8002a6df08421004200d100030004600000008000842bc2108021119f0842200421080010043ac40008bf800250421004010af0884008441597ff844008845bbe009c011080204c0f904250863c110022a05f100411d02f840138022002607c0212842aa088011502f88020d40fd02f840138800981fa05f1094216d323f9a2bfa2bf9adf97ff277f0abf0eb001080210840101c0008021633393f313f33be60fe4ebe153e1961307f00040100200002100421006bcd15fd15fccef982f939f852f86584060be0018200042100800008010075991fcd83fccefcbff981f938f851f875842607e1084270804108021080400075cd15fd15fccefcbff980f850f865c07c40000001000200042008213fe1ce647c59b07f2fff9adf97ff26ff09df0f5084bffc21084e1004210042108020007a804118422c8ba299df117ef9698fc4133e21f117ef89200000010962300003884250042100e358054420040110025080011004a014021083ac22080e0000400800100c01080010df080400182008061000000080000437c22004000040700049084000002000c200044212f09c21084215802139c2109c4a08427084e0004271006116b046108b22e8a677c45f7e4d7e353e2093f113c00000622fbf1000700007100e230000388420084201c6017b02410422c8a9efc5753e2989f269f1a7f1048f89ab67c2410422c8a9efc533be22f9f267f1a5f1047f8a5e000003117cf88003800038807118c0016bf884201c42100e3780695ebf303e00e6697e677e5ffc997cbdfc237c46defe011820000bcfc0200013a3e011822008c20084138422fc62c017afe69efe9efe677e5ffc98fc227c3ecbd7c2108000c82effc12fbe0971f0179f843fd57f8a8991f2668afe8afe677e5ffc987c217c3d599c9fe968fcbff92ef841f85c842db0fcc0fcd2f966bfcb2ffe525bf2d7bf891820cf4b3fe6b7cbc7c967c207c33400084bc7c0030021380210084200001080210098b97f3393fd99df2eff257f07df0d1080bbfc00304002e3f08420100000082010b133d99df97ff2edf255f07bf0c3084bb7c21084e00802108021008000eb08b67c420172f8043c8fa399df2ebf2e9f1929f8c1e7c59c25d7e008020016bf800012820080200171f802100412f3e308c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_912 : wideChunk book at5 at6 0 912 48 0x81210011884118c42204241808110064788454d7f303e324c8f936f888c7c4208fff87cc6308c21100431846b19083fc21280a319845677f303e32086306f9df8024010200836c220844000c611042200061088000075a4290409dff2080529444780a5115e0294a5294a27e108491084018c62180462042e42108ce7ccdfc421ceef88621084200fff8446e73e118c211ddf0cc0f90020b788666fe318c2308d6110f6f844108021f21884210c43108811886212821861886910c437884228c4310a80fc21c608c211645d14cef88cd7ca4fc72fc4197e226948099df10ca1294a5200a2004857083e4200a51844308c45211202002423841da800000040094f0000d0180218800008a202c40110ccfc5a568464333f28c210046308442004400ef40000002004a7800d0180218800008a202c40110cc7c57c8060086200000010005a8001204010142208cc6663e1230202882218062104021843b4c8fe68affb33bf2ffe51be18fe1aa991fcce4ff6677e5ffca2fc317c3665ff303e2991f108411fff0af084627e617e310869108c17c432eff0000211b10840088415981f844000845dbe01006210c1303e41094217b0c21cf6677cc7fca27ccbfc2f7c35c0cc8f8f3d99df32df325f285f0bbf0ef96f80200000d0000230400000200536f80440802032bf08ba8421084210840108c167fe0e82677c0653e0323f283f1c1f181004653e20884210440198221800020460100064fe230422e210840108422f9f10843480422ebf0080627e64be3008c8fc1407f313e21190f888264be00800001c000082000001108020040b2044ac40008c8fc20004e11044000820008022fe210c0010856c2008c87c4115bbf8842788220044b10c000102200800979f18701c0018040080e0000420842008437c07000001004112c42188431882108020000424a12c4231ff10c42588660feb1896350865e3e5d3e31161f8c4553e22a1f31df31bf50cc67c64a631df1004210c0238802380421867c6fc0100006000000082000005cfe008c02008411410cc67c4300cc5fc0008c42100670086210842315f18457dcbe0991f0e7b33be627e4ffe623e16fe20b189f800000006008002e3f0000610822188c101c504623f323e4301f1170f88400b5f0d788f80460800000002304002dff008c1002857c0230802104e10b3f1b3323f99c9feccef987f93ef858f86ac3fc00a6df00800118000000200421cf0df981f080210037 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_960 : wideChunk book at5 at6 0 960 48 0xd3fc02004610598c611046110003184647844000c2110000113a6fcc0f8e607c4210423e9be1184231840108408697f303e32084210418408c0518c4208c422046008801191221010a11802410825288a911421180a11006578847c2046008c4208c6211021180811006448842c2102300462104631088108c0020440004644884ce11902320481004d27c83108030cf846408c81204600884200c2be308ca11086108c0110843088030d7081200a308c4208c6211021180811006448847e318c220904110003184444842200061088000098c61184a20880018c222242110003084400004742321a4f8812e8be11080ee51089afc3303e420c4673e16a100c21101fc2118cd07c2119041099ef9044ffe109a3f80410880333bf337f1a1a3f800118420b345f1080c4268be0004201042110401080210802018849f7c23031080202000092044687f303e318c4418841561084200842104c8f84340be104eff87784610080050481004000042b461184406a540f8e627c60b61343f08810687f303e31882128842105084d0fc000840208422080210042100061fe942301a0f99ff92627c45094a22a445084a30142200caf10bf84d07c000804108422080210802108003109099ff804108422080210800108020187a902300c231884508c621102108c040880323c425e10842108420991f0843303e10041323e206308c220358c81088630888b088030844000421c33df9dff10c001001e67be01042118418c1108410886110002180014b18c22088032042200c2110001086b906411083208a3194a421084210841879842588821ac43488422086b10c4318c47189a420ff2106311c634110822104611004019c00005c9503e3989f182d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_1008 : wideChunk book at5 at6 0 1008 48 0x2981f08021002ba647c82100397c1b461186607c8018c80fa00210042108020380010042c4c8fe6c1fe677e5ffcd97e667c38fc3acd97c21080201042009c20000019a647f3457f457f33bf2ffe4dbe14fe1d6167b33be6c7f333e687e1c3e186001b1f8400084200002138802080e10044242cd3dfccef9b0fcccf9a0f86ff86c8006c3e100021080000040708802080e1004424e103334bf33bf2fff6d3e67fe1bbe1c799a5f99df9c7f9d9f35ff0dbf0cdaff80460800200002304020084010827086cf896859eccefcbff9aefcccf86bf8618426bbe108421004210000138021000001090842100b97c03c8fa399df35bf359f1cccf8c357c51c26b7e00802101c001282008001000b8fc0108020979f1845ec2708421084d67c0109c2108427018213842110421100b9fc0119766727fb33bf2ffe463e0ffe17290133be219425294a401401215c20e543bfd355f97df357f999f33df0cbabf8420004410036c63004801046008c640082208d600875c621842010c201900028c46080010e1210032006200c4521000010c420882207e90032006200c452100021064310822079808400c0310c2400084190c22106b0e9aafd02f8e817c4210823eabe108c6000460db00460190021884118c246008c032004310823188e14a400c80188601886120002212907c440f52006400c4018861200042520f8881c22192907c2310c231102100401860c841106411463194842108176109622086b10d22108821ac4310c6311c62310a7fc8420de318d0a9affb33be6a7e6a3f333e69fe1b353f0842000800c6400c0400c42200621148001044211e1e751f981f1cc0f88421047d47c2018c2008c1b51942208480004a000cc12800330421db20c84108d3fcd37c2051cc0f8843102c83981f10c4205920c822106411463294842106319c37e9ff303e320800103c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_1056 : wideChunk book at5 at6 0 1056 48 0xc4000462084000840109110d400882008402000422fdf10460108c2113104000000048c41084211056c21008001014010841004215e1100210844000402008d8fcbefc2204c0f8c4230852442004210880200802361f2f9f1881407e3109e213f802210861108441804008c69106688010844008040108030084610658801084220000200840981f0084610758dffe6f7c0110840ee1033d99df37ff37df999f0f5f0cd37ff084210002138001000c10042058c3fd99a5f99df97ff37bfa4df0f1f0cfbef9bdf88421032df7c0100041080220802100401186ddefc220842100420004030a90002008021080010004a0842000406afe587e004eff8859e30882108003111e108003088000843ac420040210420104000802000432e30882100063110de7c21080030880008442c3379f10421004201100100423106c8000000000000600020004c1000d57cae7c140be21040c1711880310803108021d02fd02f8062007688602080210c02184822108a10882687988602080210042184822108a10883377f20898866efe2084020882120c2708021ae4180801086210c2401084228621106f0fd0c8018c0210c241bc8321084a41f0e367b33be6ebf333e697e1dfe17318063184420884220c020046348838480180850840310803108600088220d21fa1004010a5180621006210c00110441a4404c8fe6c27fb33bf2ffe693e1dbe1ab67f10481080164d97cd77c5303e400c6409f02647c19eccef9b9f9b7fcccf875f87684dcfc01080e01042108014dbe108421000623ecfffb33be6e3e6dbf333e68fe19771f00c6100460c761f21adf989f88dbfcdb7c5313e336bf105b7f802008000104200800608000081630886db7c21000000031dafc2208c6100400ee00042210400a6210422104210084109acf9abf8c43018dfa826a7e001b4f8bfda7c01004420001b42067b33be6cff49be68be1cfe19b67f000010004000407004071004101c20088b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_1104 : wideChunk book at5 at6 0 1104 41 0x2110c0108422000210080011baf99af8440981f1884610b38801084220000200840981f0084610758840084211000200840981f008461075991fcf6e67e71fce37e667c40fc3546bfe21188fd01fcfcfcdef8c01ffe1da108401084210ac20084210842110021e7080000406e3e653e09bdf10407006f842313f981f00e607c236dff303e210816c000042108400080000800011806dbe647e004def8854c02004210802000420080022fe200000088223bc000002036bf321f14c0f8820386b80420842108021000c1004216f8df1046300c16601cc0f81c8e2fcc6fc4318319c5f840108400084003084108021ae00802108430080200046d3e633e210a607c6246110021084200042000400317f0800008842266cfe2981f10c60d773f09c4f88411187f88266e7e1387f2082330ff088415b0083303e2004186dff37be210816c01846300412c2991fcf6677e5ffce27e937c3f7c38c2713e0084070082108400a6df084200040c1894842102647c03c8fa399df387fb0df1d26f8c3efc4f4270fe00802101c0012821080200536f802100413f7e308b8c6320c61190220cc0f80210003142108021119f0842200421080010043ac000c001280000002000210af100210842000420080022fe1000011043fc434804300420100020881303e0108c20ffc2fcc0f80421032840067b33be70be707f333e1f3e1ae70be10842008021000060802102c21d6167b35ff2ffe703f49be1efe18783f381f1082210379c1f802038402084200840100461ae703e0080e1008210802100020186b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 1145 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_48)) (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_144))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_192) (wideChunkSafe sound6 g5_240)) (appendSafe (wideChunkSafe sound6 g5_288) (wideChunkSafe sound6 g5_336)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_384) (wideChunkSafe sound6 g5_432)) (appendSafe (wideChunkSafe sound6 g5_480) (wideChunkSafe sound6 g5_528))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_576) (wideChunkSafe sound6 g5_624)) (appendSafe (wideChunkSafe sound6 g5_672) (wideChunkSafe sound6 g5_720))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_768) (wideChunkSafe sound6 g5_816)) (appendSafe (wideChunkSafe sound6 g5_864) (wideChunkSafe sound6 g5_912))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_960) (wideChunkSafe sound6 g5_1008)) (appendSafe (wideChunkSafe sound6 g5_1056) (wideChunkSafe sound6 g5_1104)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1145
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 48 0x201ffd0544cb1415059b9f41765df8b31ffbda0bc46d1744d174211745ee8ba26841631077f255040f83ff83ef88937be52148242020007e913010a0f7e52208020480210a80006529410fc62188a5211431e44c04283cf9480008a402024000a528c43114a4270545214802b42461485011442100568483203af94610802318422100401b7085200ad092022cc8501144214802b4241901cfc21004a30844200803820187d05448b1415054166e7f65dcb4f9663fd1bded05e22e89211745d08bdd0841631077f45d13275205ff9364d9cf5fcdb2d3ed94b4ffa9e7e6d94a60fe729de6d977f96ffbc879e35146a234647448f18ec3075f24460e7e488dc46465dfc6e2446e202ef9064190651946f2948426f088214858de8e7ca4282df9485691c52162403df41112259082c48047e5895a5896258c4b12c5b2efe5238f837f836f835fc5d1b25fb25f8b819fc167c13fc12fc11fdd357e083e077e067e05ff602bf9abf027f8c4ac52141a7c0890485067f420610802421484065f094e4258a429080c7e10884010080c21400c3e0bfe105df05bf059f057f055f053f2069a7ce1230147e6f7e6afc8501148420208be7081ff81174be1029f025fe04221004036790a40224121413fc641824f850709403681cf94137c24204b0088a129ca5894a52962200804a210056846404bf4102580487115e44106093e10806118c2121c444880200eb8904a421411fc117d0412ca3204859f5f2042529410fc63014a52114310e9842167afc232020fa085204b0091822bc807fe5096012140118c211080220f184015a020c807be5214842c0a440c012042310c80210401100c19948888372d3e12a00efc0e7ca06fe8035f0840818508404283891c0a0e82c5052a0b11004024b083015a11900cfc84031f20c21004b2f3e121c858910308c61230222080200f6dcb4f84a42a00bfc212816f89029a0680850540c0829504e0c432f18d52f7f377e3810a4190641bec057e338d84029f20c8320e6e7c9019c96920684110421084a6111ba79f095004fe42012f842029025aa0961166440515421080844200903c61005680832011f9080190642c4842d4a402101200842108403066400010f800600062100000000200022000022a100ff8849108831886210842108421086218842000544210802021f10c07fc0210841089401982210400008441846b08960198225884108021080249b18c6401df18c9357e3111221a48318c6210c06fc82108057c6010c631c54abe4216907c842c4832b8647148421083190067c831927e7c822006321183d3be2a55f20405fc43090137be118c621840111d24461244210c4310d2e118491c4461b8491a44910806fc6e10dc21892310c431188027e21886326ba46e25c692446e244692386e18c067c9119223244641b88320c8320cb3a3e320c85211c420d2926b0c4301bf190067c421a405fc649abf191811846b1884108960198211004023e10802118064921092230922188621a5c23092210c4310c43888c370923488c91886a10c524cb7f9003fc4310c69275a46e18c8320c8320c971a4911b8911a48e1b88323c6468c837168c7c64190a4210834a48dc22085214858dca02be52148579004fca4411082bc801fe5258b12b5e5296258ba85496258c496d7c53f3e39bdf284642802023e2088010ff08832009f90b3a3e3110a2290258044c00cc1230047ca5096010048c08c03084010900423b08832007f90b463e311021004a229025a8c4a00cc32302080c08244210042401081e318c8c190037c602284348c9357e320c631808a110021004f8000fc4310ecbf208af191c42ce6f90a429084208af18c92f7e410c800fe2001f2108218c79401be017e410c000be208c439bdf08c03084024a11042bc85710c5216372804f95e42a889290a44126851268214962c4af2962f2c632dfe5715258bb05794aa4003fa2c543cae415059b9f4176597bfdbcb2f7fb2a0a8da2e8b2228422e8bde61fd11445094391142268416312cf3e00fe00be21d21f842008d000844108061009284410a42c6f30be5216372801f9485691c52148822244b2105258b12b4a58952589098001f415132c5054166e7d05d977e2cc7fef682a368ba2684211745ee843d082c6242e003f001f108937be108022400200073 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 48 0x421084210842b12421084210897508421084e001c2b08821088026306ecf10842114437d86f12842989221904a8084340c4a1bc521886f135e20fe3283df8de5103f24f8e5efc6e190a498df1bc83b0c64d9064192c3f10641d8961cec20be819104b20407c6f78def258962830842108621bc4a7883f8df6105f12842989221906b12866128421a06b128661287011c6d11cb01346d2821f95e84521440fca8101f2208220c240104409004288af084010960411c03694b10944d00cc52394ae0000000040094f0340a029a1ffe0509e3700000086254000114405880c111c412989e27cc3f7c4f1d8911bec21084320de278c4210d03128621bc4313ca268ca25288642108421886f129e1ffe37d83f7c4a108421907013132d7e36d6826084340de250de250cb11c04d1b44d2c04d1b4b12ef20024054a5bfd0014bc00003e7c006803cfe41d7e20e1f100123090153e20544090a68889e0ab65dfc4803bf2c30841efe214c41e3fe0e9f186ff8c4310bc91ec29fc6218bc397bf10c5e1cbdfeee3b0a5a7e7307e3b0a5a7fc1f7fb10f62948c9c213c40107cf8861efe010841dbe20844c00cc110861000021077fa02358000107af94201340330020001cf95c842108020f3f10c3c7c0210841dfe29bdf2046b0898019822608421076f8861bbe11ac229006608a87fc414be1000011f020088e10000dfcdf42108421887313661d7e39cbdf874f89a210839fc41cbe1c7e3589a330adf7c4298d0147e358a4330a439db8238e623ce62fd1514872401af9c481c3e1bfe81102100441bbe1084802079a02800000c40094f02941b7e050000018431004f028123090202c490088067e3ee7bc367c4f1084248c8310c437da61fc4f1d84f17923d8c4310c4f189e510ca252884421084248c437894f0dbf1bec1b3e250842124641ac4a1984a14c4340d6250cc250e023be5cfc6d74bcf88e5809a36940c7cc6c21084244c439895396ff1ce5efc4210a6f7e607c6f106bfcc357c62109119abf18a4310d1357e378a4d977f2bf084210041afe21d04f804210a6f7c811ac22600660898210843981f08d611480330453d3f303e10000108021002607cbdc2108421887313661abe39cbdfdaaf89a2108537bf303e3589a330a7a7c421a26afc6b148661487311c7311d151487244d5f9908461a8027286a1084212a105021402a905415052a2bb7ca01864f900228de5214a521904846e8c7c440c7f41505289058a04a40de82590542108421084210840e6d3f2a2c5522bdfca82a0a8aedfa31f0cff515c80cdf0c5f0b7f2cfaf858fa0a88a1487a02b7ec057e80a9f4223357e84049fa1084013f9b5ca187fb46d081ed17d8dfb25b6598ff26f68def7bdef7bdef7bded080d1f1e137fef447737fe183e16be89b1f9bffda3737ffbbedfbbedfbb6e8c7f614ffbdde81ff7bdef7bdee8c7f7bded1313f5dbe612033fe6ffc880842000e7d7d0140101d737e6ffc440cbf9f5f08401120200800053e1e00247c5659f7f0c9f0c7f0c5f9bff0c3f0c1f979f14fafbc2ffc2f7c2efc2e7e6f7c21004484057f8428b6df0225e7c21e002afc21004345be0025f3776fe16be218405110200106167e1005004086b1f9bff21101080240aff08c030d11bb27f08ca54056f84231855f902128083292c842102b21054054fa3614fe51852fa028fc21004620a008093810047522028020280207c50140500002004a781405000000862501605365bfc0a2440a129e000902502aa977f1280c1288047e50a789e21084320c4a1884f9cc3f89e5b89e3b09e210f637a86278c4d189e5134651295313e486109e2108a21bec3789421084320c437894210d0292c621bc4d1941e7c6f2850f903c63190a419064b0de31936480de41d896190762587340c88259013fe37bc6f792c4b111845214287ca809ff208810802240c24020a2284a10960412803914b10944d00cc52114a684efb54f9e9f7a9b2d3ed54cbfbe5efdea99bf96ff969f57ac9fdea7b663fda422d6b99bf9d3fac18bb416b604dfb16a097f62e5302bfaae4127e33677c2008026fc203840c000267c13ebe300940080e1000012be1054210814f800123e000424971cf4f8443097f081811b0032008202c21095f20c82084231806318c6e46ec9fc282a024fc03084247c6105503b10042580109435410082a08822076c22085214858dca11fe52148579022fca4411082bd010fe5258a52bcb12c620efe41a3fc53f3e11bf37be508c85004227c410be10041f8a384419022fc859d1f18885114812c022600660918113e5284b008024604601842008480211d8482a021fd1ba31f288810be108025115012d50250066412c8404b0401058842008500411d84290a42b6f307e45148523a20efe5083f290a7230a429148220e4b2105270b029caf295ed2bcad279088214858de8e7ca42c6e5081f290ad238a4283df91c822244b2105079f258b12b4b12c4b1792e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 48 0x2789e2989e397bf13c7613c4210864188623884340c4330862188ef973f28865a77f12944764054b4fcddf80e06cb4f80009081210212185f01c070005b7c00151ef8800380e25a2a47c460301200a681014202005e69525355153e5bfe61fda2d7ed53c4afdea92a61a3ef54cdfbdaf883bf8e7a6278a6278ec49d1f1d84f1085a7c5310ec4189e37d8421cdff8c4310c4f8c4313ca21967afc4a513d9e278842cfe210e6ffc62188627c5e13c72f7fba31f1d84f1784397bfd8c4f1fac310c52d3fe187fd887ba79f14a430be60e62cbf37da747ecfb3fcf97bfa31fb3ede187fb3ef3b5df2dff2dfe3669525355153458fdaa7d71fbd5254ebb7df2185f7b65bfdf1b25f1a50842108621bc4a78bbf8df6183f12842989221906b12866128421a06b128661287011c6d11cb01346d2834f95ed000006814d177f000a0136609480600882000024080c0340a50bff89e417bf13c0c54cdf88022833f949bde1244328c4310843d8c4310a627bc5f7c7628bcf8ec26bc5d7c76135e303e310c5340868135a4de1084210c43488c917ff1a5c2fbe23092210a6318d6230cc230843608e3508e340d6230cc23118250d44065f2bd088320bdf90a2f3e311108190210044828c49096031280368c962846018420084802112a02942efe0000020094f175f02c0703000900c010c4a02c070281001c900284a30002409405894060944063f2c13802c0803008421084020014002800034000004000858fc0000acf82607c6200000123f1064f84177ca3c210862e7e210abf8a6f7c821bc025086f00942108487c401484398031fc401004010023fc0205bf27f71f028006800000b7f8042c7fc00b0f8aef8aaf814297f357e28bee13c0a04a40048424fe23fe2980001066f862f880137e2008207c167cddc27884f10853108421886010b1f885413e29b1f20c4019822388429bff100223cdff800216df0044704fbf80058b18a9f8e90fca32584378c9610de418c6311df1887e1925efc430c3f1886218c4310e6c7c4307ff1085afcaa42bfe2b7e2a3e27cd8fd03fcdffc47613c7613c5ef085e1cdff88df8c5e1885a7c421cdff860f8c4310b3f8c4310b2fcfcf887363e2989f163f3970842008587c4315ff00a4f89ff846b08b8019822a1ff1084233e108a6e7c033042ffc2000050fc2000020002bf96a8421084010aef8862b7e01084248842988bf84223006608842105ef84000047c088e01cbcf84479bdf2846b009a01980268400055f35109221084310e9cfc42b3e2afe2abe3a09f153f151f14bcf892210839fc624be91ac5373e99b9f199d4150ff88430cbf0bbf1ac5c1984133e293e29ff11ac5373e3308537c237f82a2df1cbcf83ef829fa82852fe6c7c527e607c21004457c41005cf8820a3e1000028fe30e8bf37fe287e283e11044ffe607c21004201158000014068145009b3018005184dfc44113f124000f9f001a013df105bf880c13c02796227820d139f11413fcb1c9109e9135f194447c6248c53107bf8853109df8c2d7c621886298c531d9171d8531d85340868135a50a10842100427be2189df804278842109e21fe1089a0198221077f8a6f7c811ac0250066009421059f8402680660042238072f3e1080009be6f765307e06000a100406344e7c0001e52e7e06000a1104a0280702801ebe012040601b0979f01c502c44a309a0694102ed40501400000a0100253c120284f0280090146137f10c40000c22880b101422025f90abc278ec278ec27885e13d226be320c43108491a0621886e10c4f2886512943ce12442108621a446489bf8d2e135f1184910e023a7436ba5e7c47109e318d6230cc230ca3588c3309a460943510127cbc42108422886f129f2dfe37d842108969abf188429bdf9f5f1bc4267ef131f1894310cb357e3789ad977f29f08421004267e21d18f804210a7d7c21004429bdf4046b0094019802508439f5f08d60134033004d0840108013ebe5c21084210c437894f131f1bed4a7e25084210c9357e3589833098214defcfaf8d6250cc250e0238da23960268da59abf2f5858009c616042108421190035006a18c8320c83192b8fc60190021891f906410c81c110859d1f110a2216231288378c8e121f290a4190641906421084210839b70d4312ff1896f8c8320c95c7f3a3e253f21b8911a88f1b8824fe23fe4113f192d357e41870f8e607c2c7c83097f21084041f32d95032a2e41bca4b10b1214477d054148521485214a5294a52948412bf1cb37ffe244b723cb723cb624e8f966ffc46fca223e42cc7fd03f9485206ff926c7e6ffca42cdff94a52ce8f94a5292627eb8fcc7c129f9bff204200a2607c6118061aa4ff37fe22092fcc0f8420088210050108022369f7f123f121f11ff9bff11df11bf979f14c0fcc467c45fd222bf37bf357e1080281082111c039842bfc3c004af84200868b7c007fe6a611485113f2a0447c8210921088e01c82210ff090040844700da121425014250148242108422886fb084210c83a894210d03788437c6250de268c43796232c44a50f8c63190a37a88318c9b20c961885f9064192c39907640c9645c881bde37beb17c7f42100421be21885f804210402380260084213e2190235804a00cc01304808d600004d08401080082774050140000002004a781a0501a0512205094f00240300431280a00045101620304403df23b4c4f14c4f2dc4f1d84f10bc2488641bd4313c421a06250c43788627944d1944a5106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 48 0x2108400c0429485210b1011432b804310a8180621108018843000822088348f382a0a545c4579111115282ec8220c650144418c82114a5289a3290a250c8420f9a51104541488208831902220c642a042294a3b3e32946f29623291c51a4a470f9d94652102540ca4223631a1084503fa06442096422e5190a823905894a52a103ee114851d9f2a281fc88208830900411024010a210420084b0088e01b425804a25006629178411114010046c75fca3a7e81cff0144340c081211640008122682c4484a0b12a0b11204820cff939eafa2787f639be240c9b20b63dee63ff6216f63dcbdfed171eddb45d1b45d1b45f621eca2195082710ebf8eaf882018e8f902018001080211882e9fcf0f8e8fcdef926f7c610802212063084011842108021000633e10c482a073fd1b1cdf28e5f8e4f9471fc61080281206345828020420a381005150a2a115403905150918812803520962fd08320060214841c5f20c03108858808a291030204218084110441cc6dd28e1f948220c6545c45795172a0bb20b63188a52944329043210835a10862290a38be540e1f908220c612008811063090041082114003684258045000da12c0248144d00d45258ac480a44802978000000d00e0fcdefcc0f8800009139abf102a2981b21005344e3413c156cbbf891357e51a1084010e0f887413e0108429bdf2046b08980198226085303e108a401983303e10000108021002607ca4631d86a40c8320c9698ff1a86e20dff90641906488d4478ec8421e820e64210962071e48966ffca4290a4290b723cb723cb624c7fef7bb6ca42eca529663fca529496b10adffcdff8882981f084011040108021ce110828c48d90837bf3ebe5188a441628258a82590844d5fa108b2108420681cc806f7e6c7ca49bdf9bdf184010802118061fa1092230a62188621ce5efc46124421bbf188621891111873750491a4524cbafa2c21cec218a480d1f40c43195fd2370c6373e4190641907bb8d2497bf8e06e2446923872f7fb98ff1925efe63fc641907ba31fd9064d908420e732d98c431bbf1906e7c421a4636fe36be320420088630846b011411844010d9f842008420091a8482a0347d1ba31f2888367e108025104b5409401c904b20a80a008084010a008209084200602148400c4220c85890858808a195c02188500c422209100084209442543f904620d24c2944418c8545ca545c4579111115282888319405108a5288652144a19084989f1fd4a2208a82904418ca411063404422946528de52c465258a34948e1ab9484414652102540c68421081910825908b94642a08e41625294a840dec63b4bdfa0a4192c38112338c641b1f20c8c1bc86198832547324866b4bafa068a8e68322446309b4fbf8d8f84235ff3ebe39f5f1102220421108225a1104290b1b9624715c44946b7ca4290b357e4715c44a0882591357e4b22c8994a58c4b12c494540f8d6f8d5f84337be49bdf1882310c2110848ca669725d896df7246a7c69fc687d2e4b9233ff3b265d7ec98be20eff1761c3db18dc02282218d4f8c630840110884090e21a48320869084a2184e1100401dd8c602282218d3f8c697c68fc6121c2358c9357e32006618c6121c20198221042107e2184e11004027b90602b42320d0f8c63094e100da320c231844b09442090e31bc8320c6f204e110040223064700ad08c833fe320c96084031846308502090e31bc8320c71204e1100401f33c4213c42189e3129e32fe37da61fc4710a624886418983308e210d0310cc250c43688ef973f2886628cef898c2d309e29884278c4f1894f18ff1bed30fe23884210c8310cc23884340c4a198521c043308e510cc519bf1318553aa5cfc0a0340a0340a13c0a129e32fe0501470000c000803894f001a030043100001144058802203af94bea973f0280a0280d028530284a78c7f81400400a3800039007129e00000218800008a2040401101cfca34c5cfe6fb4e8fd9f67f9f2f7f463f67dbd69da730ff79daef96ff96ff1c74a000002004a781a0001421897f89e00340333e06814278dc27814000834fc40588022038f92a90140681448814253c65fc0a5000a000805094f001a0300431000011440588022037f915a9000800a5e0000d00cafc864fc001096f880000915efe2782a09024a975f14d1613c1554cdf88024036f955a50c8f81405365bfc0a22a32dfe05094f18ff00140548005100a129e00000218800008a2040401101afca7422085211512c6e516ff290a42bc831be5220889a11340c5f9496294af2c4af2c620efe46a989e2989e3b09e3b09e214c4910c8310cc2108681886290c4313ca21967afc4a5107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_192 : wideChunk book at4 at5 0 192 48 0x1384e109c27384270844109c270914f84e2227f01827084e7084e0004200042000d8f84df8493c57e1000010114f840708000000003040708027004e00182100000000001aff099f1067d7c42080e4fb1cf5f8462008644fe10884010421105620ac0158c02100639f5f9f5f0086200fb84e15ac210842b09c6109c213842738041085613af4010421584e0111810184a201384e1384273842108821384e139e62fc2711d3a09c21084e139c0008400084001ac24429442188a921488fca8b8504110630802220c602084009605100660960410066291c10917a828843115242d68f9517088831802220c640204208025100660960410066291c1090d9204290a4015a0228454808621488fc840848018027214a300c4200c42180022088349159204210a4016402284598086216b47c812042400c01390a01884018845000441106922108400c042948018844494a44be5200ad191c22a444494801884300044110691f304290858808a2162021885223f2108400c04310a5180621006210c00110441a47fc4200302365981f4110f80a2101021226542104b0112412c24244499504b00024090399188421ff210b1210b1011442c404310b5a3e42208400c04310a0188401884500044110692310882148521a258dca41be5215a421df290a441112210dfa128292c5895ad294b12ba342bcb12a4b12830882148589145710c58dca417e5215a4715244948822244b2128994962b5a5295e5895258bb04c210c4521483fca8a07f2208220c610802220c612008210420084b008a001b4258048c289401a8a4713fa521483fca0180a8420602084020844290842fe02b484b08a911084fca4258001144518d4f929dec8228c6228c68294857c48994b31fe343865211f414b357e8294867c424204341043214a49e11064217f214857c644086308401208410802218c2300c246044c00d412302401084421886427e32108f884318c630840110ca21912309182118035086918440110210042100490c21083fc00100859abf184281806211061204240c00160c2c010c4000621106001084128847104620d252a1084210908500040afff205f981f1cc0f8842109b9b1f203f9bdf24def8ca42906840c057c02a87f18043161303e42906f8060afff9b1f209f207f201f20fbfcdefcd5f8f9f91c3dff37bf357e2224a4421001e5f10878fc787d001bff1086f7c6efc6c7c001001f886b7c634fe833fff487e5a43f220a82937b24d8f886003e410c8417e2b66c7e97fc7f7cb363f3c3f40ff37fe58cd8fcf0fd03f8cae41505def629bff18e6c7c77ff7363e29bff18e6c7c6e7e6c7c429b1f9f9f10e6c7c82192627ebffcfe413f363e3ebe21842008c2018c210042310703fd2ff9103bbe100dbf88210066f7cb37be50940508401080034be372085503e40be407e403f363e3ffe3fbf2f3e41cbf108640848c015a1108641b5f0f0035fe293e210fdf95c19b9f00fcf847c088e01cbcf8447091945be01abf20d1fa0ffbfcd8f8faf8c210046100c4108021187df9fcdff8a1f8f8f844114c0f842008401fe1eff9b1f981f0840110402084200007b7c4460290a0280a81906d010442b883afe51ebf0104320002115e52c445494b1294b11144520d0f92c8524c4519511220757d03d3e228c821090345908b8d0e422e84210810d0510ca52909f5f8f4f9443080747e6f7c937be30900428ca0080210042000c6542108400c042a0842c4045148820da01884300c4218084110441a46aeca545c457a0a82eca4988831904418c45294a21948219084187a0514026cc00000444cd5f8800001a01e7f9bdf9f5f10182781ad1004f2be3413c0d1166afc95c210043cfe21d18f804214faf8420088537be408d61130033044a14faf840000420084009f5f25fb86a18ca320c8323a2590dc488d4478dc41e5f20c8919065194a41bc84211c3e23c4896e4796e4796c48966ffca42b885214882210521505294b1294a5239c3d7cbf37fe220a607c21004410802100738421063110a8214842c46471483c7e52166afc642ba607c6310c84210641a47b78fe6c7d049bdf9bdf080610802118061fa488c248842188621a5c230924888c34ba8248d2248843c3e4708697086218862188c412bf20c43193fd23716e3491d1c0dc488d2470dc318eff962323a2320c8320c8320c832ce8f94832148421069493586218f0f8c83bfe210d231ddf1926afc210046210c2111c035042200876fc21004210048d4220c8257e42ce8f8c44288258044700da123076fca4284200846018420084802104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_240 : wideChunk book at4 at5 0 240 48 0x4348c6e9e1f18c93a3e320c8318923269f1104318c63190631cdff88438a6ff9e1f267f10c210046100821981f0880211d8c4326df192747c43265f093810046b18c640846b0114108802981f084010840120b35f934f933f8864cbe108023184010082000849e0180600003008c9018060180000842600e0263f018531244901cc001842100e6973f4086f804010ca0c9124491084318c4648c42261f12472f7e370dc248dc24884918c6f10c49d885f88621888219046314084248802263f10c987c0210921008e00980210842484000084213e1080231846b008c019802304200945d00000300c0014026cc00900caa00c0518022080c0180600044101856ba8068920315a3b3e20fe012402295585e125f81244f488651886212449108651886244e3814c6e1246e14d13a07f105f10c49189021a04d6949c0028062004d980000180a01843154000014030862030ad687ff80408184f1bc49040d2e7e221318421244f1246418923108427892320c43122730fdf10e4218a63b12c37092370a6510ca26b4956318d6359e9318ca969f4bd26969f969f4cd2698bfa5c3efe5a7fd2d3f650f0d0080000000259f10000002b67c201d7f0f9f0000a000977c4310404bfe218820590984210844afe21084210ac57c421d5f0f7f1884278844b7e320c4310c8300a4300ac00115a0800068404bfe101c20002600040000421004e001821000000f5f0084208201201806018060000018046480c0300977c061cd5f8922480c0300c0259f018449be29892030002108071d3f0f3f00802197692248896fc492503f8dc3709237092248922257f1246497e397bf1b8491b84910863188624cf0f878f88621888219046318584210044bbe2192df8042108424842230066088420800010e8f877f8469080223cdef8c235804600cc011821004b54210802259f10c95fc02104228006608841000021076f842008c611ac023006600a61080248b18c691ac64cbafccaf98c4abe6251f7a4ca9266934c5f8e7f875fc9324d8784a494fd249ff6725c97f9d2f7ee4b9332be39be1d3fe97bf4bbd31fef74c7fa65d7e5d7c8ec210802255f10c94fc021082111803304421040000872fc39fc23e040111c71fc611ac023006600a61080255b11064251f21493fc631042008c6208c031c9f1c7f104200848c080246046b2094019882912384213c4010c421126f8c02108000080418869008927c60118401998c6497e410c6318862188a4191c21923f904399043b0c4268c4210d6c4310c937c6424bf10821004620880210c4108021080211ac425006610a43be10802249f10c91fc0210923084011084100002110611ac0230066008c208401084012258c63294e526983194a4a526d48d34a4d317e38be1b7ed799ee193297bdce725c9f265efdce4b92387e1b3f374dd38cdd14d2830200842188448be20180220042109221004348862108031658c90fc62488651104318c6e18c43238632386418c641085bc2188648be32121f884348c620840110ca21912309202118035086918440110210042100490c21084010c4210803108600004020c434804483e300a62001831b18c6218c6320862188a4191c21d5bf906418c4310842b6108401120f88756fe0108420844a00cc11086100002110611ac0230066008c2084010840124d806000c000003008c901806011ff80c39abf1244901806000061d20f88490000210807981f1c1f008021952842100447fe21d5bf80421084248422300660884100002084019bdf1846b008c01980230420093184210043008c21248f7c42191cf8862008c210843233f0084210c037fe39e1a463711df8c649d1f190641886918c6318c8c7c4410c63190737fe210e78f7c8efc430808bfc430840118c410cc0f8440109dc43239f192747c430840122df091810046b1844014c0f84200842008dd842100431088dfc02308421cc4310042108801084000c5963235f10d2318c92f7e320c8310c631944410c63110421670862191bf8c846be210c63184200886510c891848c089601a82348c220088108021080247211042cc85710c5216372919f95e42a889290a44226852268990a4b1625794af2c632dfe5795258be5bfca52b50463e8b150f2b90541505dee5eff6fdcbdfee5efca82a368ba2c88a108ba2f7987f459114250e45908420b189628cfc8c7c8bfc4322df084011840308441000424f00c022bf01873d7e24892030006018c001842100c0018001084039800108409f7f09df008030133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_288 : wideChunk book at4 at5 0 288 48 0x92fc09221784f4886418862124492be3813c6e1246e13c5310c8310c45790af8bef8862188a21944a5149d4318cd338c9a60c6975f54b7f9929499464a52698bf20ff177f6a4c970e9c631a65fd52dfe64a5263194671926d51464a5269abf175f6a5a970d9896fc492503f8dc370923709224a44248c63124624884318c431266c7c5cfc4310c4410c82318996300060006011920300c6975f018060280612449124060180001842124000084201e607c5c7c02008651b18c03190a87c6324d5f8c444886920c63188432abf208421106f8c0210c7663000031a5d7c060000610040398a8fc073680029ff00e7afc4201807300003084201800108409f7f16df00803016cc0300060000018046480977c061cd5f8922480c0318003084248000108403905f8b5f804010c97494e04229df11281fc6312469708494884248c631244218c62188c92a9f9b1f169f10c4311043208c628f2538108a6fc44a07f18c491a5c2125221092318c49188c92a9f1086318a6c7c59fc4310c454be410c82318a8fcb3c22a7f10922114cf8a97fca310c421084248842108022a5f111221885363e2cbe210c002374bfe411681fc64710b40fe4290a421082190821926c7c5363e41088318c75e018003000000c00297f0187357e248920300c6000c21080600042100e62a3fafff163f0080219348003145f93ff8800000060000610000080827c587c03dfe2104071a90934bff3c3e310c421084910849108421085363e2bfe314d8f8c62188001db0056108026080270056108040000c0000000280030800114bf80000000030800004040be2b3e0981f10820395e84210864b7e2108421244011843480421080200880fc55fc434804011a6f7c621a40230869008c03be01543f961c0000c0028062a1f008a5ff80300003180a018957e5d7c44dfe248000301403088f7c40229f207f15df201f155f00806295f9abf291f7892028df34b9f88037cff4212442108427884918860114bf8842108491002238842000453fe29b1fa09f180223cd8f8c6200cc013401000b2e318c6370c4348c8e10c6318c4310c63ffe2a7e32384310d23a43f20c8e10d232384349074bfe21805f8844bbe59a488424a44f12494fe657c73c3e31246229df109227892323bf1886229bfa5ff15bf1fdf151f10dc2188a67e97fe81fe97fec37092370a74abe21d2ff8a627ca5fd04452bf4bfe38fe20804293e10d02f8690fc140be1084000149f8c8a47e97fc6100fdf842008821a05f0880210947f8400080a37c0101c2000000980010000008401384200007e7c537c023502f8802300248318c6200c8517e310c9efc8318c621008210043efe3dfe0188032697fc8324e8f94852108418c4420c6224d8fcd8f88841886218c66517f4bfe420403ebe2084737be208c03084210044ee318c8324d5f8c891989357f40fe3190641936f9123310641906473e448cc41913fcdefcd5f8e6f7e6afe90fda41909357e4491467a0084210c4513e50be01089ffc42193df8c42108601f3f16d943f941f8864281f10c73c3e3192747c8320c6318c639bff10865d13e50fe3f7e310c9e7c210046308050fc210044100042cb18c621942f8c8507e21fbf18c84efe3091811ac045046b18c6108d60228211004287e11004108024f718c2019864281f27df18c84ebe3091611ac811ac6318423590210887c7c2108421090f9ffe787c7efc9f7c2208c201043303e1100423f18864f7e324e8f8864f3e4efe3213af84611ac630846b0114108802981f084010840122d8060180030003008c9018d401806300006884248004bbe030e6afc491240736815b3e0109e2480e3d7e27be0100432eb2538124494884298c631246248896fc492503f8dc37092370922b15f10c76189231247a7c4efc4310c4410c82318b7f39ce7973f98bf5b1ec39cf317e75b0ca39f44bfe79aa076b62273f01bf80001800000601192031a5d7c003180310800318033004900002108074480200864224a6657c424a44418c431092911122189231244218c621893bf086218882190463107c00000030060119203006600920000006884201c66689bf804010c4080863be4888910c49189221085318c6218889989af8862188641886220864118c3a700c000003008c90180601800008420009cfc061cd5f8922480c00187483e2100f3ebe3cfe01004327d24491244210c6310c491138f8924a07f1b86e1246e1244249281fc6310c499b1fa31f10c4311043208c62a3084910044e7e21938f80421242100442108490800010469080223cdef8c235804600cc0118210049dc22085224ae218a42c6e526bf2912551125790a44588851268214962c4af2b8a58c65bfcaf2a4b17cb7f94a56a09a7d05721e5722c541505dcc7f976f2cbdfeca82a368ba2c845908ba2f7987f459114250e44bdfa108416312c5084010860118424937f884326df10c4201844d7e0108421086300f2f8e2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_336 : wideChunk book at4 at5 0 336 48 0x96df88022d9f1002108440116af88000880200845a3e110560100001004d20042508462310904012840084211004a10022084400b0011080200002009c42084a108c3b20e223016000007000401180b01c00008623016068040389461004a01c8e02c7c40008c5afe21ceef8040000059fe3c8ec27c7d1ccefcbffce3f8e667c6037e3da5afe108421084210ac010cf4f801907412fbe09a7f016af8264fc05ff83a718d8320c83238631906419123490641906448d234b0a59be32386d21484711ce2058c6e19064191c330c6419064191234906478c901a469614b2fc64191c33108a2248a239c4492aa607c432cff066727fb33bf2ffe593e02be573e26e1080212d3f0842208421084210641773e0e82b5fc15abe02c7f1706c40080b4fc000000102c0008001000011645d14bef88b47c458be3e08adfc76e018064010640167f90801049924e4f92627e6b7e6bfc92ffe42c3f2009f8f0967f8427085610cf4f80210842108320b7bf074139fe0971f0160f808ff07763008600086100c62392877c934be42cdf44bef925ffc857fe4a71f1b70a59be3115e500464100211908109443100ad280a522445004a568d6c0300c8020c8202c22093249a5f2165fa26b7c92ffe42bdf2007f8d5a42cbf1180c00000000401180c0000012c8061c401340711642680e568163be1104290a42964f9485216042c3f29104290affcb0215efa10529625840ae69625615a564092632ac8320c977f7b2058ff06418d5559064a5083e5dfe91977f80d08422c9f084458fe11162f88a208d601284378842108201160f8c201882110021004243f8180000000106587e2000e0501a0389e0608c06000583e06804f0080a00043100401294460096410c857fe10918210c23209e2288a208c84084602040108b8e060000010657be2000e05000000802001a038a63608c06000278c4010046312a02118c63228aefc6324d5f8c83111221a46318c4448842115cf8c000880318e6aefc023040000000500023040000020015bf880101c009d1f008601182058420000243f008c1001a000000008c10000050083008c102c001804608001084000047441b8469d00b00000000431180c0000010c4602c0d00802680e2232026b48a80f884410a4290b1bcc1f94ae7ca4290a42bc8e411082929c7cb3258a52c5d82b4a56b0af515a58c499573e011820015bf80009d1f014001182060000000023040008052f3e100400080241a0064a71f115e0000621900d000842b4a0120841a404088002106640010021084000800108000080056be0000c1000023040700001105811c7080210ac2100421084e10802138020c83a097df015af80acfc1343e2e0e68801000acfc0000800118203800101c4011821008c10042000001000238e108421084e1084e109c211002108421004200842008822d700c0018c03000018046480c6a00c02b1f0187357e248920300c60000610849000061084039a62fc897c667c0200865d750c6328ce3268631a5d7d52dfe64a5265192949b4447e32fed4b52e1bd80601806000c000c0232406018055fe03092248920300c03014030922989203000210807981f195f00802195ac631a5d7d46b1932ebf32be63156f992f499464cd2698bf221f193f924c9b0f5c6a18ca338c9a60c651929499464a52698bf21ff191f6a4c970c9c6350ca338c9a18c651929499464a52698bfad1f18ff6a4c970c9922309221086218869708c24922230dc248d224884557e37086e10c4310c43118843be21886326108491184910c4310d2e118491086218862244461a5d412469124621bd4218a4421bf10c43192ac6a000630000308420180630000318aa7c0a00922100c00084202c0a00922100d3efe313e010060279084213c491946218842489e248ca310c48f086e10c52d3fe1cbdfa2c370a5a7d32ebe370a5a7d332fe810d02948b5d4be0018001204001a5a7e65fc00969f969f00b6204006969f0025a7c02f6c406ee5a7c0201b72d3f4f3e30fe0100db0180e73e8e798bf3acf339ce73951face66d4e692e66fce6975f9576f8c2fd4754a6657df30fe9739c9725e9739c972681fc60fe6e4ba717ba29a506ae318d32ff32fea96ff32529318ca5252936a8a32529310cf8c0fb52672874d00060180000080129e032a8030012028c010c4001806229d4028490180d0086202c8a217f17ff008022150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_384 : wideChunk book at4 at5 0 384 48 0xa832ff09482022465be132bf2904242108121061be1420a4180212950653e22990530ff2390854193fa0a8325f2502f950647e844f6f90a82190f9505421057a108420001f305430ac41505414c7fcc77cc6fd05319f3ceffd04fa0c5fcc57ca82989f988fceffa27b7e5317e83a228620c3fd1242113420c37d084227efe7b7d083c30852148523a2617e5215a46465dfca613e52148c290a622904290c1fca829913f7e581605494f0296102a4af74b9f976842108421305f0842708581088010842138420084e100427080211a900062100001645d14cef8a937c538fe39d9f1010f8a6b000c030003009a00000601800108400180600042030e2481a56b44010c7562488d3a016004920900001084602c00000621180b0340211c4d01c401280c19a0059108421004210842b00421084befc010802038320e825f7c12ffe0303f059bf8b83ee110c401181f88010882c0880158800104400ac40108be7c4018802008030c00212800591b84200842108561084210980f80210001907412fbe02fff017ef82687c5c1d9044310802088556be3008437004100840108221ac20117ef884018520109401f30002080200002102c02c8a997c52fbe2ab5f14d0f8f822e7f18b0842108422034210842100021084400b42001c019d9cfd8cfd9dfcea27e72e3f633f343f3b63f26b4000000000020100410002102c591514f8a5f7c5327e2a8df47045cbe39280200000000020000000042100025004020004d08202189a01282060023a612002000001000200340003420614801282058001000010040320042080030cc24161080212fbf08422084210802106416e7e0e82c47c12ffe02edf1706c40080befc0003c020040b00001000020040c00022c8ba297df117cf88bafc7c1171f9108000080000000108023000100022c8a68fc52f3e297df14f6f8f822e1f1d189e203c000004211800017bf8c42035e21344085b34cbf453f697df2f5f9edfb72c5bfe47300005efe00806110459174541fe2badf1179f93822ddf16d2040148401084010042a0ff08840008081004f18800094621344290da900062788c0800130012000842301809a40000d82030e211de2680ef109a2682a330d645e13c2140840108bd7c2210801108bcfc0210ec00884f215c013443780630d4600d5012f1f00846013b8448100520884210042784a110de00b040108bcfc401080810c2200d9848008000004000800d0000d081852005208180004000046400a5e7c420b0812eff09118421085810842c84bbf949108421604210b0040978f8421084bbfca8014f10c0302b6002b632e7e4ef1956419064bbfbd902edf8320c6aaac83252841f2eff48cbbfc068421084210976f8425d7e1084215842c18821086a108435004210d401084611047ece160421084210b00109c2c0c0270c02c13c2c086a1584270800108420004226248c091484270b021085610b00109c2c086a10ac210002c84bbf84e18058298581aac21384000858c1327b7c85d3e12b10890200a411084010a7b7c45784437802c10802181021844018b084210b0216425dfc21292210842c08581080819edf08425d3e109501840053c401840058465cfc9de2488d3a01600241200002108c05800000c4230160680423ac4d608025018334080c011820000090001310046080000004608005c7e01044010002008c01182058020090c90000000062489c0024000173f80021244e02c00000621380b0004232c4c02c4012803318914011820000090000210046081600000000042008c102c02304002e1f084000040120f8a6234bdfd00b00005cfe0000421180b0000018846b501204cb97cb7fc0211d624a8401280c198c4f2008c10000000040008c102c000080230401004200802008bbd0000810005cbe0000000000208000001a42b8411004101c62104011b9004608005c7e000060008c1030000026010046080001182110040004011d3400000000c4913c00980424894fd0013000421180000c4202c425080c19983d2a780006298a5efc0000005c3f32dff0004211800016ef8c42702400344293e82782421484038cc627d0014b4f840000001001a0288029040c000b77c0000428008400802362108421384210c00108421384e10840109c210842c1003009c507842209cb008fbcb5fc43981f10859eccefce3f96dfcccf80ef95df8a58421004210842b08421084b4fc0108000c83a0ad7f0599f80b67c1333e2e0f1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_432 : wideChunk book at4 at5 0 432 48 0xe739ce7d4187afe661ce73e96c328f317e75b0d281e5cfdf2e7f433bf80e984210846290f57c6b13066130421092310d6250cc2508c910c8330a4330a4313c6948de9a08e5b0a0388a055ec3cb9f85816425dfc27131f2e7e16042c0c0210b021601a108421084000842100021130c46049842b0ad72d7e10ad81085633d3f085615856b0ac2c0ac2c0ac0a0ac21084210082b08cf0fc21080a3598a4c2160581604212042c0b0210842c0ac030b212efe1610f07c2c0842c38101605846288673e16130b5ae66fd75985f5b167a3eb5ad879fec5a8f2fd94c7eb3c5f3bff5d5723a3f393fb35fa63f25108421084f3fc213842c084f37c210b0249dff084e1084210d4010cf6f84ef7c2108401080ccfc99c2b08421084210042b5cb5f842b6042158e210ad61086a1384020ac233bbf0842020d6623708c0219e5f8c6793e00b033bfe3230643c7f0806a00864181402006018c631eb08321e2f84012106100c859edf2048c20900410842114120484321f08e284290a4290f0fcf07ceffcb0215a4614ef7ca4290eefcb0214c452088221170fe8320e87ca529c8fcf6f95f3dbf421ca581625819d90000448026818001dcf800001dbfd02f89a060240002488d3bf8008acc52031065fe01341091d9f941c00000773e20080031a80000629e9f000c0048676be2119200006b488065be01008376fe20080319daf8c43108661886210cc320c030195f88020084618de38a1084210c02c085903b3f00421084270b02160081084e1605610203084bbf84e109cb0694c3fc302994f84aa4c8f95144be5620a82a0b323ec991f9ddf41d8f9d6f9505981f991f4512f9d5fd31fa2897e274fe86210841d1fa234efe842280fe9dfd144be839709d8f8407002857c003aff008001280101c0000002000e74be1008021c3080003adf080e0000060080038027002857ca10000010002120401ab0a0401482200042594220ac029080218802188027240380e0620a757e200000381a0380ea7c4010007048070484811a6014f6f82425184f0404a7cb9f8248015384410a4291d13a7f2c08c8cbbf94853a5f290a45156451488215073fe55a0e87d082bca5794e58c4a581625696180042541d1f80019dff2210743e1031009edf021170fe0422a841cff84a8220a84208742208589145891858918539df2b494c7e521604af5f2b48733e8910e57ca4393f4551407e5920e3fcb12b4b18985f9605896064a1080039df08401108e6fc4248c421bc029d1f10de0150af884010a6208d60000472fe01046b000030184f84412cdc0c0000000083399f10007050af80ed973f01c4f030467e80a000e5fc076cb9f804f008cf0000610c4012402318802eb08461184220ce57c6218962326824884310c43118911186948c63588661104313083c1000321c9f84200884018c2300c8278046214e47c226106f089801904140104201442183f8481230a0f03000000e829c7f8800382857c00001a2008003ca62fc071440c119fa048079004811a60102423190029748521424614802b42461084190e37ca00918518400180a1210410846dc21485091812d4802b4246108520c8717e50048c08003014242082108e0c6c28d8480c8360ec338df2446717e488dc488dc45446e21baf906419065194a4298ff91ce2109942208521485373f290b121adf9485690d2fd042c48673e8415a831df2c4b12c6258960584492f13e70fe70be707f1745c6fbe6e3e6c7e6bfe6abf3bbf1351f347f33df32ffa25f8993f98dfc4c2feb07e312b70852148523a2703e5214dbfca4290d67ca42b4869fe8214866fe8415a8325f2c4a58c4b12c0b0693ac6559064192eff1640db7e0c831b3bbf5641866bf2a25f84232eff2dff180f1a429bff90a6fbe00960840c200100829086f7e5210de7ca4014c421bbf84a510421219085375f373f371f004dbfcdb7cdafcda7cd9fc8509186cbe58cc0f80a60502fd04fa1080a0d5fcd4fc0034df349f333f32df018bf84c27e7b7c41084efe429085363f004b019066bbe11c100015a68be5361f200c57c252944129ca52c4a4014c52d20f8424fa106435ff0048c4102581085708af090e820cd77c2000c602848c21044484211f5084190d6fc01230a4290a440c8200023014842108108459c2c084210842120cd67c21606010858109abf86010848c08421080a627e1630842070a6abe52080569a9fa02428845790cafca81188f84a529060084a50c04530caf20308321a8f900434ff2d02f94850918521a6f94a1290b1188c8fc842088008eee0600000000419a5f8800382827c0d01c910304f02800349f034048804f000021998f880420949200a152222541a3f8028a9a2f94d0fd0683e100103420080a27b7d08120c12a0b12a005321067fe109308418c867be009184219df90610008589085b08b1090e818c0809084104870847d421064339f0048c2108300c85890a44080821084204241678c6361064190641accdfccd7c63610ccfc8320c83331f24f6fc27b7c641b1034210a410c1fe7b7c84614a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_480 : wideChunk book at4 at5 0 480 48 0x42165421404210c0289ff544df0842104eff84210d5930be0920350d59337e1806ac99bf035144be10a2b241c2f84b8d8c44bf0b02c84bbf85846224fa23f85810b02ca842c2221f84210842100c2108560284246288707e128f0888be82221f96e4231a542df290a4290ad2220fa08521e8fa2482b5087fe5296312c48c2c4b02c62703e5815ee739ce78310efccc39e62fcfa3ad8651ceb61a503be5cfe86fff01a9804210c02c821df8425086b50ac21080810842c020300b1887be18058c439f03496084b0694df7c25039ce739d8b43df32cfa39cf317eb598c73b0e9d516b348defd832610b02c621df8421085815b10e7c0109c2c086a15842c0ac0309c2c0c027221bf858108581581016058462886f3e16177b5ad686bec5b16a5ad6c64bbfb262fd6a4b16c5a19fae0b6c5d2d7f41c139e5cfc2139c2109c218010c7c2139c2109c2108600304273e82108801084203002111cc5092a842108434e7e108421584272cc8f8421084213802100421000232e13842c0843008421104216042c08430084210840108509fc21092647c210840100406ebe48685fe1604300842142df0850afd0a7d097c2c0c02c419f8a0afceef86b5086a10d407ffe7e3e1084279fe03b9f3b1f084e77ecd7e98fcdcfcdc7c275613842c084e1084e1084e108421084010a11f842110021084000806a4e138427084210850afc010ac2837e2417f0208f84e7084e10a01f80c00842101801088c036bf093884e1084e1384e13842853e0084e109c273e82709cf317e10ac06004e1384e13842030025d7e1388e737e158602782857cda7c265f9f4739cf4e7e84fe84be6423f3e8e739f0fad017d007cd43eff39d679be6a1d7fad087d07fe8823e6cfe60be58610842108601584eb977f004210842161c2b09d72e7e0104210b02b09c020842b09c6b51420309a4e6108421085077c2111c210a0df8421608010842000401165084833e0088482fe2188025084210c0019823000660886219826cbe008e68400020af8007413f0800823e010002500000084010a985610842c0c02c2842b0858b40bf0856091027d7e10c0281fe10b0075be10c0b0686018425dfc0d24eef94d8fc25ae1384e138427084e10a07f802139e5cfc2709ce1084e7973f086003002739f3f84e158582782857c2738421800c0084e2398d87c2686c0b02c08421604810d42c0c02c231037e5afc21a858b40bf08403085610ac050b0246531f90d7fc250610842114881be3589633098214c464cbaf88621984a1984a1092320cc230cc290dc21a5237a682395c260de28167e7d1ce73b16817e659f4761f49d4baf9cf2e7eb598cb59946bbec1a908421094210842161c040842160601409f020210c0302c1a58840d2c471c21384e1084210a04f8021384e13842108607000273cf6f84e1585803024109c2b080c00844732024fa70b03009c4f0b02c0842c08421601a108601584210002108560004226188c08fbb02c0b02108424086016060161101fc2c086a15842c380610842b014216118a21adf848b421084229101fc621984c10a62488a2189433094210c911984330a4528dee1bc47288e588a04aa10842108427085810a02f842160440084e108441084210860000401004744210c02108421a80213b25cfc21403f5a00f8430384400d4e1084e298421086a0900211567b7d06afe12970ac21085610842b004270842b3e849085810860109c00085625b427080038047de8000000a01340c000fffc1200004b4f5f8000028edfe607c4d01fef800583c4d030a6abe013410277fff880201c063500000c53d3e0000033b5f108c9000035a44039a9f8040a8f2842709c21084213fdf0042709c27084210800139e62fc270ac2c13c120842111801088e64049542108421385810c001086a1604270b02b08001084e16042c0003009c21141a2786058048cf3bbe360c73bfe320c839dffacc8fceef92777cfefcfdfc93bbf13f5f1b087e3e419064b4f5f9edf8c833cbfa05f991f21095ebf3d7e49ddf21c8e0600e061487f7e2000003814038142008d3000e0500e03f9f1104013c07128c27820253e5cfc0a280a3739ce73c187efe661ce73ad86a28e75b0d42beb81a8a9abf80c484290a4291d13f5f2c08c8cbbf94853edf290a45156451488214878fe55a0fcfd082bca5794e58c4a58162569618407e3e101c00a15f000fbfc020004a00027000073edf080000004200873421086a10d42cacbbfa021084fafc21804fa7ea7c7e1080f6fc355843504901a851590601ac25dfc124512fa0d1fc25da138421084273cb9f8427d7e0084e1084e73e5f085803002139c210180109ce7cfe1584060042c84b5f80c0345f096f9c2709c2708421084fa7c0109c2709ce7cfe138561609e0a15f09c2709ce7cbe138561a80c03d9f084e1080c00cf6f844731a1f84d1739ce73d607c7e681ce73e1f3ae07bfe7bbe73cc5faea6975f9567b7cf398bf975f341fa9208400028f6fc013800038027002857d01000003d9f008001080210c8910075421605810842b2042c61ebf85810842b084030c02c230f57e5afc355842b02021611872be433df093c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_528 : wideChunk book at4 at5 0 528 48 0x21400a84eff0913b7c00014202b501608b009408022484150000908421021dd0c210044308c03209e42bc83a8481130a20a0082108a21116fc65c214852148523a2953e57915196ff2a75f94852148c2988c4110829116fca644fdf96052b4a72c0b02b6054b19564190977f6465dfd904e9f8320c6ceefd5956272fca897e108cbbfa71fc65dfce07c8e421084214e9f08539fc2109c2138421616607c210842138435004210042108029c3e10918858108421084200842c0c0216425cfc22605810d42b08587080010842b00021131446308d421604e1084210ad89cbe0084ec973f09c2108421580616425dfc27230c3fc21084080848c51024da108581084210ac0108581084210ac030b212efe10b212e7e12302c0843038408085846288c321f275a03000a6a71f880200000300c002844100060280052102016111240d2c00d101a41210a4290a4744e07ca42b48c8cbbf95387ca429185214c4520852190fa105320e87cb0296312bca72c205361104290b1238b1238a9bfe52166afc89b7e54d5f24eef94882226afd09a3e84c9f4512f950987e58c52efca52c632efe60620614911440a0000004009b3e2209e09ddf000150267f888997e2982897ca0146382c4b02c4af26d37fc09bbf37be4096607c404d7f0a69f81337d31fd2e7c2108c68419136fc80226cfa085204b0210a2298043a6bf94242080450c4983e1210402048342a6af9483015e9a7e841022015b37be42a053f7e12904008484104a50c045308ad2170854268fa0084cff211337c22014812d488408a641188421024212f7c28408080906906418c8997e120c83190302060320c2c42108210896fe4211832e54264f9483022698ff4d3e129040421081211713e12904008508104a54262f88a64152ffc924020a54261fa0a004fafa60f927efe77fd00901003a08c291054bff402a84212f7c4845c4fa1089fbf421082b70852148523a2977e5215c4347054b9f290a46148549148414896fe5415289fbf2c0b02c6257c0a5815257956a4290a42848c115e123084210644b5f1048a28c2008c0508021080236e10a4096a42848c115e123084290832259f882450401180a10042100470636146c2406480c761a5af92234b3f2446e2446e22a2371127fc8320c8328ca5216f07c8423184ca1104290a42a4ef948521624483f2bc9497e8221058911a7caf4501f962589625696258c25dfcad813f963e95fe95be957f1745c94be937e91fe917f357e90ff147df479f471f9abf46df8a2ffd01fc631977f977f2b9085214852148e8a54f95267ca4290a4481f2bc9707e8221052233f95e8ab3f2c4a5895a5896056c09fd21529fc854a5f104ad4206100480414844a3f290a42250f80a6212be7c2008420090c842a4ffa4efa4df882933f567e92fe92be927e4491f9bdf9abf21424600a60d02fd39fa108485f0a11ffc0147bfa4ff46bf465f04fdf8401084013a990a421523fc412b4641a44f942380025823bf95237c809fbf0940129ca5294b1014c52d20f8420093e8419122fc412290409604015a121d041a44f840118c05091802282108023ae1064487f2049567e8214812c080298243a42f94850802460c13f7e1004242107e421064483f1008a290a4291032004108c05210800902c0045ec2c084210842120d207c21606010c0210a3ff86010848c08421080b3f7e42118c207083223ef9024b83f2d02f948521424623df9485090b1182be7c802048420eea4444a8479f10512477f2a3afa11cfc200a068401014178f81060a0a541620299089fbf084012610831911c7c412288446ff20c20090b1200b1090e818c080900121c2100475c21508dbe80a2acfc8446bf08025204b5200a641148421004227efc200850840fc8420c88d3e20114421062190b12148800904210042058008bdc631b08320c8320d68cff4e3e31b088cbe4190641d27f9118fe08c3e3240681a108520846118c269085422ffa0a8ab3f2502f9515f3e8422ef91042a088b7e82a1056a108421081f3167c00001a21304601c00431f048000084a118070000018846048001c122680e5009a0811e9cf2e7e109ce1084e10b008b3e109ce108421600c1084e138421000210840008447310246e10b0270b0210842b60021384e10842108061384e18058090581084e10202123144090f848afe2122af8ae229223131a330991977f10842190621984a108643d3f1984330a4510e311bc47294e5896057e764b9f858180581805816402c0342c0b0e10858109115fc210c02b08420184210ac050848c510e37c2526764b9f858160581805816402c0482c0858161c2109c88abe1084210840308421580a10918a21c5f84a258c08421204300842c0858068c300a29f860160601601a39ddf08421582647c2123144389f092cd42c0c02c2228f85816302160424445f084300ac21080610842b0142123144387f090d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_576 : wideChunk book at4 at5 0 576 48 0xaf7e0028005001200002000400280002bcf80000004300800000434e06040c000004004000021030051040002b6f8001104000000010cf9c2c0c0270c027130c10b021084216082108421080010842000422618811d9824101ca090000101050a1812b105414a84142356bf204850ac8029485294a3e2bbf95162b10aebe541505573f615c8571f569f561f2a0aab3f3bfe88a1888a1557d89cbe88c90aa3e842149fd114520fa108989f511f4268fa0e64200024ae7e002800900420044100800055bf8000908a888800000021bf0800ae3e101c005000adfe01000290020380009000200441000001292f804a0004422b6f800004c8fab5fab4f88003d5bfcb9f800acfeacbeac7e010052f3e0a15f01e400024202adf8955fc0000954fc4a30802979f50ff4cdf01c3840002b0f84070000001802001a1004e002841000003000055ff000001090200fd850200a4112c4200041284415805210042009577c4210043100654250024101c00000400800055bf0000008881580001800010462d59f1000230842557f1004200c0218846009421084014843100401a70842108a488d6264e5dfc62108422886b1286210868b0d6290c4510de23ce5cfc73b16a21985026b00084a8555f0164008d54fc88048084290f9025430804110840ca920aaa3e2000003000054ff92a6f8802000063890269845e7e014a624584a049002110904012822104a11056012840108401284218040128431005fe31b86418c2358c8a97e118c63190641848c08d60228235844010c611ac64533f084a028c66257084204802102320c43216242162123085531f011414100241084224844fff205842234f888a25b8c761a22320c8a93e359151fc6b18c8a8be419183541f2287497e453df1914efc6b4f1f4e5f229cfa9afa97f8d681a2a8527f4491407e4989f50df989f3d3517c00543f9f5f19093bfe053ff208000a96f85497c420a32f8ca846010d507c035002708c812082b1800053ff20863181402006018c631c9842008c6e1906308d632442319041100431846b1854afc21180831986fc010211914f7c40000231886403424610aa6fe003028200482048c210890108161088c7e2247a0801852444d0300000010028441340c000150291fa0829827efc0d041b2efe22b84d7d00c13caf84bbf9630461f040bdc0042460c8a77e20002318880680a00302820104210840b00120868c20464539f1008408c432154dfc850918820048210890102c0048445bf10eca42154d7ca4280a40948202108409052a85f88af014a4230a529469421485216042914cfd4c7d4bfcaf230aa5be5216042914afca623104421487d0441913f7e5295aa53f421ca58114c2c4af30f0a0054293f84600292f8c089202c20488b04a040148fc084290f8104415044210412100408a451ffa69f51df989fa05f29100449084229dfd08b148840248428cfa10993e32950a2be4e600147fc40109e21539f88401536f8842128df8843979f008621a46000945fd31fc04368ef88020184200c021884600942128df88421004a100421880220d3e060000020aa33e2000e05000a2fe000802001a038a68609a604802409a09080294d00231094042a8af8c41200001902801043400ad000a5708af20585286052a5ff8c10295317c647211042c48a2c489290aa27e569298fca42b893d7e522248511f291437d16453bf95058962d4e3f2c632efe58c52efcae294c4421000a27e200854e7e21246210de01536f886f1084010a7b7c421a4020084a1fe21a403000474b9f0148842308c2120aa23e310c42309221287f8c4310c43b21437a469124681bc5318a6810c445e0800191437c621080318c6413c04510aa17e21288378808208682100a21184225bf8c84661104290a42a84f948521604503f291042913ffcb0427efa105296312c4b02c204071956419064bbfbd90507f8320c6aaac83252841f2eff48cbbfc068421284f8422507f109417c451046b009421bc4210841009407c610093efc62184210910e060000000041a81f880038140680e278182301800280f81a013c020280010c401004a49180259043227ff84246084308c82788a2288282108408422938180000082a7ef880038140027df800200800680e29a182301809004f40812100529a2a024508821485890b1230b1230a9f3e5214858113d7cad24eefa0882278fa2a84eff449144be529631989f2c62953e5927cfa7bf80137be4116607c09e7e21276f8849d7e100ab84801913d7c242840568027116012013cfca02b400210031800221084208774004232278f88002340118c43201a02152ffc28120844902410c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_624 : wideChunk book at4 at5 0 624 48 0x8422f6f84241917afc400010308c8310c04000806848c2157a7c00605041890421089211c40b0844a1f111456f18c6bcfe41906460d6450d631909124c6460d2450d241906470d645e5f1aca32c0962b4b1239d4275a0000210400012f1f8400004208140230400500000840056df008c1008c2094240213842c0843008421084200842c0860108421085767c21088010842000403b6009085084405d7f981f192647d6b7c4ad7e210527fc564c0f90abc3e15dff02eefaedfaeaf9173fe6f7e6afd72fc8e292627cb1a03f981f9ddf421015b1f5bbf5abf409677e627e92fc2ae3eafbead3ea8be251ff989fa03f989f513f989f509f4f9f0a74fa4efa6ffa4df8954c2bbbe00800b9be002e2f880014bcf8413f7e00002002d4f80023042002b3f8046080005c9f008c110525fc257a15dbf00400001400024100169fc001182000001001597c023044000a5e7c009d1f001a22804d0827a7c41495f096ba0000001c0bb3f3f3ebafebabe23025e7c0a0000b1be03816bfd5a1014233e80a4ff0000702b7fa958fc4a87e233e809fbf02e6f8174fdb2dfe25d1f14bcfbe809fbf1282fa7bfa73fa6efa49f825e7d3f4203ae7f800b9be01004104f4f80000840700821080e208041104e10248f8f0840002e5f800b93e15c7f0804002e2f804000940000001080219190a4284a01906b83e1215697c6244c8b2fe55c3f0ab0f905407e5295e12c0a5894a5888af212777ca50c0a548ff11728570fc01001a000000684005a3f000460800b27e0002747c0050880134209e9f0002002aff9402304001184148df097584210812010429085989f4106b83e1188630946229084989f2102c21122fc43de8000000702c835c1f1180b028020284a7cbaf800d01c0610c4602c07034431180c1248c2244f8184f61084210c02c84bbf94210842108244b04218056ffe0b7be10b29a7e607c212c1a180610977f25a777cb357e12c5084e1384e1384210adff8021384e1384e1084203002709c2b0b046050af84e13856180a897c1413e1088e69f5f096ee739ce78316f7dac39ce75b0d2ebea39d6ca25fa15f81df2e7f49abf80e584210641a085214842bd6efca42cd5f9064a25f981f57bf1cc4fcc8f909313e42113d7c84487f2139b77e0080120014004e8f800104f4f8000000460000af3e014bcf8402979f1279fa42f848d4e160601386013898d08421604210b041086015842100021084000844c31023da03840c00000200400840c0000018820004410000000002175814101c60500000004008d811b06320c831908308c81204605adf20c6218c63e370d835b9f1adbf8c8320d6d7ea37122361223612cd22d8fad5f91697c64192c3a25f587f1906a83ea3bf323e4212627e98fc89b7e43550800052daf800a004410080090000a15f000020000611069100021ab0842108a488d6263e5dfc621084219143589431084520d625b3f188651bc471bdc58086614095c2002d8f84070014002d7f804000940004e00044100000900020004d008021e7000000991f5adf5abf10007a15f98bf0016a7d69ff4010052f3e0a15f048e0000e201c4d3000253ff128df804014bcfcf6fa6bf80d1d800002c00291697c4001c0001cfa100e2698070000b47e22080201c4a308a250145011485000800008080004005a1f004070024220046082a00800abbe2008c1008c20a0241e108409005214842c424610ab3fe02290308c8010c25188a421124205842241f8882522cff88c06001202800028a01180c0000700891118152944d01c45800e72c4102070a001001a0028000000100000080e01482100156fc8014c2014bcf8841aa028ffe121b4a0288a459df40112210b3d7f37beab3e4989f981f2a0a571485281a422cdf94a9abe329491d9df1000213c42a73f10802a6df1084aafe21cbcf804310d2018002599f4d3f00082f030000000020d66fc4001c0a0340713c07128c002ccf81a01004a0280010c401004a490048a1044450140165fcab2be858ff0ac3f8a92fd030a10aa3e812268421130a2a82c4a82c4459a1144be8406a8423cf88ba6842b2fe008000591f080070004608001000c01182002c9f84009080230420034857004608828efe12870acaf80200000b27e0002747c0050800134209e9f00000591f00407001617c40008c10527f802002a7f80460880230828ebe132bc1041563fc460400002c6f800b17e0589f10052f3e09fbf002403825254df120469cbaf82a22f5f00a53975f14d154239f82a65210000a587f08000904013800a10400000070000b0be000002100421912200f384190240108b07e418462194842cc4fa06140c482109313e4205842238f8879500e06148b07e2301800000a01c0a1104603012000e090882302a20344d7d04f2c0a8dfe081288421084350b2b2efe8a8421084300ac0fd55ffc219bdf981f08421a824888428ac8300d612efe88d12fa26afc259e709c2709c2108421581f0042709c2709c2b0b046050af84e1384e138561a8a777c142be1084203002111cd303e12ddce739cf582bff9a0739ceb84eefd0af9ceba9a5d7e553ce62fe5d7e6afea3c211082a0a422befcfafabdfcc4fceff94854113c7d089a1089abf42108a41f422627d084277fa108dbe829d5f7c01001a0028009d1f000209e9f000000015e7c0014bcf840230052f3e24edf46bf091a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_672 : wideChunk book at4 at5 0 672 48 0x108642b27f948220c8520d0828105288af294a5643f29447289a51b4a51cb0852148569185790a464df64bf649f2b23f948539185790a4acbf4110b45908645f410b029d90fe5cfca52b4a7295a5e320fcc0f886c77ec6bf99c9feccefcbffa84f847fb17f8b384200858ffc2108821084210841905a5f83a0b71f056af8141fc5c1b1907c01031ff8000000205800102c000040c0045917452fbe263df1282f846ff04c5be45300c03200832018efc8400824c92727c9313f35bf35fe497ff2281f9022fc7858efc213842b0867a7c0108421084190517f83a09cff04b8f81407c227f83bb18043000a4a1df24d2f918e7d12fbe497ff227ff929c7c5c42b1cf8c4579401190400846820422015a5008a0094ac6fe2fb01403635f200852140b294050a33313f34be8633f44d6fa25ffd09fbe8087f1f5635f084e10ac219e9f00421084210641347e0e8283fc12e3e04fbf085fe0ee82b19f88c0800141fe000002008c060240048025a00c38802680e24484d01d1102c85422085214858dd8c7cac5fe521485215e47208841494e3e8992c529631c14ad815ed2c62953e4bb17f80460800c5be0002747c05000460818000000008c10004608052f3e008009d7e12250032538f88af0000310c80680042158afca012084224811008445bf1bb084210858a7c210cc0f8c21085897c2c3fe0a6bf04e4f83a099df04bff8186fd3e7d3a7c8fc20629f0002101c0102c2018420204011645d14bef8989fc4c33e9efe9cfe2a2df20f8463184640902c4be420c822535f92727c9313f35bf35fe497ff230bf913d7c7de25f0003303e1cd17fd17fce7fcb8fb0afa79fd16f8a8842b08561084610ac210842010561084055535faa697d4c47f297df54bffa78fa72f9118421084310c4a7b11f8de23884210c831286611df2e7e210d0310a4f1886d11df2e7e5115887de3ad4a361294a11b0ff902428565294854535fcc4fcd2fa1877d135be897ff4309fa13bfc82e1ff00c3303e106668ffb41ff2e3ec23e9dbf45be28a005430ef88141fe000844401124050842000194054440038d000944368e7a5494d5465bfd4f96ff53586fdaa7b0bfbd5254d84fdf260ff7b620eff2dfe3de1080261bf10442619f14def906113003304471084c2be114803305847c000040108020fc41092f843230bf9022214412c04019824630af94850802460c0c1be100424210211e10b0210842108440085818042c8044c0b021906010844c0b02108400808045287dc22a184fd01111847c20094412d44019904b20a84010860bf080214210108f0c00000100405800c0000010c405815096ff012b00094060002409405080c27143fe80700140008020424c1fe0380e00000260df10200a80e25a2c2301800090c17e20284040092609f0000060c4f1180700178fc120000a1004601c0000042118151004d01c4203183782047b4000042060002609f0800108180008c10002000420004023082408d79d92e7e1085818042160981605870842c0842138986086015842100021084000844c310247e764b9f84216060108582605810b02c3842138427130c1084210800108420004226188123581fc00605f05c00b81852444602a32dfe0000000088230180000e011152fc46054a0134072960039cb12bcabc690a4290258048c214822bc04510002040720981fc0518462184a31148449081610896be224f1a4210a4096a123085208b30114020004080e41302f802310c25188a4224840b0844b3f112284204802902322dcf904578cac07e5204b0191c5208af192777c2aefe314c8f90892102c2112c7c44fe085210b1091842b00f808a21084091842afaf80a308c4309462290892102c2112bfc44562101400b303e85fff0adbf8a77fc2842bafa09112268420960a2a8258a8258457a1144be844d080d5084adf1163845fdf210b1210b1091842afdf808a211042048c2157cfc011886128c4521124205842255f8897422085216e4515787ca42c08bf3e521488222a85f7f291527d13414a58c4b12c612efe4530b12bc9cc22fafa08be7e5b90b7230abbfe521485215e4a4bf411154148a8fe57a280fca52c48a29630977f229858c52a7caf2e7c0c2917b7c46030009014001c0a100460300001c121104605440135f413cb02a53f82046294855edf284a04206120881410482908be3e12c0845eff2908bd7e22bc84b14af29430295297c44e781641af8f88c05814000240380c2008c0580020094fa00e090862302a2491844a3f0308c703000000835eff10007028009480600802500070480d018fa13c6c128c00086268040129240130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_720 : wideChunk book at4 at5 0 720 48 0xa5094811358f946128ca8a6bf989f9a5f4357fa1a87d135be897ff42aaf8edd63e1008230e668ffad5bed3ff2e3eaa7fc11908a86aff404446adf08028a944145448459054210c17e00a2a84322f8423b22944d57e56a9f100a3194a5466627e697d133be897ff44d6fa1547d0153e3c616abf0842b0842108601084010801904d1f825e7c141fe0971f02a7f852ff07c421084210948d53e1085a9fc219ebf080210c005017bf8405966997e8a7e541ff2971f92a6f851ff0a0c15082b52f95a8fd1497e8421086a1f42108422907d0842111421a77d039a4d4be008012000401182000299fc000480011511081800002000420204746a3f00400a67f0000a0000104f4f801200000004150004d3fe00840c69bf08f480150d43e2000b2034ff904340240422280a10820001408aa1890a5434efa028a908d37e1004a4096a842148421089fbf0050888ce80004d0818000005008c100283fc000802008001084811694120000001052002082a0a82a0a54090f015541fe219425294a401401215c21f3a67ca89aff2a0a82a225521a5fe677da4fcb4d3ed1fe82a1ed17f497e899df422b507e84219b7d144bf4efe8422286a10c3be895511689f685f43cebe97f00400695f00014cfe01000230413d3e00480000020a4ff000200099afc2000421683f0928d27e008000028000041000140001a47c2008000080e000900118208042508f1d1fe0080120000200046080e00507f80000040c0000100021010234e040148401000200a22088401346f8042008020002518846002a33680200000000052081800507f80000040101020004410902d03e11a5a2fc0100014dbe000008000120004014800004000840408baa8689f2950044a83fc252080842108421a1fca510108422a80d4674214a52148523a2d0be57921196ff2b41f94852148d03e531188221054227efe25295a5394a59549ce308c0218c6308d60014943be49a5f232ffa25f7c92ffe4549f233ff8e08421084210b3ef8677fc410842cf3e10859c7c143be09c9f0740cbbe09adf04bffaa2f9e7f929840cfbe101c2000020380270040010043084591744cb7e297df133dfaa1f9e6f8b842e08842104221859e7c6218843a1df1ce4f8e627c6cb3f35bf2fbe397ff1aa0f8fbcf3e004eff8421cd17fd17fb2bfd61fcb8fa9fff0514215842b0842b1842108421008615842028c2b550efaa697d4ccff297df533bfa9efd31f9208424894210c431192cefe37084a1284218c6230c44689234ba8340d2a1888250c8a1a4646e10840109c21088210842008421083209a3f074139fe0675f04f6f8b838694f4b54e4e1f2dbea6b3afb54f4bd5666ffb25d37be5bfded973f751a39718c611ac2010c20280a4a1df24d2f91997d12fbe497ff229df919cfc70400464673f115e00002310c8068001230854bff41002410844902c1008445bf1100a129422671f2942b184a529485450efcc4fcd2fa19b7d0cabe89adf44bffa149fc83671f00453bfe1104399a3feb35fb29fcb8fa92ff050c21284210848008420084400641d0334f82c4fc0cdfe0523f47066c00a866df1000066bf208680334f8100921088800c4050542105201000a04550fca0280a00004009405814050000008625016053599fc0a2332f814000900aaa5dfc4a0315563e251198fca7421084278c43129eccfe3789821084320c4a1b44c108681bd42149e513c62689af973f289a3695987c6f79548622bc85665f284432040140d01020a1004b028aa01b4a5289a52b10f8423be100010c8cc7e420062190acc3e42160501142420812008a210806100c1cd0040e0000e401c4a01c0a0280d0280d0284f0284a7cb7f81400000218800008a059c405088c9be4e2109e2108a21bc4a108421906f1286f128421a06f6094252c6f1346f135f563e5639f1346f2b25f8def2954a94c2fa9aa65ff53e5bfd4d65df6a9ecb3ef54953655f94cdfcc5fbdaca3ef64ff649f23b0840132ef8822132df8a9a7c811ac401982260842657f08a4008a87fc4ca7e1180410044700191fc212930864659f20444288a111c036848c657f290a1004211842009184010211cb08a8655f40444653f08025105151006d422c82a028420200a2a80210c8be108fa8421084310c4a7b28f8de26084210c8312866128421a06b6084a58c47289a369590fc6b5921 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_768 : wideChunk book at4 at5 0 768 48 0x2922234e5d7c0c0000000044608c0600000148230182289a0388ad134072b603e7709f991f0173393f393f313f33bf2ffeb63e24fe2861085c27c2108401084210840108420c8268fc12f3e097df0383f816bfc497f83f610001323f2f3f313f45ff45ff39ff2e3eb5be247e296647c00991f6b82fb80f99bf7e607e777ca0001acfd9e7d897e627f3457f457f457f457f35bf33bf2fff2ffeb77eb57e243e23fe67610b82f842708421004210842108320a2ff0517f8273fc0e07e05a9f119fe0f3842e03e108427084210842008433d3e0c82c77c12fbe0971f037ff8169fc45ff840e10b7ef84210840108400c828bfc145fe09cff04b8f81befc457f835600003000df3e300c8421725b07f9adf9aff2cbff96627cab4be5113f1c5085be7c213842109c2109c219e9f0842408320b1df037bf82b1fc12e3e05a3f10ffe11284006f5f0086208160288211645d1378f8a6b7c52ffe8409f1086f8d98421084e10880debe1084270840038427085600042c0016001b26e9a5f7ccde7eb43f3dbe213fc27189bc7c4601c07000000084d588c03800b002e07c4c100e71004601cd2e7e210a4038da0592284210042708421084210842110421083209a3f04bcf825f7c0ddfe0405f14dcf9018420084e108422084210842108320b1ff074139fe06edf0201f8a6e7c7142b0842108440305670842b084e10842b000e10880002d5957552fbedd7edd3ea401f4cdcf928a0000dc7e0000020800dcfe51048103022c8ba299df14c4f8a6b7d65fcfafc41f3e42f73f82607c62000000371f804dabe2001aafc2208b229c9f14c4f8a677c52ffeb2be7d3e20f3f26509c2108421101b9fc2708427084e00ac21085600042c00000364dd34bef99b97d64fcf9fc3bff84e2138421084220371f84e1084e00ac213843000021800c0000d93532f9a5f7cd747eb23e7cbe1dbfc27da0280000370f81b77db67c40001a22b54f881013c0504279a7bf9a5f9ccefce5ffd63fcf8fe61d7e502138421084220370f84e1084e00ac213842d4fe0004300180001b26a65f34bef99b7fd637cf87c39ff8526109db77c210b6bf84219ebf084270000201c190514f825f7c12e3e058bf036df872ff08c42db3e10843008021084e10b6bf842006414cbe0a65f04bef825c7c0b13e1c7fc2079403036af8f3393f313f33bf2fff35beb0fe1c3e28216d5f084e1084270867a7c21086010042100320a2ff0517f825f7c12e3e0585f0ddfe117c400000018431016068045101620288063f2fece6bfdf2ffeb07e7afef0dbf1f1303e3100000005323e204c8f8422c8a727c5313e29aff14bffcc0fac0f8835fc7fd0000004c0fcc8f8800008b3bbe20404028213cd15fcd2fce6bfe72fff357eafff30d5f237b69f873d989f699f9adf97ff577f0d3f103323e56d1f28165294a545b0fcc4fcd2fa26bfd135be897ff42bafa2bdfc75d19433bfe52e6697da97e627e6b7e5ffd5cfc33fc50ed9ff3bfe02859c7f3393fd697f9adf97ff571f0cdf157084216cff084e10856108421080010842010420c83a0695f04dbf81b37c0adfe197fc22b0842108421204215841d05d7f828a7c141fe0971f02b6f978312120052f3f313f347fda0ff971f56bf0c9f115323e404effa9b2fdb1fdb0fdaf7e607c052b59f95ac7d87fe627f3393f393f313fd6a3f99df97ff97ff57df569f0c7f0c5f31b085b2fc21384216bbf08021084210841904d1f83a0a0ff0364f8159fc2fff83e210b63f84210ac21804210840108419074141fe0971f0362f81597c2f7f83b6158421084231361f8561085a9fc215802b084020b5df840200d59575541fed83ed7fea563f0bbfe13f842d7be1085aefc21084200641347e0e8283fc12e3e06b9f0b9faaff1c11003089adfcb9eb49fcd6fcbffcc4fab0f85bf89a842d6fe1084210b021084e10ac21084010641d035af81a47c12e3e055ff0b3fe101c651b59f8b3393f313ed1ff35bf2ffeaf7e163e26ed67e10c0216042b08421084190517f828bfc141fe0971f02bcf857ff072508422084270902158420c83a068df05c0f825c7c0abbe8e0c09421085610842108c00c828a7c1d0507f825c7c0ab7e8b6df18949111bd2ebe06000000005008c060000009161180c2804d9cb7f80e22b44d01cb1a90e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_816 : wideChunk book at4 at5 0 816 48 0x2800000800000010c4000045101620100c7e5f34bf39aff7cbffafefa25fbc647c826018c0320083201d57c8410c9924e4f92627e6b7e6bfc92ffe45f9f20c6f8f0c052806ea7e40148a290a05948529519989f9a5f43b1fa26b7d12ffe85f7f40c5f90984410a4291912c6e5751f290a4290af24eefa088aa0a467ff44d144be529631c14b184bbf95ed2c62953e5795dc000000180060000d10840000401144038c0b4e5334be997ff9cd7faf8fa1efa45ffc89630006528860290403104059043264934be4761f44d7f925ffc8bdfe417bf1e748ec3e23018004a40500070080230180000e01104605440135f401c4501ce58820422800000040000d0180218800008a202c402018fcbe697e735fef97ff5edf43bf78bbf913ac215856108423084210c027080410ac2118561080aacaa697d4ebff29aff54bffaf5fa1cf9298421084310de253dd7fc6fb4c3f894214c4910c83589433098210d035894330943808e3688e5809a3695d77c6b596dac2108423084210c027080410ac2118561080aacaa697d4eb7f29aff54bffaf3fa1af915a0294eb7e0000020094f759f02c0702800900c010c4a02c070281001c90028001204a02c4a0304a23abf95184200843173f10a827c5363e41880330447108537fe200cc19bff00001000421f9a0000021880004c8f82647c211645393e2e8a6bfc52fff303e85fe2171f1dbd2fe607c43755f753f0873393fd99df97ff5e1f751f16ff17bcb7dc7fc400000e0be06cbf0b92f8422c8a727c5d14cef89d3fd777d0afc42c3e41300c0018000006274ff1000e57e071bf1240e2be23268031800703f101bb7c490000d93e21080210807180aa60000d701f000000363f8440981f2082060459174533be297ff13a6faedfa14f88577c8ad8000300c000c4e9be2300e038006018fa001bffc40588c601c06018006c5f1084601c45f3e0308c910853a3e080de059808427084211042158421080210842104bcf82bcfc1d04bef81ce7c0bb3e2e0f1802b08421084000180000040008000004118422979f14c4f8ba297df139bfaebfa13f88567c9560000074bf000c0001b87c4e13e6100c0009b3fdb0fc4067df72df749f7080e8bec83e0629f989fccc4ff66b7e677dd07dcd7d757d097c55fc557ceac21085d27c21084e10860108421084000867a7c040641d04bef81d1fc0e7fe05d3f14ffe120840e8be00840b000000040010401301f0100208b22e8a5f7c4e87e273df5d1f421f14dcf921c0000c03000313a0f88c0380c001806336ff8006101bafc464d00701806001b07c42118070395f81cffc49139ef88429fbf04bcf8dcefc0b3818da3194e73f3bbee6fee6be931b465383fe92ddfedd3e9a194d9bed7fe967bf4998f7d89fdccfdcc7e5cfdcbfd45b396fcc8fb7ef81af7c01cce4ff6677e5ffd73fdca7c52fc5c42109dcb7c210842109c210b5df842138433d3e0008070641d04bef81cafc0b9be0727f149fe130e53e0118200393f8000050af8800134000000df7e0008c1001ae7c023040230802104e1147f259c97dc7fe647f3393f393fd99df97ff5cbf145f133085c97c21384219e9f0802108421083209a3f074139fe0723f02e4f8a1ff079f1df981f080210e668ffb39ff2e3eb8fe283ee43e28a10b8ffb8ef8421084210841904d1f83a09cff038df81717c4fff835713c464cbaf80e0000000084c588d501c0000042508c038c02300e5109a038dab2050840109c210882108421084210641347e0e8273fc0e33e041df1706bc2108021301f0842208421084210641347e0e8273fc12e3e0717f1706ec210042603e10842108420c8268fc1d04bef81c57c0837e2e0c4a00000029be7c000373f82607c6208160035bf840c004591744e27e29adf14bffae1fa07f884f7c9d5800b000c000c4e27e2300e039c00018fa001bdfc40588c039c06300006b5f1096039c40308c03984214e8f820378165eb00003006001802018005084201c44100e302d394cbffa66bfdf313eb83e817e9137f2253bfe004c0f944102c0014eff88206045914d2f89c47c535be297ff9f5f5bff1099f90ee05800000c4e23e2300e0380c000014cfe2008c0380c038140a67f1304b01ce2008c0388429d1f01c6f02cab40000000873bbe20001303f3bfe202c402018fcbe697dc3fe6bfdf2fff357eb7bef131f237c0b00000189c3fc4601c070180000299fc401180701807056ff8299fc4c12c401180710853a3e0a77f1bc0b2bbc37c8410c9924e4f92627e6b7e6bfc92ffe45b9f2097f8b6e647c42166727e627e6bfe6b7e5ffd6dfc4b7c4b632cc8f88599c9f989f9aff9adf97ff5b5f129f13708c211042c0842400420c83a070bf0589f825c7c0b67e4e0be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_864 : wideChunk book at4 at5 0 864 48 0x10a00100001010000840700407001422004608160080401182008400104001847dc21081180a4290858848c195c02190308c801082318844084830102200c8910f885000800d00140000000800000402504202004a080210004100061584715280a2291e97d00448842ba6f7c84989f1950500082290a0188a26908e215c329482fa5f1000213c42a73f10802508421cbcf8043100021006010842200037a10444501401e8fcaf43e879df0944340c284090f42021410014550589505888a9422680880443b3f88a4407085e8fc0001c2100820004220800f3fe10842008421205800842000c74c2f43e00800003cff80009d1f001420004a08160000070040700242000460816008002304010880010400184aef0410579df1180b0000f37e003ccf81a200a5e7c0b0024038242408d3a0160900e71546f804a30a60a88c64580c2d708320460211e5fc8308c4221621230a4215c818503108812108420440192621f3803818523cbf88c05800002807028441180c0480038142208c0581a039c408094613c10118c5b0185021084210d42c4542108421805e57c219bdf981f08421a8248986a18542145641806b0977f03513a25f44d5f84b04e13842708421085e57c0109c2709c270ac2c118142be1384213843514eef8021084060042239a607c252b18ec3620641906360dc4793f20c8320c911b0911b096921041bc1fa1e821089512c42250bc9f84070014101c0200052004070000000801104000004600067c230024101c000004008000000011040010000089c842108452446b13272efe3108421144358943108432586b148622886f11e039b4b510cc28125c6370c83184449846318c6419061230235808608ce11000318444784220006108800011584210230108119062110b1210b1091832d804304640084408484180842bff2058200c89110c4af18ec344464191e47c6b24c6718c8f1fe41918378bf218662586f8c8f13e35926f0fef0be33a068a8de0fd064488ef7e4630895114a355e3fc0078df9f5f1908201040004611083fc230086f17e01a80138464090230000210c0a0100300c4018c0c210046370c83184444846320822000630882b0844000c21100001a900108c8f13e20002318880680a002c23200440848301020004821a34842bc3f94650148128c4041088120a5294a229805294a229804610a528eac631946480c837d9e17c891ac6328c901906b2186b210839906430e654bff290a5510e4240861ad84711254e118043783f08c00100720058408c9608c030280224c030086200c6a420081148f03f4d3e5989f194880224842116400041148800c4513488b1116194a877ff237000f03e20084f10a9cfc4200942108421cbcf80431000210c021084400e684a0215dffc620900000c612008218ca1080ad00080115e00b0a118085b0c0c215c322108821485891858914577df290b022cdf9485792777d044550a33e523bdfa268a25f294b18e0b12c612efe58c52a7caf2fb0bbef802002c9f80009d1f001420004d0827a7c0000400599f0004608400517f008c1008c20a75f84a1c0042323bdf88000046310c80680806848c2152ffc0060504009042112420584222df888cc2208521624715c4495de7ca42cd5f91c571125220889abf2591644ca8773f2c4b189631294b189625894c881852444e02c0000010038441240b0001505844775f128130441039402518b10404f695c5492def3e0777f9bdf204a310024010200843d48318864775f0906310c818103018c415a06311084210842108419f0082950ee7e310013ebe520c4801c0801d00614832d8405a1021a2c2421084210840c64625334b92e4bb8fbb7fbb4fa5c9725d9fe764ba7407f14a9f8ba2e74b5f8e7c637086ee3e208d6318c20088022108320869010c21a4a100421004237f18c4376ff1046b1bb6fbb5f8c649abf190235808608d6318c2358023588024ebf080210802125d906323b4f882450c6308e000920320c601942100424190637808618de1080211fb06470c8ecfe20918320c960802318c034040120c831c40430c73f7e1080211eb08425884310c4311d3a1096210c4310c4624043608621886611116fc8321c635902842588421886253c6f11c42108641886611c421a06b1094b1886611ca21b4521c86b22140001d97c1303e3100000386f800da7e20845914e4f8ba29adf14bffb01fa29f88667c8bc3100000005323e204c8f8422c8a727c5313e29aff14bffcc0fa27f88657c78e80050000000a647c40000456d1f10202014109e6d9fe697e735ff397ff5fff44df98c9f920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_912 : wideChunk book at4 at5 0 912 48 0xfdfefdbf37be49bdf1840118403080211885800200c2018843206040c0040c00408062110800104421122fe04800080543f5f842028844084013a02c10562224010204244c800200300effd3f37be49bdf216607df9fe627df97e627c427e1f7dbf171fa7c01000000000a0004d080000014013420000000340230440008c27dff7d9f0906842106312085210b1191c5210a97e7f290b357e320889981f18c62210842108420c891919fcfe0080120014004e8f800102c0000000008c00004a0800000840008611d908841462211f97e7d7ca3114882c504b15047ddf421284226afd0840913421084210840d13192efcbe00800d0014004e8f800102c000000000941000023000000840008611d908419064190641906420c8323eef90afc7e340d0842084211442286bd214642bf1f942521461005042200829405304a5014c123085210c528e084410a42c48589185891657e1f290a42c08e2b489411047ddf4549644913294b12c205734b12c0b18e0ad6959fc3efbfe004def904518042100230803d40042323eef88002340118c42201a0201a103085b04621102118081100621df0c210044308c02209e42bc83a848112ca208c0221021180812112000de84410a42c48e2b8892bedf94859abf238ae224a44111357e4b22c89951407e58c4a52c4b12c632d7e50fedf85f67e6f7c937be308023084610042011520c621929c7c2418c43206040c0630b04818c44210842108b18ba0000210004a0800108002304000800108001004200082000c23323485214812c024610a41152021880010231380518462104631088108c040880322444463484214812d424610a411660218040008118ac008c4208c62110211808110064488864210230148119045488afafe5204b0191c5208a91112118c42204230102200c8911088214842c424610afabe021884210232b80518462104631088108c040880322443fe2101180b303e87d3f094420a1048890912104b0515412c5412c22a4489a021181011006898896423e8f9085890858848c215f3fc0431088210232d8011884118c42204230102200c89111884410a42dc862be0f9485811f37ca4291044548f97e523c8fa1282c4b0814a5734b12c0ad21985895251f818523e3f88c0580120280038142008c05800038142208c0581a039c40128c278202318ae030985290af8fe508c0840c241082420845211f27c25810962908f8be22a44449421180a110065771f1138e05906f93e20014000240380c2008c00000a01ce20094601c0610c4600920608c6200894211f1fc2120c8f8be2000081846418840200040342060cae00161190621102121060211c40b04019122218ace318df0fc8320c8c1ac8619c632122498c8c1a4861988320c8e1ac8919ca32c069298ad2388c6112a229454b400004200094100001094023040050000084001182008400104001847042708581084210842100421084213842110021084000805ac01210a10880f77f303e320842106c981f215f07c2303dffbdefbdcf91ed7e6f7e6afdec7c8e292627cb114c0fceefa1080bd3fa04f4be9105e4fde3fc4f03e913bef84230164f84401bbcfbb7f88fd42f7fe003d9f84071004102c0000420104211040108021080031970bdef80200000a00012080001182000001000460800b27e101c40008009d1f001a22804a081620800edbe12b34000000380f3f3ef77ef73e200140001e6fc0701c40509e058000380e278df13c0b02e6f80e713dbf88c0588b17c07118ceefeed7e035b0bdaf800f67e01004102c00004201042110401080010802018c6840003d8f800b93e17aff0804101c020004a000000084000bdc252142500c8380483121e47a3f2bd6f848410ca108480096052c4a52c4454908928440215da7c44ee10bd6f80200340000007080001182003cff80009d1f001422004a081600040069402304010840010400184ac42108408c08210b109185210ae4107008c4218463108812108420440191221e7084210860161421084210824448421805eafc216534fcc0f8601840212c1a18060069133bbe59abf0946842709c21084217abf0042709c2708421080c009c270ac2c118142be109c211512f802111cd3ebe1281b86c18ca320c832d46e2446c2446c239a47a7f20c83224651906f17e5290844a88e2112842108452446b131f2efe31084210c8a1ac4a188422906b13d4f8c4328de238ded2c04330a04ae103d3f84070014101c020004a000270002208000000001184000cf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_960 : wideChunk book at4 at5 0 960 48 0x1418f8c41cf6677e627e6b7e667de8fc75fc45c18fcc0f8e607c40014421073393f313f33bf2fff333ef43e3a7e34a10c18f8421084210842158421085600801907412fbe082ff04c9f81e7fc747f840694030416fc14f9209fc45014422bca0014a01940b4669efe697d133be897ff44ccfa1e77d039fe4e610c16f84210842108421584210856000400c82997c12fbe082bf04c9f81e6fc72ff84461829f0842b084210ac210802109c0000320a29f04bef825c7c16ffe0799f1c9fe1078427827f08421084e10000201c190514f825f7c134fe09a1f0412f8e3ff077400c0300c421940310860000801900c2e4bd44d7f965ffcb333e5797f28e2f8f8981f1880004c8f82647c211645393e2989f14d7f8a5ffe607de57c4383e3af04c8f833393fd999fa97f97ff793f1bff10d49111bd2ebe06000000005008c060000008961180c2804d9cb7f80e22b44d01cada90e83981f981f10b3393fd99df97ff999f7e5f1bdf139082906524cefd34f9483291084541fa10888d08421052a10543ca891104b21092a22522b080230a08fe07fc4300842102067c791ce4f8fa399df97ff97ff1cccf8c6efc7dc21823f08421085610842108561004210641d0507f825c7c1043e0993f1b7fe0fc85610842108c503fe158421584200ac210ac20105aefc201002acabaaa0ff81df81bf54c9f8daff09f602807033e4010a05948529519989f9a5f440bfa26b7d12ffe8519f4068f8f0c0cf842708561084210841904d1f83a0a0ff04b8f8145fc6cff833f18ec320c832386618e677c8320c832246944464ac4641cc73b2205fd04191c8310844915523ad8224a241605fc4604000a0ff000001004603012000f200900ac84013407120073a220a900c611844318443088030846219c943be49a5f2404fa25f7c92ffe4999f23c8f8f9815f9dff14eff8001050efce4ff601fe6b7e5ffe667de3fc5f40af844108422167b00bf2fbf027f327ef1bfc12f0442104221840210e877c7333e3989f1c01f965f7c72ffe378bf1a38c630882200c21184401842119c943be49a5f2406fa25f7c9023e4999f2586f8fe80108232408f940010c23201a20280121c8568861200821808a204e00107568140380a488a600000d028070088200260500074104013c0d13c076cb9f88ae588c03960024f8c6110440184211006108c43392877c934be480bf44bef925ffc901fe4789f1f300119203fc400002310c806800122c8568880120841a4040ac40010438208841108230880200e877c734be3999f1c00fa26b7c72ffe3783f1ad0842006020c8400c4220c8580df210b017e022865b008600c424122001084ab1f209442543f904620e65328843216037ca11106400444194082944211525296051006d0960512803514a51fd08642c05f942220c20088830810528841004b0290a9288a58145500d4508479c2109003004e409085214802b404508a9010c42c480188401884308004110441bc82d288822904418ca42904418ca121022114a5296ac7ca52cdf289a51bca58948e289451a4a4b14a4da111521485809f228b6218b121601fca42b49007e54912522088912007d0944d16a95ad295fffcaf2bfef95257f9fb3fbf987807f805fa69f2534f8c2008c2118401000622e10c9007e408885114401b42460c20084230840123080204230610c9003e408881004a2096a200da12306108c210048c20083984235610c857fff28444190041106109025108251006d295fefca250066284239610c857fdf28444190011106109025108a0295fefca2289401a8a108dba4284a3215fe7ca4084a3020812110528425804b0096052802428d1c631946468c891ac837d9fdfc6328c8d191635906b210839916349065621f29605390a465b446108d228872b1fd7e607c7303e210a9afe727fb33bf2ffefdff333efc3e2e3faf844318420cf65f7dfcfdfb7e64fdf7fe8b7c4e63184411844000c610880008494d7e49a5f23f8fa25f7c92ffe4999f23eef8f4843110afe3e508883184012c04418d05108012c0a200cc12c082296c108e984410a42c48a2c4862c4857eff290ad238af224a4411122591344ca87ebf2b5a5295e589631c131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_1008 : wideChunk book at4 at5 0 1008 48 0x842488c25886218869108c24884310c431121bfc461a4491886f508cb2400f886418d245e110b0dfe508c430802310c610902519020096052bc64288c01a8a486df004b0084844c6f80060180a014026800001806028022080c02806000c2201872b6d2ebe0695afffeca3e0135222c34f954c6360c83238662386470c6320c8a1a4891906419123490691a58586bf1b4affbe32161a7c8e49318622161afca110c64004831842409445014b0295e41006d090a23806a292c108fdc24004442c34f84240904408c61210a4b042729201004a5804a57fbf180201e9219fe607c7303e2108399c9fecd6fcbffcccfbebf912f8b68500c002084028845794002806502d199bdf9a5f44d7fa25ffd1333e87d3f4110f9098400c001884018843000801900b2e4b34be89aff2cbff96667cafa3e521ff1e9806300c8020c8085ff210432649333e4989f9adf9aff24bff91f37c843be3c300c60190032286400843264934be4999f44d6f925ffc8f97e421bf1b58c0328042180001084300c9924d2f925ffd135fe4999f23e4f9085fc6fc200042108401100219843000e200c791cd2f8e197c735fe497ff1cccf8c84fc7ec1c32f88c05800a5014001c02008c058000380431180b034020094038802300e72380c22f080200a300c4200c421800400c80597259a5f44d7f965ffcb333e57c7f2907f8fec63184412082200063088233844000424c92697c90c7e89aff24bff92667c8f8be41e10c4521618fca8b91041106308401110630900410821004258045000da12c0246144a00d452382127d8c2309441100031844119c2200021264934be4861f44d7f925ffc9333e47c3f1fb084861f000402166afc610a060188441848109030005830b004300621106001084128847104620d2503981f85ff0073393fd99df97ff999f7c1f20df12d087e010842cce4ff6677e177e667deffc827c49c2ef801083e00180101c40009a00000101c020002038802080e10046ce5837f823f04c0f92607c840e7b33bf2fff0b7f333ef7be40fe32a000000042df80210002700000041af84000800000000821f00400308001080014e8f8410108025040c284aa42108c0010a5e7e627fb2fbf093f327ef77e40be27b0006382df00043180021c0ffc0afb96f8010b3e44c2af88037f5f989fccc4ff66b7e677e147e11fe667e667dfa7dee7c80fc807cd0421859f08421085610842109c010cf4f84020641d04bef8215fc109fe0993f1fbfe10c855f0882108839ecbefc29fc26fcc9fbdbfcdcf89d851f004000020afc00000001342000000040ef80200395f8006000109fe284df1000230412f3e20094184bf0961e0000c0300147bf093f08fe2000e001806000e7100e2300060180039e06fc5027e2008b47c0612407731f973f12dfcfc4601e117c069e10fc421033393fd99df97ffa4df7b5f1f7f11d08610fc2108421084210ac210842b0842700400c83a097df0420f82917c0f67e3ebfc22bc97c1323f9999f9c9feccefcbffbd8f8f9f88ea607c20084399a3fece7fcb8fbd7f8f8fc1ff895991f000399c9feccefce3fcecfc1ef8f7f88983df008c100000050af8800134000000011820008c100042008413847b7c77400a0c7e607c7303e2190430e7b077f35bf2fff333ef5be3d7e32a100000041df802108027000000282008400000270000a08420000010080014e8f8410108025040c284a44eff801303e310013bfe108b229a5f15ddf8aa5fc52fff3ebef57e21e7f1d708c211042c0842400420c83a0839f0523f825c7c0f53e4e0bea4888d3975f0300000000111823018000005208c0608a2680e22b44d01cad80f9c1323e0cce4fcccfcc4fccefcbffbd3f8f2f891a3981f981f10b3457f457f33bf2fff333efcfe3c7e29e00046141bf8873bbe2000400419f8f23a2bf1d15f8e677e5ffe5ffc7333e31e1f20d837f08421084210842700433d3e0c82c77c12fbe0971f041af8264fc777f83d300c0320080833f20c82193249c9f24c4fcd6fcd7f925ffc8b37e412bf1cd833f084e109c219e9f0842108320a2ff0517f8273fc12e3e0599f1dbfe0ea8004200000108021000000282108000080e200052080e21004a0816008e5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_1056 : wideChunk book at4 at5 0 1056 48 0x108801000000040b00a26fc20080000800dd7e30094000c200884342138421084210ac010ace10ac270844b899f0842b08421380060acedd3e10b022598211006b092f84e109c21084215802159c2109c2112c2709c2109c213af4032c2b08422584211006b0919a00000000201040c1645d14cef8a71fc535be49d9f156cf8bdc0000010418fb73f8a607c42080e2c8ba299df14e3f8a25fe667e767c44bbe3dec000000018a25fc4601c07000073800202c46300e001c001084601c0682ff6e5f00980118c200a747c0c1a40b2cd001b8fc421040716454f7e299df14e3f8a627c93b3e2259f1830416fb70f8a09fc42080e2c8a9efc533be29c7f144afcccfcecf88957c73d800000003144af88c0380e0000e700040588c6000c000842300e03415fb6ff80556be0118c200a7efc0c1d80b2cf8802008401414fc13f8062013249a5f24cefcbffce3f92767c96d3e4251f1e300020000200803c8e697c733be39c7f24ecf8e627c649be2f30800004001884000b229a5f14cef8a937c538fe39d9f1124f8c780011842000440086610c00388031e47313e3893f1cd7f925ffc7333e3245f1f107127e2301600000039802008c05a80700002188c0581a01004a01c4011807391c06112c491180b00120480001c0023016c01d2000042308c0581e01884a01c421280c1986b22104001884101c02c8ba29aff1448f8a71fc73b3e2241f163600000000c5123e2300e0380003800202c4601c00000e2108c0380c01004601c40128071a40b2638000041303e2104071645d14d7f8a71fc511ff37bf3b3e223ff19b600000000c511fe2300e03800039c001016231807000001084601c06008023184014e8f80e348164f288bf0084204c8f833d999fa97f9c7f88df999f23df155002237c01000c008421000200444f804000a81fc20384070000208006080000816309128510fe3102647c791cd2f8e767c752ff2fff38fe3a4df191cf8c984000842100440086610c0200c791cd2f8e937c752fe497ff1cccf8c8dfc77445f80510fe2100399c9feccefcbffc42fcccf919f8a8c45f8421084210842b0842b0840109c00c83a097df0444f8220fc1327e45ffc1f910fe10856108421004200641d04bef825c7c1103e0a45f22dfaaff1b3088216a4290ae218b10be5810a4290a922508aa2a42921e7d0944cb12c0b0295cd294af2aaa574705494a885f00400883f0001103e0100023040b00020000460840100820084000042308fd8008001034000004a08160082000002108c010042000021185611a10842108421084213842109c21084270c0afb3efceff80143be0e821d7c12fbe09c7f043ffcccfcecf9468800143ff8800118010840138800102ad7c000086f000e1088620005027ecf7e100813ebe3108c22790840088000880100033bff3bfe11d0ef8e697c70e7e397df97ff9c7f1cecf8e937c85e30082008003104671040300c6b012877c9d2438fa25f7c92ffe487df24ccf8f88008c90fbe20000108c42201a000065b000b09002110240b0601002324c43be800500070100233e65fc070000001c02188c0380075100253c0038862300e45408fb3bf804630944494784200842108021084215842008020c83a097df055af821efc1343e2e0e188023040087bf00003000460816000402008c1080020800cebe108000080211f10849109221886910d223884210c435886611882188e61a5c310c46198522407f886911c66312ac601040100c4119c600800300c6b012877c934be486ff44bef925ffc90f3e4999f211003243cf8800004621100d0100d00cb0efe002c2120042204241804008c8910fa98df000c0028066d0a013400000c00280611040000c0500c2202ad2b6037d99fc0248205b01a0834452918c6c1906470c8e1988e18c64191432246920c8320d2448d239b8b017e32586d214892388e712ac6360c83199c470c6320c832246920c832246448d234b0b013e32586d21484711247111c03000602c0000c0230010ebe030e1cfc4912406018c001842100c00184201cd00fecbbe0100432710840143af8822108421242230022a1ff1084212423008500becb7e3080223d34f8c60118033004d004212a38864873f204631040123063104a32534fd34f8820090012306200cc1130211eb24461084b10c4310d22118492438f88c34892210c434a8621886211964803f10c831912c422161c7ca1188630802410c21204a308de0096052bc64288c01a8a39802108fd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_1104 : wideChunk book at4 at5 0 1104 48 0x8800146ff88010002b08441100001080200805fbe0102377c021a4509bee7be21ac400521f8c42118a14210051b7e208addfc4210842b0440088c21080000a12fdcefc234806a0cdef8c235880230401267384213842109c4b30421584210842b12c2109c210840038567d042c089660844018487c6cf806000a747c20384001004a084210800108020018200002208d48863104210880158c020884310e8f7e777c2200c0204fcf906318d2302c7540700020580001092001c4112c421086210c4348046084211000100802849f737f0881303e3108c227f0962109628d7f10d22309621096b1c56f8c4b1a5423084b1c46f8c50ffe3488d0b7ee9bf08fee6be21b0434a8b6fc51abf357f1a7ee1a633fe8349d6a357c40100421084300802100401092310c433000254def80401991a7e008000000c00000208000000200468f800e63e2008601004a2046fe21c67f8c4300e337c6318463208401ac02188421c22fb97f840a18842300337be4100615924c7087e014c0f8059eccefce3fc65fcecfd26f945f8a58cbf0040101c000000208400000200420f80003040010053a3e1100023040c2048142cf88028bff109c97c01cce4ff6677e5ffe327e667ca27c5ec3193e008010afe101c008bdf008001182058001080e0008c108401001c8fc21080000806124f0850b3e210e2efc4310842101c97c03c8e727c7d1ccefc63fd86f8e667c650be40218c7f00400857f080e0045cf8040009a102c00084070004a084200800e47e10840102c612458c63180860462f8c648b7f190235808608d6318c23580860880183ff004200800412167c40991f066667fb33bf38ff187f333e4ffe2670881303e20073da47f9a7f8c1f993f27df8c5f135187e0080109fe08c1f000540fe0080001042008006080000816308d68428bff8bbf1884204c8f8f239d9f1f4733bf2fff38fe3a4df193df8dd84317fe10842b08561084210cf4f840108400c83a097df04b8f822f7c148be4f3f55fe45e15842108423145df8561085610802b0842100833d3e1008015655d54befc5cfd46faa917c9dfeabfca26318c6308c235883303e008499274948ff2e3f34fe4a45f213af922dfc72c22004002fff080e000c001182058001080e0008c108401001c67c2108000080e0090c84210042603e1084410842108420c8268fc1d04e7f822cfc116be2e0dd844008005ffe101c00180026840b0002101c0012821080200459f84210040b10481421004210842b08421084c07c0108000c83a097df04d3f822c7c148be2e0ec8801000bf7c000458f8002684210800108020038af840000441199096212c42208691184b5884258c6312c691196299df10c6c188cbd08cb83bf713f10c43488c41126afc8e1a5341a4b9e00006000000182014c0f884101c5914d2f8a677c538fe28aff999f9d9f1139f900c515fe2326803800000002008c901c0039c0010846300e03004c008c610053a3e038d2bd0164ae110429185215c4316297ca461604290a92251522085243ef952899625814b02b9a5295e5540ae8e0a929506e1180b0000000043588c0580000120302ce0839f00862500e2209403914458fe8abf00840991f066667e627e677e71fe2b7e667c9bfc57456f80200001153e0100029d1f080e0080000004108020018200002058c23ba10a29fc621086204c8f8f239d9f1cc4f8e6bfe5ffe71fc749be326df1c5157e01453f88400e6727fb33bf2fff14bf333e4d7e2a218abf0842b084210842158422084e00641d04bef822a7c1147e0993f267fe0f78629fc210ac21584210842108400c83a097df04b8f82287c148be4cbfc1d18a5f004008a3f0001143e0100023040b0002038400118210040108000084611f3800008c20584000845917452fbe29a7f1522f938289ff16b804608000044ff8083008c102c000046b008c1004000840100465e0000608000000c1001bd7c42104071645d14cef8a71fc513be49d9f1131f8f4c513be232680380000000212c46500e001d600084232807018cde7e01004658802500e34ac0b26108491084410d223096210863188cb1a4461096318d82308cb4378f88621a44d208961486948d24d211002102c0102c000004d080e100021000030002108001001bbfc200002210f7840200400304010800018400000200092108001001bb7c200002210d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_1152 : wideChunk book at4 at5 0 1152 21 0xc000000018000000030410cfeecbe2981f1082038b22e8a677c538fe28f1f999f9d9f1158f929c0000201084101c59174535fe29c7f1477fcdefcecf88abfc614021082038b22e8a6bfc538fe28edf999f9d9f1156f8acd4318ca338c9a60c634bafaa5bfcc94a4ca3252936a18fdd7fda9325c38f00000080232680380000180600842300e00000738c02340001084601c8a008cb1286922da86319a671934c18d2ebea96ff32529328c94a4d317f0c3eeb7ed4992e1d38c634cbfaa5bfcc94a4c6328ce31b545192949a6afdd67da96a5c352000468ebf10e777c4000010bfe3c8ec27c7d1ccefcbffce3f8e667c6557e3c610822008225c65fc61f8c421bc420896210d2008040142efba7f8440a03f18846110b842100421084210856109c010641d04bef8269fc11b3e09a1f170694210042192df88421084910066088420005363f413e30066c7c6310066008c0088442b8ebf00e607c42167b33bf38ff1aff333f333e543e29609fc0072df9f9f9bdf0e7b33bf38ff1c7f3b3f1d3e52be2e63a7c023040000000825f00002304000000230400727f10053f7e0002827c5487e012840108270949f947a167c13f3e0cf6677e667e71fe387e667ca47c4b421084210842109c21084210c2afba2fcdef80167fe0e82677c11cbe09c7f046ffcccfcecf9288421004210842b084210842603e00840008320e825f7c134fe08ddf0473f8b83ee108028e5f104421084248440198221080000a14fdd0fc23480223d21f8c23588023040111c2126508421004210842895f108690084200802851f741f188698e3f8e1f18051bff407f313e2146df889be8e3f00400000000180010400000060040072bf1004200a747c22188c10326f7c241a387c010000000002080000040084ff0080014e8f8006100400816308df = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 1173 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_48)) (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_144))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_192) (wideChunkSafe sound5 g4_240)) (appendSafe (wideChunkSafe sound5 g4_288) (wideChunkSafe sound5 g4_336)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_384) (wideChunkSafe sound5 g4_432)) (appendSafe (wideChunkSafe sound5 g4_480) (wideChunkSafe sound5 g4_528))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_576) (wideChunkSafe sound5 g4_624)) (appendSafe (wideChunkSafe sound5 g4_672) (wideChunkSafe sound5 g4_720))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_768) (wideChunkSafe sound5 g4_816)) (appendSafe (wideChunkSafe sound5 g4_864) (wideChunkSafe sound5 g4_912))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_960) (wideChunkSafe sound5 g4_1008)) (appendSafe (wideChunkSafe sound5 g4_1056) (wideChunkSafe sound5 g4_1104)))) (wideChunkSafe sound5 g4_1152)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1173
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 48 0x631a46918c8320c92f7e39cbdf8abf925efe807c557c731a46e18c54fc8320c8c1ac8a1af771a492f7f1c0dc464672fc7e4d08a74ddf8fce995fdcc7f8c92f7f31fe32307e2287ed8a8fec92f7e398df24bcf8e637c8c24c6f914498df5cf4a210c4521453fca814df214a220c652148545ca545c45791111152544b4f88831ec131be5d96e2114a5294bc289a51bca5a49f2925efca2514692925efcf7e320d0540a5fa36293e541465210001010519484006637cbb0cc6f8c680200840112d3e01cc44f011493e825908b80ad40de223d0598ff411c82c4a5e1e48424c7fd00fd95f92bb41485969f248a9218a4b4c7f8a3f9204814517ca42b4962a4892926e7cb5240b2d3f5985f24bdfc272fcbeacc2f91331ff32be598ff969fd9372d3e497bfda77e2cc7feee56b4a598ff2cc7f965a7cae2cc7faa74fd7b52a0a82a2f387f527e58a2e58a225720b1b8a1fa0507d05454b044e6f9628895c82bf65dcc6f9663ff739be598ffdcc7fee5efd05e22a8aa2f745908bd6617d17acc2fa2d245af30fe8ba2d1c22e9bb9d6745d196ff9a9f9f3f7522e8bb12dbe27fe27be277e273ee8cb9fba5afe2e8ba826ff2f7f31ff2e7ee995f98ff7465eff97985fb4c5fdc18fef196dfbc65b7e5dfe717e32eff1c4b7fc711983f4e54c4f14c4f1d84f1bed30fe263e6e7c6fb09af898f96ff13de213c42189e37894f131f1bec243e2508531244320d6260cc26084340d6250cc250e0238da23960268da5057f44b3c4f14c4f1cbdf89e37da61fc507f06fb099f8a0f96ff109e27cc4278c4f1bc4a7897f8df611ff12842108641ac4a1984a108681ac4a198521bc471bc472d44d1c8a0abe882a5cfd5373f299ff571b30bea973f8cc2faa5bfdf2dff30fea9bbf5098fb660fd425fed983f54b7fbe61fd52dfef96ff987f113f54b7fb4417daa786dfbd5254c25fdea99bf7b5f104ff49deff3e6fbbed30ff3cbe25bf3103f9bec1b3f60c9f7861fda627df58bfe7cbdf84afda61fde0fff6989f7cddfda61fe7307f6987f9cc1fdc1afe7307f6987fb826fa0a95f894f893f892fcc1fcb7f891fcb7fcc3f889ff043fc407c3bfc39fc387c35fc2f7c2d7c2bfc28fc277c24fc1efe6efc1cfe61fe60fe61fc187c12fcf17cf1fbc487e7367ef11ff9cd9fbe61fed3cbef987fb4f2fbe5bfe61fc44fe61fff37da747ecfb4bafbe5cffcf97bfa31fb3ed2ebfe11dfb4ed2ebf398bf987f9effbced2ebf7a39f7cb7fcb7fa6497bf0fdf97bfb4c7f86afcc7ff2d373f31fe177f60b3f98ffb506fda807c247e63fe797edc98ff079fb4f1fcc7fd06fcc7fcf2fcbdfcd9fcc7fcf2fcbdfcd9fcc7fcbdfcf2fce1fcfffcbdfcd9fcc7fcf2fce1f82ffcc7fce1fda61fe61fc46fd81437c3efc3b7c397e7ffc34fc31fc307e797c467c2b7c287e7ffc23fe797c1f7e797c45fe797e6cfe797e6cfc457eab7e6cfe797e7ffe61fe627c44fceec21085313e6223e210c43989b310ff1ce5efc437c4d17bc2488651ac4d1984d1087b1ac4d1984d14c4f7885f8ec5109f1aed337e26bc41fc66b4baf89af9bbf1d4471c847454521c90093e95a789e214c42108621f0420be207e203e30fff0fdf0fbf14bcf883e7c3dfc3d7c4f0f3f9cdf0f1f88d76a2df171f2efe335a61fc543fefa1ff17bc2178619fe19be358a6e7fd373e334bdfcbcf8a87fc421845f844f8d62e0cc2071f1f0471cbcf88e0d3fc1516f8e5e7c177c11fdb6424884213c5313c621cc4d9877f8e72f7e1dbe26892213d21c7e32865f8d628266e7c6674cbf8a020abf10a620ebf1843f8d6268cc268ea23ce62fc72b4bcf88e3b22e35da66fc529cc1f8cd6975f14a61d3e8a8a43920117d62cf13c42108421886f129e1cfe37d8397c4a1784f1c2d30fe23be5cfc6db4bcf88ef973f10bc27a438fc641ac4c1984c1092340d6250cc250e0ee08e3688ef973f2c04d1b4a087e8db18c6319064b0df6987f2586fb070f92d31ff3ffe378c6319663fe737c8c1c08a1c063a43faeff25861bff60ddf2306f2286f2546b2486b45473249139be465a66fc739cc1f9156975f1ce7307e9a63c8f210a4290a42cf5f9036fc367c35fcb3a3e1abe1a7e4979f0d1ff1225b91e585f8463e5cfcadb4bcf9191a1ff2867f866f9432fc8598ff9cdf2c08c2b48c0a5f24def842f966e7c9c2cbcf901bfcb02c0ad2c0b02d16f95a503ff5c58c6318c832586fb064f92c37da61fc9698ff0c7f1bc6318c851bd417fe44cc6fccaf8de31936460de4b0c317c891bc951ac961cc93199151cc9645c9345c6f7d0ffa0e9e2788421084310de253c30fc6fb060f8942989e2989e5b89e37da5d7c42f09221906f505ff8de263e87fc421a06f1286f1286f1346f134b01346d281ef9edc6318c64192c37d82f7c9698ff0bbf1bc961bc6397bf1b864291531bf377e378df5975f18c9b2286f2246f2587e2486624c6625873b05cfa2439926805bf259016fe37be6e7d174f7cc3f89e21084210c437894f0b5f1bec167e250a62789f30b1f13c762446fb4cdf884210c837898f9b9f1beb2ebe210d037894378943789a3789a5809a3696280a1084210a627fa61fc621f852f057f8fd41be15be2908420abf10a620a9ff053f8c297c6b14866150ff8bc91ec207c6b14b4f8cc2969f1fa5eff8238fc23fa67fc72f7fbb8d7699bf14b4fce60fc66b4baf8a5a7e7307fb98df14b4f8e5a7f6077ec26109e278842124621bc4a7851f8df60a1f1284f784ff89e2108491906b128661286fb4c3f88ef973f1bed2f3e23be5cfc5e48f635894330943788ef973f1bdd2f3e23960268da5039f48d8c6318c832586f97bf987f24bdf8e72f7e13be497bfa01f9fff1cc6318e90fe6f7c96184dfcbdf84cf9183991439ebf18f779cdf2307e2287e24bdf8d6497bf1af731be3f125a7f739be465a66fc7e9cc1f9156975f1fa7307eb3368dbd0fda368da374f3e8097f095f093fdd18f848f847fa25e7c237de88ec22fc227c21fd15dfe10bfbe226e7f72f3e8a1ffddf6fdcc6fde6e7f7c7f372d3f6979fd841fcc7f81afec207f7bbce6fee637f7cdcb4fec1b7f7cdcc6fee5e7f731bfb98dfdd16fee5a7f6067ed76109e27884210c437894f07ff1bec0fbe2509e27884210c8378943789427ce61fc4f2dc4f1bed32fe210f63f2a74fc6f14b4fbe60fc6f1346f134bc1346f2818fa03c6318c64192c37d81efc9698ff079f1bc961bc6318c852286f2246f2586f18c9b22a1397e378fcc9d3f25866258662587344b4f8e64f20167c96403bf8defe1f9a52a6efe84fc1d7d52dff2d3f26abd27aa66fe6efc1cfd52e7eaa1ff6838fb54f06ff7aa6e7db307ea973ff4c2fcbdf81afbe6efe65fe5a7d5e06df7cddfcb4fcc1fbdb397f31ff2d3f45be96e95054150545cb1b835fa2c57de61fd179c3faadf2c500d3e82a0a8a9608b1419fd132b765ded131be5e22db065f478b31fe8aa2a89a248bca617d139cc1fa2e8bdc18fd0e52a0a82a27387f367e57a0a8b9637061f45e70fc17fcb1402efa0a8996282a2e59b9f402df963b2efc598ffded172f100b3e598ff45d1345d1745d1745ef30be8ba2f3983f45ed307e91a63fc15fee0abf78de60fc14fc147e32dff78de209fe09be097e093e08fe08be087e083f317f1a1ff9cdf03ffb81efcdcf81df81cf81bfccffcc7f81afce6f819fdc0c7f97985fbcc5fdf97bcc3fcc1fde61fef307eaa75b2d3ed94bafb6926d9b3983f9b3f9017fca5d7db49366f9b65a7e65fdb4969f6f9f36ce5fcf12975fbcc1fcc1fce53b183f016ffa657e78f4e5efed2f7f397bf9d0dfcdafcf1437f3a0dfb4bdfce5efe86fe5efe5b7fd32bf2f7f2dbfe9b3f9c3f9b3f9b3f97bff4bdffa63ffd2f7f31ff3983f983f44908421080202ff10c0b7c021015f88491088308d6112c033044b1084210422969f00cc110820000234844700d2111c42084010840134bce97bf745d17465b7e6a7ec053f1745d1c3808fe2e98ff97bf98ff7470e01df8ba657ee033f68cb6fda60fe368e232dbf196df96df35331fe04ff78de378de5b7e2043f78d0bfd00fd0bfc6f1bcb6fc406fef403f387f55bf31ff798ffbcd4fcc7fcd9fde70fef353f307f7bc65b7e5b7ef353f353f433e82210841900a7c6222485027f1812f90859cdf210b1091832b864710b1011442102123063200ff88b31fe008c6310c05fc21208402018212884230e6691a46318c8320c8e1a5c047e4744087c691a46e25c692446e24232dbe35a65afc8d7506b74b5f8c603fe488c9119211977f1ac8d1add2d7e41906460d2450d25015f19203811a381184711447268c6348d2319064191c34b8077c8e880df8d2348dc3190641918359143592e349223711919cbf1a534229d41a5d2d7e4191e3231b2efe349143f3a61fca027e324bdf8e637c8e1cc6f9184711447269a541505415172c6e033e8b15f7987f45e70feab7cb1400bfa0a82a2a5822c5015f44cadd977b44c6f9788b1404fd1e2cc7fa2a8aa2e89d9134491545db30be8ba2f1c226f96ff45d17bcc2fa5de74bdfba2e8cb6fcd4fd0cfc5d196df9a9fb008fc5d196ff7622e8ba63fe5efe63fe6efdd32bf31fee8ba657ee017f6975fb802fda36987f8cb6fe0ed4c7f807fde37987f8cb6fde378cdcfde342ff403f42ff3c7f19d7fa17f8de37a01f9c3f009f98ff995f9c3f003f98ffbcc7fde70fef353f353f79a9fbcc3fdef196df96df447084115e220c8023e42807f8c037c822bc64710b39be409601230056848c210822bc611925efc0568c4308c03007f1000f84601908c2044c20d473295054150f2a50545cb1b805fa2f387e013e58a001fd162a1e5720a8a966e7d122c76597bfdbcb2f7fb2a2e5e225e7cb31fe8ba2c8ac65b7d1744917b4c2fa2f7987f445158cbbfa2e998bf449d845e32dbe8aa2b3985f44ad307e8aadfa54150544e70fe6cfcaf415172c6e00be8bce1f801f9628001f415132c505454b373e89163b2efc598ffded172f11493e598ff45d13455174491745ef30be8aa2ef96ff449d2dfe8ba45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 48 0x421084298802227f10c897c0210842110df8422500660884210ab67c2000042e3e157e11a420088e213c4221df1902358052d3e019802223f190235805200cc0128210050ec91244912442108621a4464910f8d2e21ff11849124443be2492737c6e1add2d7e25a65afc667504b4cb5f892248886fc491906f8e5efc6b74b5f8969997f199d412d343fe210c63588c3308c2dfe153e21f0471a4472304c1a88c5af294a5e9725d32be9975f995f219f74cafcebf90bfa65d7d29215f4909fd9d2d7e9975f75136fbeff3a5efdd2d7e9997f751332fe2dbe14ffe97bfe2667fdd32bfe99ff98ff9cbf7ce5fba6efe63fe72fd41e31d8621886423e32107f88631906f90410802318c411004218821004a4191c21905f848c10e6022843484200846b109a019842969f3578c6a1a8632952f7ea4ccbfcdaf9a92ebe413e6a18ca524817d2697bf997f96df9c1f351383525a7e65fea27fde49a67fc5afc28fdaf33e5efce3ce2657c81fd384a5ef7101fb92e4d00fcdafcd4fceafa70e9b5f96df9d5f4e1d2dbe99b5fa1bf9b5fb59fa0dfa0df725c9169f0a1f9ba6e9d00fcdd403e9997f997f41f294a5ef73dd84d30413eec4b6f903fa6894bdee73a5afd3475134f265efdce96bf4d1d44ccbf8b3f84ffcdd32bf398bfb4bcfa662fe3c9cbbfda5e7e32efe7d210c6310c817c64203f10c6403e3124432882497bf088e01bc2360c6e18c4108023238632382358c8e08d63184401102100421004d04a529f2663fe657d2e995f4d1d32bf3afe948fffa6737ecec247e7dc97fa5efe61fe6efdc9997f9cdf165ff3a657fd307eef3a63fdd87cddfcb7fcf8f9e4e70fefbaaa7e63fe32dbeea99f8ba2eb506fd00fcf2fcf1fc5d174ebfd54fcfffd06fc675fe837e6cfe807dd1a0dfa17fb4685fe32dbf6987f8cb6fda61fdd32bf32be85f18c6218863ffe320fef886318c4108d2022823190411004218821004a4191c218fdf848c10d202284397bf0840108d62148033084d3552449109221084310d223247e7c69754cf88c2489221f7f124939be370d6e96bf12d32d7e333a825a65afc49108492568f8c6b12d332fe333a825884318d6230cc234def8b1f887c11c6911c8c1306a23141ca5332be9a7932f7e9725d32bf3afe9a270f1f5f70f6fb92e4cc7f8f3fa68ec26657e5effd2f7f30ff377ee4ccbfcc7f8b0fbdcf738d4f61d2dbf61f3f88f5fc5d1745d42fe3cbeec466a7dd88cb6fba75fe807e837e807e797e78fe2e8d06fd0bf8affda368d0bfc6318ba657e657ce2e31884310c7d7c641f3f1086918dc3e3e31907bfc61230235808a08d621a46318c211ac0450478fc41230225806a08d6319022008577c2100421004ece31086218f6f8c83d7e218c7a7c4348c6324bdf8c248046b011a11ac4318c61080251048c089801a82360c411004408401084013374a82a0a8795282a2e58dc79fd179c3f1e5f2c503c7e8b150f2b905454b373e89163bdcbdfedfb97bfdcbdf95131be5e225a7cb31fe8ba2c8ac65b7d131be8922637ed30be8bde61fd1645632efe8ba65d7d1274b7fa2f6987f45515449155e38c6a1a86a194671934c1a86a18ca32529a1b4d983f351d2dbe6a2698519294d0d33ff49eff14ff07ff6a68699ff4d1d50fe632709c252f4b9ce4d1c99cd9fa7119a9f4e1d2dbe9c3d2e73b12dfee4e0537c1f7e6e4cbafba717ba29a52627cb04a5384bd314bb12dbeec26894bd2e7392ec268f4b9c9997f96bf14bf07bf9b92ec2665fdd176232dbe51b9d674631745d196df762ce8c6330beec45d2dbe293e0f3f2f7f19d7f7465efe32dbee9b5fbda378cb6fde6a7dd8c3b188cb6fc65b7cd65292ebe3c3f2dff4c4cafe292ebf3fbf2dff427f89b5fc52887e707e84fe7f7e6d7e6d7f14b2bf075fa3bfc4bafcebfcb7f98cd6b5443f4a3f33ff317f2d7f317f32bf317fad4cff8eff8ecf8ebfd25d7e72ff532ff32ff3a7f33ff32ff32fe28fe0e7f397e64f00c00180630f0f8160018001004039877fc073680b34b5f80777c0618edf892232680300e6d0160318003084201cd33fe0979f01c4c12c4630002108c030a2f838f804038c08b7014a96ff030000000a018401016a1d9f01cd2e7e0600c0018c21880b34b5f82a038147973f019541406c128c000140308625014568040809237892059a67fc80405806000063500b000001004039875fc0c350073680634cbf80c333a803092039b4038160018063084201c1001c4c1304630002108c031140100e301d682a0a244c4578d0e1152545c2581503abe12c0a52884311525214747ca8a07f2208220c610802220c612008210420084b008a001b4258048c289401a8a471f1a541448f08af1a25efc45495170960540e9f84b529505108622a4a428e7f9515cfe4110630840111063090081082100425a845500e412d4246144a00d45238fb48120898df240b5240b1acc2f9150973f2bab2efe4347458dc931fe41d1f2dc839fe5b92256de60fc8a8cb7f9537c10d1a1637afdf244a36be5215a4715244948822244b2128994962b5a5295e5895258bb0a3a9765415172bd112a5179c3f9fff40d9fa0a899628715c8b945ffd1313e58ecbbf1663ff6edcbdfa2e514ff44c4f9663fd139a2e8ba2e8ba2f7019f45e7307e8bda61fd17bd43fa2f196df45df2dfe8bbb08bc65b7d54737c72fc727c71fef1b8e2fc65bfef2dbf1a5ebf7e7ffc6ffc6c7c67fc667e737c657e2323f39bf818bf187f17bf88baf8b5fce6f8b2fcc7f8b0fce6fccaf8adf8abf8a5fcc7f8a3fde60fe60fef7bcc3fdc017ef8b8a1fcb6f89ffadcd8d7fed1b97bf45f714477387e89b9fd8bcfa2fb455efa2af7e837d142ff57bf1abdfa01fdce1fa39b149f450bfeeaf7f72f7f2f7fb9c3fdce1fee70ff7387fbdce1fee70fe70fe7fff7387f2f7f367fb9c3f98ff9e5fdce1fce1f801fee63ff7387fb9c3fbcd4fee70fed30ffb9c3f8cb6fee70fef353fb8eee8bdc70fdf76f7c6b7c677c65feaa7e7ffee31ff553f2dbf40fe30bf387e2fbf387f40fe2e7e2d3f553f3fff42fe2bff553f3aff603e2abf387e29bf387f603f387f367f367f387f387f387f387f3fff387f55bf387f367f387f3cbf387f3fff387f353f387f30ff387f2dbf387f353f7989fafdf6ef0540e0f8843120a81bff46c6f7cbbd904518c210044518c250150528ddf891329663fc6870ca373e1454a51b7f022452cc7f88410802145422a80720a2a1231025006a4104f7d19d2a04218aa07c6d7c6cfc6c7e6c7c6bfc6b7e5e7c6afc6a7c69fca34bf487f39be347e588d0fd21fce6f8cae0a2e12c008b84b0def6218df18c627c60fc21dcdcf8372f3e110aef8c62b3e2a7e1e00517c4208401080bff022a7df00e5e7c2003f493e12328b7c4a00d4283e413bf6e704828843120a819ff46c677ca42926228ca888424a80b2d3e1171f40cdf88a3204a02884108aa01c82345908b8d0e422e145508b8112422e145422a80720a2a12d5029006d4144e7d21d2884311485199f2a065fc9b29517115e145425801120961b2926220c6108024110630900411425804012c0258045000da12c0246144a00d45238e8c21084214c4f18873136632be39cbdfcfff89a2108432ba737c6b140661404214c4327f487f5dfe3589a3309a3b0a731d4471c8471d916be06bb4cdf8a53983f19ad2ebe294e60fd151487244e6fa708f23c84290a4290b123a2323e58dc63fc8e478912dc8f2c2fc231f2e7e56da61fc8c8cbbf94637ca42b88581185691882210589385979f258b02c0ad2c0b02c4ad2c5095294841948518bf2a281fc9b2a0a545c8588515096004482580c4fa0a89cdf21511084019bdf210612008528420084b0096002b4258048c291c0228a471e8d2348c6319064191c34b861fc8e88c2f8d2348dc5b8d24747037121196df1ad3a235d2dfe35ba5afc63183f2c4647446480d6468d641906460d2450d25181f29203811a38118481144824da510862290a2ffe540bef9105414a8b88af222222a4a896c8220c6505ca12c04418c2401042294a50960513403694b493e1230a25006a291c70f190682a05efd1b179f2a0bb28ca4200331be5286a329080288a8d8c60008084205dfc08900721126044904b2117016481bc447a0b1411c82c4a581d782eee210c5b46c5d7f757be2e7e8171f40b7fec5b7c48190210076416c7bdcc7f8760d8841df0200ee637c7b97bfda2e3dbb68b8515da2e044b68b87731be114c6f8072d3e1dcc6f84b0d8a5a7c03969fd944dfd4f529042188a428b5f9502d3e429459fca411063084012a2e22bca8b84b02a25e7c2586c82d8c612008228425800b2f3e10960114c6f806d096637c248144d00d4524bdfa1884210842989e310fc2978597c7ea0df9fff148421085310b1fd21fcdef8d6290cc29ebf1087b97bf9cdf1ac52d3e330a5a7c72f7e29f87e11c7e11c72f7fb97bfbe06bb4cdf8a5a7e7307e335a5d7c52d3f3983fdcc6f8a5a7c72d3fb9cdf5e9084791e52148521663fc9698ff161f2cc7fd0bf8aff92c47922515df290a42c09373e5692c5b91e598dfbcdcf918f9cbf2cb4fda61fc8c98ff9cbfdef76d96637c9c2cb4f925efcb02cc6f95a598df2c0b31fe569663fd5bd2ed041ed1b15bfdd5efd80fa0a5159faeff41061080282ed17d9663fc2898dfd978044b4fecb31ffbdee737f7bdcc7f8760def6108021dcc6f87731be0dcb4f87731be12336497bf0115b24bdfa6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 48 0x78a2ffd32bf3c7a72f7f797bf9cbdfce86fe6d7e736bf437f3a0dfa17f97bf9cbdfd0df954fce1fcd9fcd4fceaffa6cfe5efe5b7e789c3f9b3f9fff115ff4bdffa657e5efe6cfe5b7e70ffd2f7f387f3983f983f53f31fe513f78de61fe32dbf78de378d0bfd00fd0bfcf1fc675fe85fe378de807e70fe7ffe63fe6cfe70fe7ffe63fef31ff79c3fbcd4fc717bcc3fde6a7e5b7e32dbf2dbe86294997fa4b7fd25b7e92ebe50ff2dff4c63149bbf997f995f995fc4cbf953fd7ef889fcc1fe260ff12dbe5465294bd2e4bb09a60a77dd896df2a5f4d129995f7cc3fa5ce74b5fa68ea268f4b9ce96bf4d1d44ccbf8e0f888fcddc4ccffbb0999ff8cbbfbe5dfdd2dff1977f3fda5d7cc631a5d7cd4975f29df51ac64cbafccaf9a65fe65fd5377e64bd265192f49a67fd52dfed2a1f4e1f32be9c1a5cfe9443e37fe21ff2499363a3336bf36bef9e3f4bace4b92f4bace4b92f987f994ffba5b7ed3afee96df4cbafe0a6fdd2dbe9975fc151f8def886ff9c977a63fdee98ff4cbafcbaf9de842489221084310de253ca87c6fb14ff89424bf024885e13d221906b1286612849124af8e04f1c1d811d32e7e36bb023a65cfc5310c83589433094578ddf885f887011c6d11cb01406d2c12b631a86a50a77cc6519264d30537e6d1b4696bf31a65fd52dfe64a534368da3515377e6973f74bbf9a5afd34a28c94a68699ff1b7f107f6a686985f4d1d83d78fa01972d7e0380cb99bf01c0b028071b0071192031a8031a80300c6975f018060280612406119250fe0300a07c061cd5f8922480c03180030842480001084038daf882f804010d1dc91244248842110434b8a67c44ffe2492737c6e1a5d8119341a5d81193412522124631a4464ccbf8d2e995f1184218c69118691186cfc40fc43488c3488c4029f128692543fa2cc52fe6a18d2ebe6328c52be64943ff0a17c9f7cd426ff269f267fc2706a1a65fe65fd46253f4920fa6657cca3247d7d261dff1b1f101f02ff4992023e78e4a7024a70248929995f1244913c491b8491b8464943f889efc492503f8dc37092333a823a7424a44248c631246611d3a10863188661192527f363e1ffe21886611c821988c118c8e7279f1b8b52be4891d196df1a5d823a32dbe34bb0488dc3738637108470d2e9b5f23a33afe34906e18c84238692386920dc35fe1fbe3238692386920cbc1bc8e2807f90a34a4a47d1e507e4efe9c136fcfff932fcb6fba5b7d3874b6fa7099b5f9b5f7a4947dc47fee4cdafb9251fef4b87cfdc9724a37c6b7c3efc0b7dc97145f813fbdc513e9989f287f41f084210802285f10ca0fc021249afc977c235845c00cc1150ff8842124421242114dcf8066088420800010d5f87cf84690802238d0f8c235804600cc011821004ffc248842109e248c43e08a07c9ffc9f7c64f7e4f3e4efe2979f1244212522789242bf32be323df1ac5373e99b9f199d2f3e2a1ff10922789231f1f1ac5c19843bbe353e1efe34fe1ebe21f1dc11c72f3e23a6a9fc9d7e737c9cfec35ba5afc5373e9975f199d41138fa65d7c097f82a7df1cbcf806fd24fbb88420c441909bfc8526df1935f906425bf09601230056848c210831882123005684631046018d2f8d0f88210042460401230235844c00cc1130e34210852148571125a83f24d5fce6f934f9681fea57e7ffc9357e421485211df95c449604615a46148520f7f95c449604e15a41dbfa43f9cdf2521fce6fdcbfccb39be4aebf2cbcf92bafcb09cdfa39f2c0ad2c2737e927cb074b5f960f977f2b5d42c1f2dfecaa10c6318864cfe32132f8864c7e4c3e219097fc2238c6908d64bbe319096fc246046b011411ac63184235808a0844010d1f84200842009b3a54b7fa9526b65bfd548b5f2dff30fea9bbf536849fef73e61fd444fea6cb7fa8967c7ffdcf50ecf8cff877fca6a7e2d30fefc2a66fe5d7c957e713b1f3c7ef9e0937ed1b3e61fecf987f225f7ce61fde4afe3fbf1b3ecf19df0edff5bd6f5a5b7e63fe797ed2dbef995fb4b6fbe657efeb5df2dff2dfe75212449124424884310d22324967c69712bf88c24a702489291085318c6b1193373e333a82308877c4924e6f8dc35ba5afc464d066750464d055b3e218ec3588c9975f199d411866fc3afc43488e3979f11c9c13072f3e462bbc6318d2ebf32ff423e696bf5352d49a5cfe5d7c957cc636a65fe717cd2d7ea6a5e9a1a5d7cda35088fcd2f7ef49a5cfe52f3e698bf9cbbfce66fd34a5c3a7e49975f95a58449a86a1a86319a671934c1a65fcd47525b7e707cd44e0d431894fdb424ff7a52652923dbe930ebf8ccf873fb52d4b8b7ccdafa711c4d4fceafa70e96df4e1d2dbe9c2524a3f3c126fd9ce4b92f7b87afdc972465fc397e764ba717ba29a50b8c2109221084310d2232494fc697128f88c24a6657c424a44418d6258cc258929111221a4474e86974caf88e210c63588c3308dbf087e11c6911c8c1286a2524fa0084910842108621a4464927f8d2e24df11849111221d4474e87274bcf88e21085318c6b11866118899871f887511c7211c641ac4619852230501a8903b9294a66f8bdd84d1d896df4a5ef74cafcb7fb92423e99cdf73b0924bf726939be32bf37627307f64da2ec3e5bfcb3f3ad68cebfcc3fc5d174b6f907fbaaa7e3196df7124fc5d17554fcfffcbdfc65b7e5efe6cfe32f7f197bfbcbdfc6f196dfb4c3fcc3fcf9fc65b7ed30feec60fac21244910842188691192497e34b8927c46124491244210c635896330962247f124939be370d6e96bf12d32d7e333a825a68212495a3e31ac4619846aeff193f10d2238e5e7c472304c1a88c4bf384d1299a5c9725d896df9ccbfa711245f4d1d84e1e483ee4ba657e5bfdc9b102fd92e4cbafc4647dee7b9c5725efe6d7dd2dbf7243f7623353eec465b7dd2dbf623ff8ba33aff30ff1745d31fe407f31fee8ba32f7f718ffb46d1bc6318bb183354a82a0ae43ca9415172c6e48be8bce1f921f9628239f415c8795c8b15152c1122c3731fe5dbcb2f7fb2a2e5e225e7cb31fe8ba2c8aa2b69b9f44a32f3e8aa2f7987f459158cb6fa2e9975f449d2dfe8bda61fd15455124555fe31086310c907c6423ff1086918dc47be31908efc61230235808a08d631246473e20938111c034846b18c63204235808a0844010c6f84200842009d494a52f4c52ec4b6fa52f4b9ce985f4d1e9739d8491bfb934b864fcdd84cbafb92ec465b7dd14d284ef9d67462ec4b7fc5d6746317465b7dc46bf174e1f863fcbdfc5d196df74cafc65efef68cb6fde6a7e377630ec62b17cbc42124491084218869119246fe34b88d7c46124491244210c63588c9d0cd0a08c2233f12472f7e370d6e96bf11934199d411932d7e2124631add2d7e230cc23265d7f618be21a4471a44724bdf89834918a0b50d4350c6328ce3269834cbf9a8a983f351d2dbe6a269831a65fd52dfe64a534351464a526d0bff861fb526973f4b8bc4cdafa70f9b3f4e23353e9c3a5b7d384a66d7df30fe9739d896ff7270f4b9ce4d1c917df0c1f9bb0974e2f96ff74534a180b5ad6b5c16c5cb5fa70b5ad6b82d32d7f30beb5b18c5e946d5c2ffd6c96bf5a56c8260996bf96bf279384a52f4c52ec4b6fbb09a25332bef987f4b9c9a4bbfbd2e73934761332fe2f7e17bf3725d89918fba2ec465b7cb5f3a75fed3cbee8c6346beec45d2dbf674631745d196df74daf8bcf85dfcbdfc5d197bf8cb6fcbdf917fded1bc65b7ef353eec61d8c465b7e32dbe74a108424892210c43989b3231f1ce5efc8bfc4d10bc24bf02489e910ca3589a3309a24892210ca3589a3309a89c70298eaec08e9d0e4ec08e998bf44c5dfc2e7c43a88e998bf1c9d411d1515472455386a5386318ca338c9a60d2ebe6a348b7cd47cb6fa706328c94a692efea3252936a216bed49a5cfd2e27f332be9c4c8afd38b4d4fba5b7dd896df4a5e9739d84e1c97a5ce7268e4dc2cfe6ec25d38be5bfdd14d2854210842109e248c43989b322df1ce5efc8afc4d10842489e248c83a8a099b9f1ca637e65fc501084f124641cc4d1cc4d44e6163e21d658148721493317e3b12c3aba5afc524cc5f8e4ec0a49975f2d4551c8b55254a52a5a7e65fd4d9bbf5526efe707e63fd4f9bbf9e3f52889fd4d96ff5110fcddf90cf908fd9ea969f997fa89f7cbdfbd53a7e2ebe15ff2d3fe969f7ccafcbdfcc3fbf0a9d3f975f9eff7cc7fa66f7912fbe730fef21ff9e3f217f20ff98ffb3ecfa1bf9b5fb59fb500fd9f67cf1f8b9f856fd0dfd06fd0dfd06fd0dfda75fe807e797ed2dbefa13f995fa11fb4b6fbe84fe6d7c8a7e85fe76a17f7cddfcddfa8d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 48 0xd6cdf26e24db3e61fe72ebf3cbf423ed977f9186fc9a617f26cdf3975f6d27ff8c27df2f7e60ff67da65fdb377f39cc5fcc3fce61fe5b7e73983f9cc1fca617ed2ebf2ebe88e1084215842108c4f0842158421584020ac2108420128300ac300960200e599766dfe5f7e578bf2305f94c9fda6e7cba631981f8c649abf190622244348c63188432f9f10845e3e300024c92727c9d24cefcbffce3f92667c8053e42d3f2d7585610ac2108421100c1301f0ac2c0ac490ac2b5842b0840158421080012eff0802002b2ab4bf57555aff5abf667ea999f4f0c9e07e0080c07c000000050001017bf8000004002edf1004a08013a3e010c02304100845917452fbe29a7f117ff8a64fc097f822d1f34780205800d00000000205800002804180460816000c0102c0008422c8ba22fdf1563f8a69fc5327e4e08b3fcadc9118491084310c4230923888c370923708c2117cf8dc21b8435086218862310bafc4310c6ecba727dd313f35bf35ff2fff38fee999f7011f9c48421084270ac2120e210842b09c2b084010b02138561080618040158581581a330032ccbb36ff2fbf2971f917dfca64fefc3190842b08421084622f9f09d7a084bdfc215b29d7c235042b38421384200ac21084020974f840100d5955bdfabaa9cff971f9a7f54c9f80fff0e1c1b84602db2d7e000000008623018000002188c0581a01004d01c8c84f33efa5f7e734ff3993f8f2659be54a109221244310c421084310c43308c410c4618862198462173f8869131d43bee9a5f717afcbdfcbefcbffce3fba667dd4e3e6361084290a4291d12f5f2b8898e0b122884290a429185711c5991452148585485711c474105cbe4292637cb31fe4995e89162d2bcb12b6058c65bfcea42124461244310c423092210c4310c43888c370923708c6d0c435086c11885c7e2188635bb2e9a5f7179fcbdfcd6fcbffce3fba667dc03be6fa94a5364d545c5e7efa2a5afd4a6a9aa7a9f454b5fb54d983f53e66fdca96bf973f969f2e1f969f98ff969f7cb7fab4f8be5bfdb2e7f196ff6cb5f9d784410a4290a5e3e521485215e42ebf41108290b9fcaf2171f94a5895af295ac2c4b1752f9989f9a5f9adf9affbcbffdcb7fee033f72cbf3718cac20c831ea96ff8177fc19063595656b25360d6cbbfcc1fe6a1ffb6dff5aff307f5abf307e5bbf30ffc2ab78f80202eff000bb7c0004e8f80a0008c10300000000080ba7c00080200040101c5914d1f8ba29cff14b8f88b6fc05ff822c9f3333858108421084241975f84e16060138601601a160425d3e180430081a10842100c010118dcb668fdb46ff36ff2fbed971f696cf80aff0d9c00c85cfe20114000c43201a0010a010c8400881210662e4bd2972fee5f7cb2e3e52d7f2f0a58fe4ea109c2c08421084832e3f09c2c08421084010c0270c02c0486a084210346008095969fccbcff65a7cb87e5a7e91fe5a7e5c7e5a7cb57c04ff8717df39cdf7896ffda66fdf2eff30fe5bbf67ccb6fe6fb3ed337ef2d9fb3fcf97bf2d7fb4cdff8b57e5effd69da61fe7317f30bf6987f983fbcc2fce5dfed2ebf3977f985f43dce97bf745d17465b7e6a7e7cfec5a7f1745d17470ec4c7fcbdfcc7fba2ea71f8ccafba657ee597f68da3313f6975f8c65bfe5dfe3896ff8cb6fcb6f9dea0280050000000041969f88cfa01602d1f0280a6d29f81448814233e805aa5afc0a5000a00040508cfa016000002188c0580b27c0200a5e7c071118c12944530ff48000000d028002922237a5d7c0c02800528001024237a5d7c100000d0167f8002208c0602401005201c0d04853258469d01554cdf88b0a8a522b6a76a80a000000008397bf11a740300d6966f81400000000802301806b65bfc0d2440a13672dfe03ab409280010c4602c0d00802680e224c6fc04d6925a7e079718dc350c64190641a5d4e3e44c70330da350c64190641a4891a4b21a88d1b88e8cb7f9064192cd2247e2963f8c83791c33108e6112a239c6f75b2949b26de2597f3975f9b3fa11f6cbbfc8b27e4d9366d9cbafb65dfe5a7db2d3f2d3fe2c7ff4cbfb672fe729cc1fcc3fcbcfca62fe77983f977f9cc1fcb7fca62fef307f30be8e6108420084210858108021084210961f842138021384270840102c210641d04bef8269fc058be0993f04d0f8a9f7cb842108420084b0fc2109c2138420084210ac2109c010842b0842109c200041904d1f83a09cff04b8f80b07c1343e2e174d6ca526cb9fc9b67cc3fce8dd48b07e4d973f9366f9d1ba969f99ff969f969f6cbdfbfd4969f9d3f94c1fca62fe7399bf9cb7fcbafce60fe53975f94bbfcc1fda5d7e52efe89e108420084e1084e109c2100421084210042108420c8268fc1d04e7f825c7c16f3e02bff153ef933842b0ac2b317f0973fac2617e50a95ffd61598bf84b9fd6126cc6fc2637e67fe1397f31bf0969f969facc2fd662feb59cc2fcbafce617e61fef30bf53c1384a5387a5c9726982bbf7625b7e757d3a4a6657df30fe9739c996bf7513a7a5ce725d44d0757c4d7e6e4ba5bfe7317f17ba91977f4cb5fcb5f9ce94e1332be97a70e4b934c159fbb12dbf3abe9d252f4b9ce4ba89d3d2e73934751332fe3a7e267f374cafa5d44cc5fc5eea465dfd32d7f2d7e70f6a938be6a1a5d7cd454b7f9a89c1a89a60aefcd43534631a5afd4671934c18d2ebea96ff32529328c94a4da1d1f131f6a4c97197daa4e2f9a86a1a8d983f351332be6a26982b3f350c699bf3534651b4e32698319464a5265192949a62fc73fc4bfda9325c61e657ca67e61ff12dbf2dbf2dbf896dfc4f1fcdafcebfcebfcb6fe25b7e6d7e7ffc4b7e6cfe5b7e657e5b7e6cfe6a7e61fe5b7e6a7f1383f383e7275286328ce3269834baf9946a2529c18d2ebe62bdf54b7f9a89c2709c1a8a32529368737c4afda9325c5274cbf9a8d983f351d2dbe6a26982bbf352863514671934c18d2ebea96ff32529328c94a4da1cbf129f6a4c9715fc635265fd4697bf32665fe6d7cc634baf98ae7e65fcadfd464cd265193e4e0d33fea9bbf969f9bbf4ccaffa657d3834cffd2887c727c49fe5a7d264cbdf9edd4a15af9a8da4c1fce0f9a8ea4b6fce0f9a89a60acfcc6a1a932fea351c64d306328c94a4ca3252934c5f8e3f892fb5264b8c773a5efdd173a92dbf196df9a9fb14afc5d17470e2b1f8ba63fe5efe63fe657dd31ff32bee2aff8ba657ee38bf68cb6fda60fe368e231c465b7ce4cccafa70f987f4e1d2dbe9c3a5b7d384a6657df30fe9739c97512f4b9ce4b9332ff40fe243f3725d38bdd14d2859a709c4e6cfd3874ebfa70e96df4e1297a5ce725c9d3d2e7392ea26b9fc47fe6e4ba7317f17ba29a50a0634cbf9a93fbf417e6d1a5d7e7f7cca34cbfa4c934c5fccbf953f9b46d18c527ea3266934b4fccff9b4996bff4b5fa68696bf54ddf99332bfe49a94f3e23bf2d3e934bdfa912d2932ff496ffa4b6fd31383f3abf2ebe523f2dff4c63149bbf997f995f995fc52887c70fc46fe60ff12ebf896df2d7332be9c3e61fd3874b6fba5b7dd2dbe9c25251fef987f4ba5b7dce4e1d896df7a5ce725c92adfa07f119f9b92e9c5ee8a694323384e12928df7a5d2f7ee4b9255bf437e557e99b5f74ebfd06fcebfba5b7d387cf1fa5d3aff41bee4e1d36bf2dbf603e22ff437ee4ba86fcaa7e807deea01f4ccbfccbf953fa2a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_192 : wideChunk book at3 at4 0 192 48 0x2d6b5ad7581f6fb266fd72e7f337f3dff282d6b5c272fed3fd4f5ad9064cdfacfafd4737f55b266fd7317f699bf96ffbd552ebf3983f35d92e7ec3e9f6320c8320c3e7f6b2133fec977f84c2fb25cfde7cbec977f81f1f9f0fc0f7fd909cbfb4ff6aaac830ec7e542bf083ec5fe7b7cdc7cdbfe079318c631a4d3ddf9b532ebe6973f318f6fcd32fe6535f377f4ebe6329a74bf3bbe9975f31ecfc8d699bfc265d7cd2e7e6dbf24cbafc8f5fcdc54b9faa5dfd4a6d04fb553bbf3bbe7abef555bfccffd0afd4cfb6a67cf4fcf47e6afcf3fd52efed3cdf6a9ea7cddfd3af9e1faa897cebfe897e857ded7d7cfd3afcd5fb50ef39ce739e62fcf2e7f33ff3dff31bf53cbf354e739e4f9cf317e73c7f99ff3c5f5d4c787e799ffd2e637cd32ff2d3f31bf3dbe7f4cffccbfae66fe637e72fe617e7c7cd32ff2d3f5c3e6cff31be9ab9cf2e7e7973f39ce7d418783e661e5cfe5cfceffcf2e7e739cfa5b0ca84c2f9e5cfdf2e7e77bf38be799ffd2d86969f81e5cfdf2e7e71be6cbf03a56b5ad6bac2617d9337eb973f9d3f9eff5556b5ad9064cdfae5cfe74fe7bfd544beb5cc6fce5fce9fabd55b266fd7317f3a7f3dff2f7f3a7f377f798df54baffa60fd07e319397ec3bbf8320c830ee7cedfced7dac64b9fb25dfe0767f06418763ed3aff84f6fcc2fcf6fb25cfceb7ceafd9397f31bec98df9cbf9d3f969f395f842617ce2fec5fe7b7cd8fcd87e095b18c631a5a7e4753e99265d7cd317e631d3f98ca91d2fd12fa65d7cd2e7e6997f32a5a7fd307f573f2d3e697bf9d3f995f4ccbf9a5cfcd7fe5a7d32ebf2d3e747e8165a7e857e5a7e5cfe52eff2d3f2969f94eefd12f9d0ffa542bf2e7f42bf533f2d3e73fe73bf239bfa15f9ddfa15f969fae1f399f9edfaa3f397f969f9cbf969f969ff1caffa60feae7cc7fe5a7fd3f7f573f547f2d3eab7df39ce5d7df4bc4e4fed337ef977fb4bafbe5dfe6723f3975f7cf6fd9f699bf7d7cfda5d7de71ffe997f79c6fcbdf9c5fcbdfce9ffa7efed32ffe389fb4f6fce61fee6b3f3985fb4c3fce617d324c7f9c3fdce17ef1bc4e0fce07cdffef1bcc1fc65dfcdf7cdefcde7cddfcdd7cdcfee6e3e6dfe6dbf357f7975f36bf369f367f365fb9b1f9b0f9affd51fde5d7cd77cd6fee63bf7b9acfcf6fde61fef317f7985f985f55f08561585662fe12eff584c2fca15357fac2b317f0977fac24d98df84c6fccffc272fe637e12d3f2d3f5985f985f9effad6730bf30ff7985f985f3a3aaf80060006210000000000002200002c8a727c5d14cef8a667c538fe39d9f1017f90e84e1084e13842108806abe13842709c21384200a82709c210840009c270b02b0182b09ce100401364dd34bef9a917cd34fea9a1f02bfe1b5842c0858109c27084410842109c27084000b0270844109c27084002318da1df6cd2fb4d4fe5a7e5f7db333ed9c7f7cecf985842109224884310c4d99a9f8e62588424892210c631346612c491244218c6b6084d58dc248e4e96ff11e7317e89cc6238e4239043911835ace162488c05b65afc0048240000421180b000001884602c0d008eb1004a032799cf3fba5f7e754bf3ac9f7726637e59a109c2b64b5f842108422018270ac21a983008420004e15860138581581a039b410842200581000e00b72d9e7f69a8fa65f7db2e3ed9a1f4f0e25615842b0842108440304d3fc2b0b02b1242b0ad610ac21000c108422004cf7c200002acaadcfd5d5588fcbffcbffaacdfd3c327002034ff00000480009880101800000010180033bf0044000802300460820008b22e8a5f7c52e3e234df14d0f8f82319f30b200000000c491012048000347f000424880b4800000c4202d20008465880697ed96bf1004a03b2eeba5f7cd27ead7e64fe687ddc718bf9b684215842108422018275e82159821089610ace1084e10802b0842100032080000ab2aa29f575539ffe971f54d0fa785de0040b0000048000108023040b0000000002100460816008240019cf842008b229a3f14bcf8a5f7c52e3e29a1f1f0462be61714c4602e7337e0000d1fc00008423016000003108c094cd17c13343f337f008eb1004a0325eff34cbf453f2f7f2fbf2f7f2e3f327f343f2f7fc97bf313f3dd0020580000000200046081600004008160080210045914d1f8aaffc52fbe2971f14d0f8f82311f2730842b0842108440304ebd042b3042112c213ac210c821000c10842200641000e00ab2a9a3f575541ffe971f54d0fa785f2108421084c1088060842108652345f08400084e1088013040038420580e00a6ce7d3677e9a89f4cb8ffac3fec67e687d36c7e65694a535ed539332befa2a66fd4aa0ff6bdaa7a5f454b5ffaa27d4d53a5dfd2a96bf973f341f331f9ba733fef96ff9ea63fdaf96ff6cbbfba8e96bf3ada000100000d0fc0000000000200000003485704101004100c4102c5917452fbe29b7f14c9f8aa37f7c1187f95e842108424084210842108601086010b0216042b2902108421084232002010180c83a0341f0587f825c7c1327e033ff2f0c1421084278aa2820b71cc4d9cc1f8e626884213c5513c651cc4d1cc4d1546f88531be27a0a3988cffc72f7e297bf14c559a2571cec3b0aa39da61fc52acc2f8e72446b2dbe290e7396ff14a52efe9ab1958419063d52dff033df8320c6aab5ad5ea6b5ad977f983fcd58fdaffd88fcd7fcc1fcbffcc1f993fcc3ff0b040080cf7c0033bf000030004608180000130080104800004120880008b229a3f174539fe2971f1192f8f8230df2cf400000000c49101409804248013000421180000c42018425080c7e5f2e3ef9e7fb4befbe7b7ddc7985f94e9c2c08421084211014138581804e1804e0685810c830084205842108400000006372d9a3f6cf3fce5f7db2e3ed323f7f0c154f0000c53102600000673f3337f0004211800019af8c42049200344293e82049b2dfe214840acbdfe65e7fb2f7f2fbf2f7f36fe65ff3dbf2f7fc97bf309f3e700082a0000000800d0144013420a80066be000021408011645d1199f8a977c52e3e232dfdf0460fe502109c300842130422028270b02190426084000aa12dfe138601a89e05064608422580006280063f2febccc7fd61fef971f32bf321f7f0d8421084278aa2820b71cc4d9cc1f8e626884213c5513c651cc4d1cc4d1197f88531be232df414731195f8e5efc53f7e895c73b4bcf8ec8b56617c73b4c3f8a55985f45ea653e290e73983f14a530be9ca10ac2b0977fac2617eb337f0977f985f327f942a64bf584f6fd61599bf8191fc9f31bf3dbf0ac2b337f0321f969f31ffacc5fcc2fda617e7b7ee63bf5b4c3fd6617d08480d918df800000c4911bd402c12d3e904b4f80001084602c00000621180b0480d0480d14c464d0469d0106d0120084758a4c1004a03066a9c0d024004800000003124467500b024c67cc5fc0904e6f81a3701a233a805b65afc12d3e9003c000849119d402c0000062119d402c061be0108eb125820094060cc64112000000480d00062788de975f03012d3e0036400084911bd2ebe08012004809000621180c0480211ea2930120485312932ebe234e808365afc401481019aa7d340d0000000000189e234e80583c0481b2c01a2989e26ce5bfc00f01b2000421180b00000188460300d6985f80423ac4d5080250203340da48012037d30fe000c5e11a837e5d7c0c0000900240315ff189f8002108c06012900062119d2ebe0969f078c3fcc27c0211fc2f4bdf825efc1214c52d3f3983f11a7404b4fb65afc4013410198c99a4069072f7e25500fcb7f81800000000240311f10c4a0300004bdf98831280c0780097bf048435b04e98df1004d040531cc4a9d01094bbf914a395a0901a0901a82dc52f4edf82000000d0480d0480d11452040061fe00780d04bdf825efd0514b4f820094848adc5298a6090a53983f056530be29a2d3983f14a72dfe0aca5dfd12aa3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_240 : wideChunk book at3 at4 0 240 48 0x6b6529364dbc561fe72ebf367f423ed977f92c2fc9b26cdb3975f6cbbfcb4fb65a7e5a7fcb07fe997f6ce5fce53983f987f979f9de60fe617e7307f307f747bf985f41f8cab20c84bbfb232efec82c0fc1906355f7eacab15e7e4aebf084c1fd35fcc4fcd2fcd6fcd7fcc1fcbffcc1fab7fa43fa3cf992840b03e002bff8020384079bdf20820600000840757bf082a102b9f842100022c8a68fc5d14e7f8a5c7c4adbe90be8efe2a2df33102322bef8085004b0080e22b40af7e5096012140118c2110885c9668fcb46ff36ff2fbe5971f2ab5f9520fcb45be5c216042108421080210b03008590973f0898d084350ac2161c20004210ac00085b96d16fb679fe5757ed971f6ab4fbd1d7cc2500e0000020080b52bcf80ea973f01c0000043101605425dfc070004810040201f97f5eaeffe97df7cb8fa40fa39fbf85fa02542baf808ae7e1080a009608028456810145505420211091bccbcff76ae3fba5dfdcb8fed59ff68fffba2df2cd0842c08421085600842c084210856018590977f08590973f091920842181c204042c6d9efb6d07db5bbf2d3f2fbedadbf6ab2fa3efa38f9baf7cdf37d9f67cb7fcc3fab7fda61fdf2dff356df9becad7f67ab4fda5d7df2e7fe7cbdfab3fcbdfbd597ed32ffe563fb4c3fced307f398bfbcc2fcc1fcee0c7f30ff6985f985f4692034120341094c1f818d517f2dc0d1366ac3e06365dfc0d6800abfe0000e0635577ca4557f11a72ebe06000a77e090007028401180c00007026ef88823027a7c40135f413cb02a2bf82094340d0480d01e533fe064936fcb703446f4cbf820d977f00157fc129001201c0c92adf948aabe237a65fc100000001c0a2be2008c0a73f000070484411815100529cbaf8a65815157c1549592e7ec517faccffb136fe130bec973f84c2fb25dfdf2eff2ebec62aefd58ab7f0985f64192efef977f64bbfc14e7e0c831aaab2ac94a107cbbfd2303bb1a46a25a7c8d2c88d2c65307e46465dfcb1baacf914d977f24c7f9155fcb722aaf96e489617985f23232efe58dcafbcc3f915196ff2a9bf948581144fca42bc93bbe8222a84d9f2912ffd134512f94a58c70589630977f2c628a7e57ae2aa7eaa3ea9fea9bf78dd52fe32eff7549f8cb7faa2fa9afa94fa92fce6fa90fa8dfa88fdd40fd3f7e627e6afe92fd3dfd3b7e737d3a7d38fd35fee97be977e94bf313f547f407f7bde627d26fe627ee927f7487f985f479fba28fa35fa27fde61fd85480d92a3f8000382082aa2f88c08025a7e5a7c0a000e06880230200000e0969f1144604c6f82406b550fc0794c5f81ad541f14cb153ff53df11a72ebe083672fc4014a72ebe29a2a844bf0552ee81a0029df8000000e0539f9f9f537f535f11812f3e0533f531f52ff0340a5bf40ff4a7e052bf6cb7f8ae068a5e7e7307e09fbf9d1fa75f04b4fcb4f8012d3e038142fd467d427c404fff1193efe5e7c149fe0000e04d3f4e1f4d1f125cf88c947f2f3e09fbf10052f3e933f2f3e248ff485f477f467f449f04bcfbd890000034120340704105529f11810028006a948fc070364a0fe204846f4cbf82004f5f00240527f01c099fe2288c09fbf1024294e5d7c0794c5f8252983f14d1711a72ebe08369d7c53455088fe0aa75d034000000001c0c291497c4603012d3e068a60689b3979f0025a7c0d5291f80e0508023018002807048441181513c026be5e7c4f2c0a88be081cde739ce73cc5f9e5cfe62fe7bfeb0521f940e739d7034cbfb672fce73cc5f9d47fe62fd477d70ae9f9d1fa9e7317f2ebeb99bfaccdfcc2fcf7fb672fea67e737ea80f40d000000000d028a451bf1340c04b4f81a0901a2981a26ce5d7c00519f048006ca94fc401340c6d5cf80009d1f026ff8882979f04f4f88026be5e7c4f2a41f9510fc1043d52e7ea517f529aa2bed54eefa89fa88fbd4a1ff33fea96ff6cc1faa5cfdea1bea973f7cddfcbafb542fd427daa0fea7a9f377eaae1f4eff5260fa5bfa50fd0afbdaf979f9edf465f6a4684210842a8a082dc731367307e3989a210842589e56dc691344212c499be328e62505f1a453f7e310e6290e76c0ec8a8e6c99bf14a7307e8b8a434ce5d7c5294c2fa0dd03400000000400c29140fc4d03012d3e068240681b2983f031b2e7e26cd407c0c6cbbf8009ffe090010028adb89a060000a8132fc444b5f14c13d3e5289af979f13caf823af95107e087fe0826584210842909a82a7ef8e6268e6268849f7e2f0846f4cbf89e3109b3b51f1085483e24c9f19472f3e29d1f1cc52d3e310e76c0e6268ec8909af4f9f4231f8a4398a482e406cb4fcc1f80e0aed09efe2302a00013d7c009013cfe5a7d3c7c070277f880230293fc12d3ea01c12d3f2d3e987e2d88de997f04c6f88cbfc02969ff4cbf80f2d3f33fe0969f94c1f8a7b98ffbcb6f88d3997f04c6fcb4fd5cf8bdb98dfda1df82637d8e681a00000a01c0c2913b7c460300d6a75f81a00000a01c0a10046030b70344d9cbcf825a7d403825a7c44118131be20344d7cbcf89e58150e7c103a7ce739ce798bf3cb9fccffcf7fcc6fd53a7cd539ce73cc5f9d39fe67fd397d75a41f9d1f39d731be6997f969f985f98df3fa67fe65fd7337f31bf3a7f30bf3dff2d3f30bf5c3f39bf31be9434120000004b4f825b4271f8a5a7c150340d001387c000518f8137fc4014bcf82a47c120345eda40f8a5a7fd32fe0969f0025a7e5a7e94fc5b14b4f82637e5a7ebefc4014b4ffa5e7c5eda3ffed0dfc131bea365a7d377e5a7e5cfe49b7f2d3f2969f9571fa6cfa6bffa49abf2e7f296ff969f4d3f4d1f4cff9266fa65fa64fd5bfcb4fcc1fcb4fcb9ff931fd317d1cffd307f32ff2d3e987f2d3fe4a7ff4c1fcb4fdaaf996fcb4ffa5e7d25fd187e5a7d76421084212c55416e3989be983f1a4521084212c4983e310e626fa60fc691533f884258bdb98fff0d22969f4087314bd307e3f4bdfccaf8e5efd131be39b266fc52f4c1fa2e2969f1a672ebe2969f94c2fa848424c7f91a52148581185225ffa5efa5df95e4511a46952e7ca42c0896fe5225af95e4a4ff2a59fc92c7c8d2a57fca60fc8c481f473f2a56fa55fa54f914d9cbfd93731bfb4a7fdcc7ffb7edcfdf94b72cbcfa4afcbcf9522fca8fbf0471f2a1afa2ffa19f95ecce10842108c296d094be348a4398a421251f8842ae9f1250f8c43979f1533f8e6268bc211bd32fe2f0f62969ff591f8c43f4bdfccaf8e6268e5eff72d3e2969ff24ffed177c52d3e39ed277d2c7be739cbafbe978a4dfdb0fa59f3499f9cbafbe7b7ecfb61f6a3f67fa65ffc92ff2f7e92bf2f7f32bfeb23fb7ad2dbf746ff9cc1fcc3fcf7fdd167e7307f699f8f7ce737de2927f699bf7cbbfcc3fa48fd9f348ff9becfb4cdfbd237ecff3e5efd22fed337fe489f97bff5a76987f96dfbcc2fce617e730bf30be73e9505415172c5152c1058dd21fd132b5090be82a2456a2a5483f415e89966aff65dcb4f95207f731bfb47ff4151f7f7edd51fa248922c845ef2f3e8bdd1efd16bcc2fa2e89da60fd1e421585615985f84bbfd612eff30be8f3f28551dfeb0acc5fc25cfeb0475f94d5fcc6fc2637e67fe08e7f31bf0471f969faa3facc2fd662feb30bf5bcc2fa37fde617d1b7ef30bf5985f4974a82a0a8b96282c6e8d7e8b9628b9637469f4233fa0a89cdf2a32fa0b04231f966afd132b765dce6fed187d0545ffda2efeea8fd13da2dfa2a845ee8b3e89a248ade617d1745ef30be8bd6617d33cc7fa2bfdd157ef1bc6f1453f451f44ffbcc3fc65bfd137eacfd12fd127d11fd117e737d10fee883e87ff7975f43dfa4ff43bf439f9cdf437fba1afa19fde5d7d0c7e7efee653f7bcc1fde62fef30bf7985fbcc1fcc2fab4f317e7973f3cc5f9e5cfe130bec3e9f6a17fb25dfcf2e7f2e7e73a16f9cf06213f9a5d7d873a07f9e62fceb619473ad86a15f81df2e7f4387f81cdf2e7e7973f3cc5f9e5cfe130bec3bbf34cbfb25dfce742df3cc5fcc5f9cf317f06212f9a65fd8739ceb61a827ce75b0d281e7317f2ebe70bf03910856158425dfe617e50aa06fd61585666fe12e7f29ddf98df8561599bf8215fcb4fceefd6b599bfacc5fde617e60fef594c1fd6617cd5e4b9fb0fa7eb33fec3bbf84c2fb25cfe2853ec977f64e5fb109fe130bec425f84c2fb25dfe12eff30bed983f64bbfc102fe0c831b3bbf56418773f2a25f84232eff2dff1383f8234847e843e83fe83bf30bf2efe837f2efe82fe813e7efe7e7e7dbe7cfe7bbe7abe797e783f30be76fe76be753e743f30bf30be727f66bf4c7e703e6fff30be7bf25cfd92eff599ff64bbfc25dfe617e7bfe130bec977f632ac8320c977f7cbbfcc1fc101fe0c831aaab2ac94a107cbbfd23031dce739e62fcf2e7f317e833e73d6082fe681e67fe67fcfa3ae0669ceb81a5a7cf317e7973f973f415f5ccdfc25dfd04fd047cd2ebed9bbfa9e7317f2ebe6f3f53fbe5cfcf2e7e73a07f9ce73a06fa05fa04f9901fce80be807e803e7973f59fff9fefcbbf9fdfcc3f9fcfd4cf9e67fe67fce799ff59f1f9f0f98f6fcf37ce759d9f98e9fce7fcc97ce723f62ff3dbe6efe6afea339e62fce739e5cfcf317e7973fac0fdfcd03e8e7973fd1f7fae07bfe6997f69cf27ce798bf39fafae0639dfa9e62fe7317f2ebeb99bfacc2f9a5d7db533e6ebf5405e5cfcf2e7e739ce73c187e7e661e67fcf2e7f0985f3cb9fbe5cfcfc7e717ce799ff3cb9fe8fbfd6c328e7d2d869427b7cef973f9edf373f81c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_288 : wideChunk book at3 at4 0 288 48 0x10ac210856108422018270842b3e82138581085a108007100c10896000172ccba997df94b8fca79fe47bfe99b9f2d308421084210ac0158421084210842009c0038022584011015957552fbea971fbda7fa82ffd33cfe4f2400480a94b7fa0000018ffc006818f7e4c6fe262ff100123090bf3e20545300a68889e0ab65dfd00afb3313f34bfe99dff4bfffa6b7d3dfcf2ffc15fe796138421084273cb9f8422031ff84e1084e7639f084e00b02139c215800109cec77e10d406004300018d96bf000d9374d2fbe6979f34dbfa7af9e4f855ff0f64e1384e13842108422031ef84e1384e763bf09c33d7e1600c1604e1384e7639f09c2b0b16f80c1904270857dfc00019cf8400364d347e6979f34bef9a5c7d3cfcf1fc2a7f889b9ce739d709b58dfce73b1af9d8cfd8c7ccd39e62fd755f5f34a666fe794a65ff34cbf453f32ff2fbf32ff2e3e9e3e78be14ffc335084216317f84210d42109c2160021084e10858b7c2108420084032241904d1f828dfc12fbe0971f04dbf813bfc297f85f280a00000310005298afc0a0000030862009e050246120405880a2018fcbe697df2fffe9aff7cbffa76f9e0fbc28fcba739ce73e96c7a98afce739f4b6194798bf3aea6534f2e7ed6cbafe65d7fb32ff2fbf2ebf2e3e9d7e77fe13ffc2c708421091310e6254e5bfc4210a6f7e607c6f1314fcd89fc62109119abf18a43120521bc526cbbfcbdfe6627e697e5efe6bfe5efe5ffe737d3a7e5efe6b7e5efc277d07ce1384e138421084220314f84e1384e13867afc2c0182c09c2709c270ac33d3e03064108433d3e00002001b269a3f34bcf9a5f7cd2e3f3a3e9cfe137fc3cfce739ceb84dac4fe739cf3d7f3d3e669cebad3af9a533ca532ff9a2ffa29f997f97df997f971fa53f4e5f099fe16a85810b02108421404210842a084a10842c37e10840008420979f0545f828a7c0bd3e0a5df04b8f81377d1c2b138581804e2784e10a82108421101410842108021084200002004a5e7e54b3efeca977e52e3f24dbf7f0a5c230d40139435084210a0a042805520a82a0a54006c33e4010a05948529512f3e8989f979fea179fd14bbe8971f426cfa025fccae25f2a2c552188fca82a0ac43ea2b90c3fec2fec1be59f5f609f415114291142fffa95e7d0bf3e84466afd085bdf42108575f989fccc4fcd2faf9faf2fcd6fcd6fcbffcbffa71fa6bf84af849fa6884210d5887c21604350840108001086a47c210d4210151108420c8279fc0be3e0979f052ef825c7c09abe11bfc2d10842108587fc213842c085877c210d48f8401084e1086a108421000210840b77e0c8268fc1d02f1f826dfc12e3e04d3f08bfe196842161bf084210866ffd867d85fc27a91f973f085857d84fd847c2160ff9ebf080213d4210d421607f00580fc2102fef8020573f979fccd1fcd1fcbcff57bfe83fe5c7e5c7d387d347c227f897e10842160df084e108421584210c02109c21600010ac210b05f8421084080641d02f0f82977c12e3e0979f0267f843ff0c04210b04f842c085810d421080210b0210b03f84210840308420c8268fc146fe05dff052ef825c7c09bfe10bfc2c700082a00180008400288023041500000081817c01004591744bbbe2a5df14b8f89337f7c14bcf936842128435084e108421084210b01f84210840402c2108c00c8268fc13cfe05dbf052ef825c7c0997e89b9f2b14911180c94bbf800000005008c06000000916118152804d01e52e7e22b44d043d9979fefa96ffd2e3fe4c7fbcdcff9807cc3c04002a17ffc25a84035fdf22035090054290446f32f3fddafdfed7b7f74bbfb971fda62fef84ba108421086a10a0abf3e1085610857dfeabebe1080210ace0400cd7c216542045808969fccbcff65a7e83fe5a7e5c7e5a7e977e5a7d30fc207f87365a7c1200000003685f3f14b4f82a05f1f048005eff0000010052d3e0a4ff04b4f825a7c5edaf6f825a7c00969f969f16c131bf2d3f5f7e200a5a7c131be2d82637e5a7e617f6bd7e098df4ad2d3ebd3f2d3f2969f94b4fcaba7d79fd797fd2ebf2979f969f5e3fa0ff5e1f9573faeffaeefaedffa5d7d767e93fe5a7e83fe5a7e5a7e67fed4fe5a7fcb6ff2d3f573f647e667f2d3fe983f969f98bff2b8fcb4fccffccffaebfaeafcb4fcbcfb02800818000005000460818000000081830802060022c8a68fc546fe2a5bf14b8f89307cb373e29b7f28161e5cfc2c0b212efe138590977f09c2160601085810b040504210842000421088000000c6cbcfb6967dbd94befb65c7da777efe19e85615ae5afc215b0210ac61585615856b0ac2c0ac2c0ac0a0ac21084210082b08c2b084055715313eaea96b7e52fbeaadbf4bff3b9f3594050140000800280a0000010c4a02c0a6cb7f8144881400090252c4a0308b23e063f2f9a5f7ad5ffa5f7df2ffe97be76fef07ff33b6b5ccdfaeb30beb62d74fd6b5b1747d8b52e6fb1727d6b83eb579faae4b7bf313f43bf313f34beb6beb53f35bf2fbf2fff2ffe977e76be6e2102e8f84070818002e7f827d7c601280101c2000172fc20a802b8be10800b77e010422c8a68fc5d12d3f8ab0fc52e3e973e767e2e1a7c221ae6f846c080e019004101610ae5f906410c2c0846308c64c9268fc946fe45a5f9b7f97df24b8f912dfc9c2c90ac2108421084010ad72d7e10ad81085630ac2b58421a84e10082b08c2b084035655c54f3faab2fe52fbea971f4b5f3b1f3134060000028401016a5c9f0300c0000010c4059200500024094b201420308063f2febd6cffd2fbef5c7f4b3f9edf7f0bbe31aa8325bfe0c7aa5bfe0b8bf06418d549535b9f9aa10977f6b65dfdad977f987fccbcff66dfe5f7e61fd70fd2c7e7b7e61ff866a04020114322e0f842010c640c02023102410242018420185c97a55b1fdcbef965c7ca95fe55bff2f0a2404a85bdf00c215bbf1851540144011160202b73e1406a8415044111bccbcff76b6ffb5a3fdd89fee5c7f694ffbe170842789e21084310c4a7adaf8de2509e27884210c831286f1284f9ad9f89e55b1f13c421ec6f50a5a7df307e31346f135f54fe51346f2ad7f8def983f3c1ef9be6fb3ecf5adf5abf5a9fb4c3fbe5e7e6b4ff37d9697ecfacbfb4bafbe87ffcf97bf5a3f97bf9d3f9cbf7fa6efe74fed399ffb4c3fce62fd687ea9fd63fe75bbf6983f59ff59dfb4e9fce9fa6a84410a4290ab37e521485215e4595f41108291647caf42c6f94a56c2f9989f9a5f9adf9affbcbffdd24fee0d7f7587f2f98cac20c831ea96ff82ccfc19063595656b25360d6cbbfcc1fe6e87fb6e3f2fbf307f5abf307e923f30ffc2ab66fc0102ccf800b2fe0002747c050004608180000000040b27e00040b17e008b229a3f174539fe2971f1247f834ff04b0be63270b0210842108483595f09c2c0c0270c02c0342c08564fc3008601034210842018020231b96cd1fb68dfe6dfe5f7db2e3ed48df067fe1b380191647c4022800188640340021402410812e4bd2ac7fee5f7cb2e3e548bf2f0ab07e45e109c30084210850558df09c2c08562fc21084010c0270c0350490a0d421a840d400204565a7f32f3fd969f589f969fb13f969f971f969f489f065fe1df = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_336 : wideChunk book at3 at4 0 336 48 0x1ef9be6fb3ecf96ff987fb4c3fcf2f896fcda9fe6fb4e8fd9f6975f7cb9ff9f2f7f463f67da65fdf377f69da5d7e7317f79da60fe7307f6987f987f3b3d52e7e0501a0501a0509e05094f0280a380006000401c00680c010c4000045101620100c7cc4fbeb17df393f399df7da3faabfa13fbc4c7cdff54b9f814050140681429814253c0a0020051c0001c803800000862000022880b1008063ed0fdf4b3efecea3fdf617eaabe84bef12ff35f4a000002000d0000a10d99fc40501a06c5f0340a13c6e13c0a0004c4be202c402018fcbfaf989f9adf9aff7cbffaa9fa11fbc4afcd1c80a0340a2440a0294002800201400340600862000022880b1008063e627df313ef9a5f9cd7fbe5ffd547d087de253e5eaa4002000001a06c3f9360f8002665f1000012188fc40aaa617c1204952ebe29a2c2782aa99bf10100afb3313f34bfe9afff4d6ffa5ffd53fd07ffc24fe7a694d7fe05014d96ff0288a8cb7f81400280a9000a201400000218800008a202c402018f989f7d2cfbe697e72fbef97ff54df41df7892f9b384410a422a256a3f290a42bc8d7be5220889a113435df948ba7e5294b16cbbf96258b65dfef9989f9a5f9adf9affbcbffdd52feed73f7123f389ce739ceb63d4d63e73cc5f9f475b0ca39d75329a76b65d7f32ebf3cff32ff2fbf2ebf54bea8fe833e223fc2b3a00000d029ad63e0014009480600882000024080c0340a535bf89e46b5f13c0c5357f8805042799cd2ffa6bfe7313f397ff545f417f9887f9c2e739ce75ad266b7f3e8e73cc5fad6631cea3aea632954cd279fe92e3f32ff2fbea87e82be217fc271084e160421084241b5af84e160435a85610b020084e1a860159f4068d410860100c01011b96cf3fb5acfe5a7e5f7db2e3ed541f109fe1b2a0294d63e000002009405a9abfc0703000900c010c4a02c070281001c90028001204a02c4a0308e031f97cf3fbdab7fd2fbef971f53ff413f7883f9d9b5ad6d57ec5b16a5ad6c64bbfb262fd6a4b16c5b9705b6d2dff996ff9e7f6a9fe4c1fcbefcb7fcb8fa9efa08f9659cf2e7e109ce1084e10b441804e708427084216880d09cfa08420084210b0df800008006e9aa2fcd453e69cff34b8fa9dfa07fcf868e13842c0842d08421104210b0216842108021699f084200842108420979f0579f8268fc1d04e7f825c7c0a73e2e16b84200842a09f14d8f906200cc111c4214dff880111e6ffc00004001e47347e3e8e73fc72e3f3f3e81be3e0da9fcb54e00b0200c021084210014002800034000004000800697f04c0f8c400000cb3e0619f08452f3e2989f14d1f8ba29cff14b8fa9bfa05f88417ce2ea5f02800680000351f800d43ed3bed2be05345fcd5fb42fb84f0281290012132efb2bf88120004c3fec2fe202e8f880b37e0581f989fcce4fce4fcc4ff66b7e677e5ffe5ffd4d7d027c40fc407d36ce13842708421084406a1f0b44f859ffc060b3bf84e7084e10b2af802c87e10842c2be00042d07e000006c9a68fcdd34e7f99a7fd4cfd017c3e7f875a138421384e1384e10880d3be13842709cfa09c273cc5f842ca7e00982709c2709c21613f0000677e13867afc300180d000d9374d2fbe6971f334dfa98fa01f87bff10873e8e739d6d33f413ed2fed2be7d1ce7635f5b2dfe8cc8bec83e73ad877d847ccb9fed13ed27f2efe6691f597f57ff979fccbcff66dfe5f7da3fda37d4bfd007c3d7f885a1084213b45f842d13e10867a7c01084210b28f84213842160ff0842700040383209a3f074139fe0971f0296f81a1fc3cff863610842d0be10b41f85a07c210b3ff84219e9f00421084210641347e09a3f074139fe0971f0295f878ff0a662788c039a5bfc00000001098b1180734b9f80000084a118071804601ca2118114e53d4d2dfa65c7ee7fff6a2df4b3ef98084210802167bf0842cf3e10859dfc210844c0842108420c8268fc1347e0e8273fc12e3e03fdf1709d600000501a0514003000a3338f888c9fe20180c7fe00340cebe260df101820344f2c44f041b2efe5042799f66b7e6bfe72fff3989f529f3f7f9877f9dc84e1384e109c2138422033af84e7973f09c273842139e5cfc2164df005a139d8efc270cf5f85803014139c210b05f800d004e001b26e999cfcd58fe6971f527f3f5f0ebfe225a0280a00000500800480a13c0a002405199c7c4310000308a202c490100c7e5f2ffef9a5f9cd7fbe5ffd497cfcfde1cfe60f9f4739ceb5a4cce3e7d1da7d1cf2e7eb598cb818ca55334971fa4befcbafcf3fa91f9f7f871ff09c42108422886f129f2dfe210844b4d5f8c4214defcfaf8de266ff7b35f8c4a188a268de26b65dfed9b4d2fcd6fcd7fda5ffe737d487ed313f60e1f3a7084e1384e1384210880cdfe1384e1384e10843523e0084e13867afc350180a09c270ac3523e0301a008006c9ba666df34dbf9a5c7e8c7d47fc37ff87739ce739e0c7a99afce739d6ca75f330e79ebfa91f329a76b65d7f32ebfd669fbbdf975f971fa53f51df0ddfe15f9c2c0c02713c2708421504210880a085a1804210042108400004006cbcfb6bcfdb46ff397df6cb8fb545fdfc2c109c21604210842408421504210846108420084210825e7c14b3e09a3f051bf82a3fc12e3e0515f270a1e1600271858108421084035006a18c8320c831900320080659f20c821925e7c9313e49a3f251bfcdbfcbef925c7c8a27e40dbf32fb86a1b33f8d997c641906cc7f21b8911a8911a88cbbecafe464ff192d357e41b17f8e607d827c835cdf2108457df989fcce4fce4fcc4fcc4fcd6fcd7fcbffcbffa8dfa88f86cf86bfa4684210b198fc21604200843508433d3e1084210856108083483209a3f051bf825f7c136fe0971f0287f868ff0af524446031b2efe0000000088c1180c00000290460330f88a2680e22b44d042799f66dfe5f7e72e3f350dfbf26cbfe5ca10842165df084e10b02165bf08433d3e1004213842100421a8421080210641347e09a3f04bcf8273fc12e3e050bf0cffe187842168421084337fecb3ecafe13cf4fcc5f842cabeca7fa085947e7afe9d7c20086a708427004e10842c0fe05cbf0040af7f2f3f9a2ffa2ffa2ffa2ff9b7f9cff971f971f519f509f0cdfe25986010842c0842129193fc27084273e801384e1085937c210100138590080a02cb32b1df9b7f97df94b8fca8dfe4a0fe197fc3210842108a2108421904a5884340c4a1bc4c97e310de26944d1bcb1b66dd9adf9affb4bffdcfb7ec193f6989f2bb084e138421084220325f84e1384e1084210020709cec93e138561a80c050427085817c060002001b26e9991fcd587e6971f505f3ebf0c5fe1c29c2c0c0270c0270b0210c0210858202821805610844108421001620800c6cbcfb6627db3cff297df6cb8fb4fa7df373e5fe80a0280000004001a0501a05122050012018021894b00045101620308063f2f9c9f7cd2fce6bfdf2ffea07e7cfef0c3f30508421080213842c085917c210844c0842708421084210842113421083209a3f04d1f825e7c139fe0971f01f1f8a6e7cbdc210c02108421102413b25cfc21643f3320f8421135610c8e1084e109c2108580fc00a8800057d9b1ffa29ff77d39ffe971f4fff3e1ff4dcf9c4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_384 : wideChunk book at3 at4 0 384 48 0x184437b1f08d8101c0320080084421858108c6118c9924c9f928dfc8f2be897df24b8f91bd7c9c26b842008c6e190630882338c641044000c6110467088000849927093cfe4acbf2cbef925c7c9327e46f3f29b0240004323d7f8420188640c001604045806220480000862100402cb92f4af43fb97df2bd6f9664fcb51be5e16284210860180581604a4884210860160581010210c82c085682060181c218425afc05701a1800af54b32ecdbfcbefc9eafe5327f2a8dfbf0dd408002191ea7c2100c43206010808b00c4409000210643100402cb92f4af3ffb97df2cb8f95e9fcade3e5e158c221bd2f806108823a840c20064b00616044158c4308c64c93a4993f23c9fee91fc92e3e46ebf2709f528843110af47e5214a220c64290a87a1f2950f3fe22bc8898ff1152220c6506cb7108a5296a9fca228de52d24f90a2514692925efca5b9b8a54150544caf438a9415e77de6fde67d172c10f2fe82a265795f438ae416b2fd122c365df8af27fb76e5eff731bf31be5dcc7fcc6fa273422637d12455e47ea9fd05cbe89a256983f455e3fe617d131fe8addf7cb7fa24e96ff43c6fcc7fbc5fa2637e637d93422085216242c48c2c48b2bc4f948521604715a44a08823c2fa2a4b2248994a5840b12c2f4d7f313f34bf35bf35ff797ffbbc0fde667eeed3e71bc4fbc3f84337be49bdf1882310c210033347fd9cff971f77ff993f767fa2df1f50200080323c2f84900806210c81804818002c00c4200080180b92f4af07fb97df2cb8f9664fcaecbe5e14e86108022184601104f215e41d4241c8251046011021204b67be5b41f2d6efee5f7cb5b7e577df2d8df95d8fcaf52a0a82a2657a1c54a0b1bbc0fa2e58a1dffd0544cb1458ae416089161b2efc598ffdcbdfee5efd0577df44b4feddefd139a2a844915456f30be89a256975f456f30be8ade5dfd0f45ef2dbe8ad536d2eca82a2e58a2e58a2e58a1de7d0544e6f96289cdf2bbafa0a8989f2cd5fecbb9cdf2cc7fee737f6ee3e82bb6fee627f7547e8bdd0845ef30fe8ba2e8bde61fd1745eeed3e8bddd87d174a7de7c01001ddfc000503f800d00281fc0068800148209ebf0000000000773f00052f3e10000003b7f8052f3e100002308001184ecfeebfe137ba068000000006814523baf89405825a7c0d0480d0365307e05365bfc530344d9d000773f048006ca94fc0a1004d02db2d7e0002747c0a1104a02c0d035a2009af13c0d135e570188f34120000004b4f825b43b8f8940581a06800edfe00028c7c121004a02c1203412d3f2983f04b4fb66efc5edbb2f8a5a7fd404b4f8012d3f2d3f4a7e0969f16c52d3e05cb4fce9f825a7c12d3f2d3e200a5a7fc2f025a7c52d3fedcbdf818bb680a42908576df29000290a421485048050488069412215d97ca876bf2021b26f6506f65294a5794a52bca52bb1f94aebbe531d4a82a0a8b9628a96082c6eed3e879548767f415122b5152c5057a26576cbb969f2bb2fee637cb31fe82bb1fefdb97bf4491245d15aa2c844648bca60fd1594c2fa2f796df45af30be8aa27245d0fb4b7fa86a54150545cb1444ae41637761f45cb1bd59fa1d7fd0544e6f9628895c82c1122c365dce6f9663ff731ffb97bf415d77d12dcfdfa2f745508922a8ade617d1744af2ebe8ade617d158cbbfa2e8bde5bfd3f480d0480d0425307e06365dfcb70344a9cb7f816d96bf035a003adf80003818523acf88d3a016003a0f824001c0a1004602c0001c0a1104602c0d01ce20094613c10118c570188cb40d0480d01e533fe06365dfcb703446f4cbf816d96bf001d6fc129001201c0c291d5fc46f500b0000001c0d1004602c0001c121104602c1201ce20094614c10118c5701888725cfd92eff599ff64bbfc2617d92e7f0985f64b9fbe5dfe5d7d8cab20c8325dfdf2efec839ffc19063555655929420f977fa460676348d44b4f91a5911a58ca60fc8c6cb9f95d796df219b2d7e498ff23acf96e4757f2dc912c2f30be46465dfcb1b9537c10d1a15cf7ca42c08e290a92250445496291bf7d0944cb12c205295cd2c4b02bda5747054aa3eabeea7eea3ee9ff78ddd37e32eff796df8d1d27dcefdcbfdcafe737dca7e2e4bf771df719fc4d5fd25fb8afb86fce6fb84fcc7fb82fddbefdbe7dba7e657ea8fe80feedc7f7985f985fbdef2dbf307f72dffbcc2fde61fe60fef2dbedbbeda7f7c30d901b274bf0000704105749f1180b04b4fcb4f814001c0d1004602c0001c0d1144602c12035ae8fe03ca62fc0d6cddf8a658ba2fba1f88d3a016d96bf04807388025185305446321b47c0c4a9a06800e83e000000381cffe7e7dcf7dcefc4602c0e73ee6fee6be0681ccfe81fe94fc0e63ed96ff15c0d14bcfce60fc0b9d1fa75f04b4fcb4f8012d3e0381c87c4071bf119c5fe8058000381c0fc4defe23373fd00b0370f80e71004a308b6fc057fe2319b67db3fc0c69b20000080240680e0820ae5fe2301805000d54c5f80e06881211bd2ebe0801c4fc00901cb7c07034451180c0480738815134c03ca62fc1294c1f8a68b88d3a020d96bf14c15118c86cdf0412be81a000000000e06148e57e230160969f0340d94c1f80ed973f14c0d13672dfe004b4f81aa98bf01c0a1004602c00500e05088230160680ed13c026bc4f04046315c06218e739ce73cc5f9e5cfeb0729f940e739d7034cbfb65afce73cc5f9dc9fd70ae9f9d1f3cc5f9e62fe62fea79cc5fcbafae66feb30be6975f6cb5fd4cfce6fd4f954b9faa5dfd4a6b5aa8b9c97dea94cffaa5bfdb307ea973f7b91faa5cfdf2dff2ebed721f6a9ea7d152545bd7e727b5f4a45a64a1084210aa2820b71cc4d9cc1f8de25084210962795b71a44d1084b13c651cc4e3fe3489429896b188731486f50ec2a8e6c99bf14a7307e34a911134699d05294bbfa0fd03400000000400c291c77c4a02c12d3e068240681b2983f031b2e7e254e5bfc0b6cb5f800e37e090010028adb894058000a81c07c446f3f1280b03410814a26b44f2c04d695d096bf0312942108421484d415c67c6f1287313442717f1784237a65fc4f1884d9cb7f8842a41f13c651cbcf894398a5a7c53118c310de91cc4d1d8521a5239a65d7c4d7cb7fa22268e62922c901b2d3f307e0382bb438af88c060000713f00240711f969f70ff01c121004603012d3ea01c12d3e2d88de975f04c6f825a7c0738aa37c0269807969f99ff04b4fca60fc53dcc7fde5b7c469d0131bf2d3f3a7e2f02637c4636db2fc131bebcf40d00000500e06148e1be2301806b5c2fc0d00000500e050802301806ca60fc076cb9f96e0689b396ff04b4fa80704b4f888230160680ed101a26bc4f040463165efc0c43dce739ce798bf3cb9fcc6fd5c27cd539ce73cc5f9dc1fd75a41f9d1f39d731be6997f969f9d3f3ccff9e62fe67fe637cfe99ff997f5ccdfcc6fcc2f9a5d7e5a7e74feb87e737e637d1fd2952e7ea977f6c9aa98ffb382fbd4a973f54b7fb5c0fdaa7b80fbd4d983f54b9ff9bffd5397ef9bbf997f969f969ff375ffa5d7e5a7df2d3efa5263fda7aa1084210962aa0b71cc4df4c1f8d22508421096288c43989be983f1a44a1084b17b731ffe1a44a1784b5a04398a5e983f1bd4397bf14c6f8e6c99bf14bd307e34a911134699d04d94bbfa4f8424c7f91a52148581185237efb7dfb7cf9524311a4695bdfca42c08debe52379f9524496a37e551be4695bc7e5307e463672fcb2f7eddfeddbe43365aff64dcc6f91baff731ffeda77e2b6ff9610296e5734a5afe5815ed2cbdfb6bfb64f952bfe10842108c296d0dd3e34894398a421373f8842ae9f14c621cbcf8943989a2f0846f4cbf8bc3d8a5a7fd377e2f08c61886f48e6268e5efc52d3e34a4734cbaf89be9bbfdcc7f8a5a7c73db72fa63d6ca526ca62fdb2eff78b71fce5d7db2eff26e1f9365317ed4f9f9b672ebeda75f969f6cb4fccffcb4fa4fff9b7ffd32ff2d3f573f394e60fe61fe707e730ff7985fba3dfca617d1d52a0a82a2e58a0b1bb6efa225722e58ddb6fd0db3e82a2737cb141608895c8995bb2ee737cb31fe82b6bfee63ff72f7e89edb57d1745ee8aa117ba268922b7985f45d17ba277975f44af30be8bd65dfd3ef3ace8ba2e8bb12dbeda7f1c3a92dbf383eda3ed9fed9bee8ba2e96bf8d1d2d7ed97f2f7f31fee8cbdfb64fc692f7f3f7f747bfbc65b7ef196ffbcc5fc65dfe330bf1a465dfe617d1ece7973f084e708427085420c02738421085420b021384e1084010842100001000d4b3e6a8bf35a6f9aa3fcd54beabfe85befe1949d92e7e1085818042c58441605870842a084413842d0c021080210842000020036bcfdb76bedb4bf9dd8fb6edfdaabbefe1899d92e7e10858180430584416042a0c0e1084e209c210842100421084000040095b5fcadafdfd9547fcae9fe4ab7efe179a01c0a000020080b500e03800000862000e038960509e05000240960100807e5fd7b63ffae17df2e3f463e857efe171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_432 : wideChunk book at3 at4 0 432 48 0x109c216042108422084210802138421004210842104bcf82bc7c1347e0e8273fc12e3e073ff17099c2108421210a0008101ff303e3981f10841979f989f9a3fece7fcb8fcc9fb9ef8daf910981f216067c03040bfc09fc06f9200fe6f7e6afdfffc8e7fbf9bdf9abf111252210803f6f884fd7efd3e803e6f884f93ef8bef6be00178f806f13e05cc4fe6727e727e627fb35bf33bf2fff2fff333f333eef3ee77e367e363eb2e1084302fe10c00f84270842b00421084210ac210842b084210ac01003209a3f074139fe0815f04c9f81ce7c6aff85c61084210843027e10842c08435084210bf3f8421084210842f87e109c010867afc2180433d7e10c005004000641d04bef825c7c1023e0993f039bf8d4ff0f642c0842109c270866c7e03fe037c2c0842fafe1384e10ad800b02109c270856c7c1f03d9f85a27c273843017f096bf0404f80bb7c27029e1fe5e7f32f3fd9b7f97df807f805f993f993f777f735f1a7fe28484210c01f843003e10842b00421084210ac210842b08421084e00801904d1f83a09cff04b8f82917c0e67e34bfc2d9084217fff085a0fc2ffbe1084e10867a7c200842108420c8264fc1347e0e8273fc12e3e0731f1a3fe1468421084eff7e1084219e9f004210842109c21084270800201c1904d1f83a09cff04d3f82687c0ff3e343fc2b180a4280a01906d010442b86fbfe57f7f0104320000115e52c445494b1294b128085041194766b7e6bfd12ffe8989f44ccfa1cbfd033fe6d21084210842fefe10c02108427084210ac210bedf84219ebf085810cf5f842b01021084300842b28421004000641d03faf82b1fc12e3e0993f0396f8cdff0f842108400c08210b101145220836806210c0310860210801900b2e4b2ffe59a5f44d7f965ffcb333e572bf28ccf968d028a0000001113357e200000681fcfe6f7e7d7c40609e06b44013caf8d04f034a084f339a5f9adf9aff9cbffce627e737dca7e632be6be109c2708421084407f3f09c2709c210843523e0084e13867afc350182c084e10d48f800008006c9ba6bc9f3590f9a5c7e8c7dc9fc64ff86e770d43194641906590dc488d4488d447edf20c8919065194a41bd8f908423a398cccfcc4fcc4fcd6fcd7fc65ffe2e4bf1191f3254911180c6cbbf8000000022304603000000a41180fe3e2289a0388ad134109e67d9b7f97df9cb8fcdc8fefc9bf7f97284210bf6f84270858109c210cf4f8401084e1084010842108420c8268fc1327e0abff04e7f825c7c0e43e31bfc2d108420c62410a421623238a47ebf290b357e3215d303e3188642108320d25c96727cb313f35bf35fe597ff2cccf95dd7ca317e65210842fd7e10d42160433d7e10867afc210842108421085610802018320a2ff0517f8273fc12e3e0993f03b9f8c4ff0bc49118491084310c4230924888c34ba8248dc23084fd3e4708697086218862188c47e5f20c431bb2e9c9f74c4fcd6fcd7fcbffcbffba667dc30fe73a1085610842108c4fd3e13af410adf9fc215b29d7c2008567084270ac2009c21084020bf1f8401005595517faa8bfd539ff2e3f2e3ea993f183fe1d39c2c084210842120df97c270b03009c0d09c217e3f0c021640010842100c01011b96cd1fb68dfe6dfe5f7db2e3ed4f9f181fe1958421085010842108481084e1084e10b0215842b010210842158021004000641d03f0f82b0fc12e3e0993f038ffef85ce108400c05214842c40450cae010c81806211020188430008400c80597259c9f2cd2fa26bfcb2ffe5999f2b8ef945ffcbe421085010c02160421084210842108427084210ac810800010160c828a7c1d04e7f825c7c1327e071bfdcdcf960841111401007dff2beefa1f67c0510d030204845900020489a0b1121282c4a82c50022015de6627e697f733bfb97ffdcd6fee667f6e2bfb175f399084e10beff84213842108421084215842fb7e108421600210842b201800801907412fbe0979f04dbf8264fc0e27e2e3fc30b084210842fbbe10842fb7e10867afc2160433d7e10ac01084213842138435085610ac010842108561080010001904d1f825e7c12fbe0971f04c9f81c47c5bff880210842109c300ac2b415f67c210bebf842fabe1805f4fc2b00421a84e1a85615d666fc0809ce0343f08241a814854b4fe6997e8a7e5a7e5f7e5a7e5c7e5a7e64fe5a7dc3fc5b7f88e6106400c0423e8f9060188442c404514881810210c042100320185c96697cb2fffb9aff2cbff96667cae1be516bf2dd084210b0270b02b0aca47d1f08421604e16056160081a84270b02b0ac0409ce00c00d0c00d2b6599765a7e5f7e52e3f2993f9385f8b3ff0ddc80a4480000000681f3fe6f7e607c40000489cd5f881514c0d908029a271a09e0ab65dfd00afb3313f34bfe9afff4bfffa6b7e737dc27fc2cbe72a709c21384210842203e7f84e1384e13867afc2c0182c09c2109c219e9f0064108433d3e00002001b269a3f355ff9a5f7cd2e3f3a3ee0fe2c7fc39d8c761a90320c831a86e23e6f90641906488d4488d48421e820de97c84212d31ff9989f9a5f98ff999f9adfa97f98ff97ff98ff705f98ff161f393084217cdf084e10b021384219e9f0802109c21084210840108420c8268fc1d04c9f82c87c12e3e0703f15dfe162842118435084e1084210842108421080011001904d1f8279fc1327e0a47f04b8f81c07c9373e4be922230192977f00000000a01180c00000112c2302a5009a03c845689a087b32f3fdf523ffa5c7fcdfff79b9ff3e5f97784420a31108f93f3ebe5188a441628258a823c2fa1089abf421164210840d039ef3313f34bfb7c7fdcd6fee5fff7333fb771fd8adf9a984210be4f8430085810cf5f84219ebf08421084210ac210842008060c8268fc1d0507f825c7c1327e076ff159fe16d969f0480d02b687c7f1481500283fc000573f82406814200a408025a7c00969f969fb53f04b4f825a7e5a7e60fc0a16c131bf2d3e0969f969f100520545e04b4f8a5e975f0565a7e67fc4fdcc7f82637e5a7e5aff7704c6fac1842488c29886218846124427c5f188621891111873750491b8523691610e7610c5243dffa06218e5eff3313f34bf2f7ef77f2f7f35bf2fff2fff2f7f333f2f7e2afe83e1085610842108c4f8be13af410adf0fdf07c215b020084eb0842b0840158421584020bdef84010055954d1fabaaa0ff971f971f54c9f8a9ff0e442138601084210a0af7fe1385810bdef842108021804e092141a8430a810008112d3f9979fecb4fbdcfcb4fd2efcb4fcb8fcb4fa4ff8a8ff0e0d294a6c9aa98ffb3ddfbe8a99bf52a83fdaa6a9ea7d152d7f2d3f307ea6ccffcc1fa9f2f7ea9d3f9bbf969f7b9f969f98ff969f7cb7fcb4fe9f2d3efa365cfe67fe63fe5b7db397e8fb18dc320c611046718c63190641848c08d60218233844000c6110467088000849c24c4f93a479df44bef92b6fc9637e46fdf31d0842006021003108832162421620228657008600c4220400210842e7f201841a480597259a5f2bcdfee5f7cb2ffe5999f2b7df9453fcd7e31d86888c8323dbf8d6498ce3191ed7c832306f63e430cc47aff191ea7c6b24c67785fd2068a8de97d064488c64c4fd0efcc4fcd2fbd1fbccfcd6fcbefcbffcbffcccfcccfbb6fb7cfa4cf6be10bd9fcfaf8e7d7c4408881084201073347fd797fac3f971f993f6f7fe0f9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_480 : wideChunk book at3 at4 0 480 48 0x1084210842108c50ebe10ac210842100430dbe1028210856100833d3e1004015655d54d0faa91fe5c7e69fd548be3dff55fe6321084010a1cfc02308421cc4310042108801804000c791cbff8e697c7333e3a97f24bff8e667c63dbe516109c2b0842108462873f09c2b085615ac210802138561804e15b3415814158421584020b0200802acaa79fd548bea97df6cb8faa64fc7a7f871611042cc85710c52161c7caf2154449485221134291344c852429f9625795c52c632dfe5795c589a5cfca5be6627e697e6b7e677ef2fff786bfbcccfdc79fcfa4210861c7c2186ff08427085610c36f8401084210842b08421085610840109c20003209a3f074139fe0971f0434f8264fc78ff866a108481084300842c084e108421604210842108c211842c08060383209a3f04f3f825f7c12e3e0867f04c9f966e7cb86b6529364dbc61afe746cb5fca1a7e5317ed93670cff3a365afe5a7e5a7e67fe5a7e67fdbe851ff525a7e74fe5307f298bf9cc2fcb4fce5bfe5d7e729cbafca5cfe67fef2dbf2977f4874a52a5a7e4d545d2dbefa4f1fce0faa5afd4a8a9aa8a9f454b5fb65a7daa7ba657df454b5fcb4fbe5fcb4fc65a7fd307ead3e32efef96ff6cb9fc65bfe72fcfbc2124424886211d221084310c43308c410d221a4471886610cc2311edfc439898ea1df74d2fba12fe5efe5f7e5ffe71fdd333ee999f357384e109c27084e10844109c270c32f84e2861f01827084e7084e00042208427001ed7d747c26a1df34e4f9ba6849f34d6fcbffce3fcccfcecf9ca80010432f84070800000006080e00c2cf84013800608400000060080f67eb9fe20cfaf884101c59174508fe297df14d3f8a18fe64fe687c5c389844010e187c23604420082118581105600ac4200c93ebf3ebe010c402649d2422f925f7e5c7e69fc9343e4a45f270b9e01c0001800300401000601c0701870bfe0380000080232c60100401006f63e04d0efa6667d3313e9843f9cbefcbffce3fa6667ccec0880019217fc21100421903008c30010c108c02204822094422843200e5c97a5841fdcbef965c7cb0bbe5993f2f0b8c216042c084e10ac27668810842109c21584e0184ec20421385613806463d7fae4f84930b1b43bed9a5f6c27fcb4fcbefb65ffdb0b7f333f3b3e73a109e268842588621894f85bf1a6d81184d1344212c4320c4a1a4461484b7cb9f964268df6975f1096320dea1a4462bdeb7d71fc4313572e7e34a8a21bcae1a5f32fe34a1b84210842b00430b3e1084e10ac2110421084210ac01084215842b8be100420080e0c8268fc1d04e7f825c7c10afe09a1f170c76b66f94c5fb64db3e61fe749e5f9c1f6cb5fca15fe5317ed9366f9d1b2d7fe7cb5fcbdfb65efdf6a7a5afe530fef57eb87f29ce67fe66fe72dff2ebf394e5bfe52eff6975f997f94b5fa4c8424884910c434886911c42108621ac43308c4108e61886230cc2311ea7c439898ea1df74d2fba137e5efe5f7e5ffe71fdd333ee855f3618c6e1a86320c8c19069742af912330d4350c641918320d2448d2590d4468d6e96bf23a32dfe419069239a448fc57a7f1906f23866211844a88e224ebe01c06000c01004001c060000010040018071c29f80e3008c01004d58de97c09a1df4cd2fa6667d307ffe9adf97ff9c7f4cccf9988100064853f0844010c818046160086206011004220482190845086401cb92f4b07bfb97df2cb8f96147cb327e5e171c6350d4350ca338c9a1b46a1a86328c94a686d3613fcd47426f9a8a3252699ffa4f7fbd1fadafb5346d58fa68ea87f2f108421244278933c0c43136709fe398a021092213c491946268e428084913c491947350852d3f344de87d6cfc4314932ebe393a5bfc5244c7f8a6370a49975f14a7317e810e48a8e7348b08421485790ae224a4746137cb123084290af215c47148c2b48c290a4715c4716122125efe2879ff21663fc93292637cad454a5795ae96ff2c4b12bcb18cbbf961041b8d337e699bfd1946d38c9a1b46a1a86975f35152dfe6a2706a26989c1f350c651929499464a4dad3cefad6fb52d4b8bbca5384bd314bb09a252f4b9cec268ec268f4b9cec4bbfa689a4b5fbcdfad5fcdd32be9975f7627563f12f5f7cb7fbb1196df763067a94997fa9ffa4ddfd212fe989c1fa4bafc24fcb7fd31087f8a4ddfccbfccafc1ffccbfd10fd10fbccfad4f9a9fe20eff1073e646489221244210862188c9849f1a44b1423f8924845f1b86b74b5f892333a825a65afc494884918c625a665fc6612d343fe2124631adc21192f2feb4fe2188e3508e410d4460d6b46da46918c6320c8320d2e843f2386b1a46e2c20f8d2488d2453a5bfc6b74b5f8c64191cf20d6450d6419064640634b0af2be320de451604211446118c3bb8c691a46320c8320d2e83ff2386b1a46e18c8320c83591435960f7c692323397e34914e96ff1add2d7e4192cf232031a585793f190731be4516042114463a5afc8c621284210922489e2188626ce0efc73140421244913c4328c4d1984d13c491092328d6c109ab44e63fe657c531b8474e913791f5a1f10c474ccff8e6ea20439220d7c6b5a1184210a42bc892b88523a3073e58918421485791c5710a4715a461485711c5238b0a908e8220dfc9343c7f90a4b15a8835f2c4af295e58ba5bfcb081d98601084210842b08421084215842108421084210840100014b3e0a8bf05a6f82a3fc154be0ac9f03adf97855e4810a4290056808a1152021885210212006009ca300c4200c421800400c80596627cb58be59c9f44cef96d1fcb693e5759f28e8f9a39204210a4016402284598086214812042400c01380621006210c002006402cb687e5a59f2f5151fe5b0bf2da2f95d5fca39fe64e1080180a400c4222485833f2900568c8e11522224a400c421800400c8059725e96627e6b7e6bfcb2ffe5999f2baaf94737cc6410a42162022885880862108400c04314601884018843000801900b2cc4f96627cb34be89aff2cbff96667caea7e51cbf30710800c05981f4418f80a210102122682450825808920961212224ca8258004006802f79989f9a5fdcd7fee6b7f72fffb999fdba8fec727cddc2417f9085890858808a2162021884410801808600c4200c421800400c80596627cb4b3e59a5f44bef965ffcb333e574ff28e3f99c84410a4290d12c0cf94856920b7ca4291044489057e84a0a47b7f2c4ad694a5895d1a1625694b154b5fdf3313f34bf35bf35ff797ffbcccfddd37ee38be7ae10842109c2c0ac2b29208fc21a858109c2c0ac2b0042109c2c0ac2b01027380206860051552cca79fe5a7e5f7e554bf2ac9f93a5f8e0ff0de5290b047e500c0840c0410804108852120a7c0569096115222413f9484821f000a01940b465134bfb9aff44c4fa25ffd1333e8749f40dff9bc8421084270ac2120e0a7c2c0843509c2b0ac2008421604e7004270ac2b08060505802372d9e7f6cb8fcb4fcbefb664fdae8fe377fc351084e158421084231413f84e15842b585610ac20084e1586013856cd0560508c1085610082c080200ab2a9e7f5412faa5f7db2e3ea993f1b9fe1ca842411f800201064821f0850300c4220c24084818002c18580218031088300084211c4030834900b2e4b3cfe581ffdcbef965c7cb327e5745f28dbf9ddc631c0ef906419183590c338c642449319183490c331064191c3591233946580d2531144632398cf3fc0dff2f2fbf1971f8cc9fc5d0fcd943008421084215842108421085650858108421084215842008000e82a2fc1453e09cff04b8f8264fc0e83e8e160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_528 : wideChunk book at3 at4 0 528 48 0x5615842b0842108440306327c2b0b02b1242b0ad610ac2100561084200059e7c200802acaa68fd5d54e7fcb8fcd3faa917d3c327084210042697e1086327c21084210ac2108421677f00420003209a3f07412fbe09a7f0463f82687c5c2938060180030003000c6a00c03180003442100c0897f0187357e24892039b40899f0084f100e6973f7f7f675f0080302729ea6317d335bf2fff38ff333f3b3e9259f4138d431a5afcc6529c98c5f4d0da36b4631b4a5253137e9a1b5a358af994a973f4a65afcdad3fafb39f99c64d0da2fdf6be94fdb2efeec2a5afce3e00006000001800634baf80063006210006300660080600042100e890040181394cd2fa65ffd333bfe97ff999f9d9f4929f98cc0000003006001803300403000003442100e33359c7c020086201c604e532ffe99aff4cbffce627e33b3e924ff2d180600000180060180600002108008c3f0187357e248920300061d20f88403cfafbf9f8040181394cd2fa6937d352ff2fff38ff333f3b3e924bf39b08421084e139f410881187e108421384e7d042008427384e139f4108001384090867afc2b0180c36801364dd34bef9a69fcd183f327f343e48ffc3ab088214892b886290b16be5224aa224af21488b110a24d0429217fcb12bca57963196ff2bcae2c4d2e7e52df3313fd9adf9affbcbffde2ffef333f7245f3d3ad94a4d973f936f18bff9d1b2d7f28aff9365cfe5317ed9b6746cb5fcb4fccffb65a7db785df9d25a7e74fe5307f298bf9c8c17e72dff2ebf394e5d7e52e7f317f796df94bbfa3284270ac2108421189213856108421080460c0270b02b1b846084211b0417f1f080401ab2aeaa2f7d548ff2e3f34fea993f770c96b6ce9364d8ba5b7e749a9f9c1f6cb5fca2afe4d9366e96bf9d1b2d7f31ff2f7f31fee8ba346cb5fc9fbfe53b4e5e7e5317f38cbbfce5bfe52e7f196ff96ff3ef0840100461093177e210e2dfc4310806145af8060108421880fdbe3c8e727c7333e3989f1ccefcbffce3f8e667c6483e60210843177e10843167e1084e10ac010842108561084210842700433d3e10081904c9f82affc12fbe09a7f045cf8264fc8f7f86461085610842108c516fe10ac3163e10456f842b0842b0ad8100561084201067a7c200802acaa687d557fea97df971f9a7f5522f91dff0d8421084316be10c59f84213842b0862c7c20084210ac210ac210842108421384000641347e0e8273fc12e3e08aff04c9f91cff0cae008160000115be020c023040b000011ac0102c01000210045914d1f8ba29cff14d3f8a64fc9c1455f948c0300c00006001806018000084201ce08a9f018531244901cda000c2109203a192fc0200c09ca7a98a5f4cd6fcbffce3fcbdfcecfa48dfcdd42108421384e7d04220454f8421084e139f4108007084e709c273e821000273b24f84010ac2b0180c36801364dd34bef9a69fcd14fed9a1f233fe1d4c6318c66a9c98a5f4d0da368c6329494cbafcb5fa686d18d452932efe936b4fc3ec8fe67193434c5fcc7fb5f377e699ff74b7faa5afcd7681a000000000031244d02c090341201dba0480d13672ebe00241201c001b5426816d96bf01c0000846128060340312c4a608425020348d26fb5b2949b26b9330ff3a365afe499365cfe4d9b6746cb5fcb4fccffcb4fcb4fb5c9f51b2d7f2983f94e7a9cb7fcbafce5396ff94bbfba5d7e52d7e746108421004270842a084270856108421084218042b0842208421085917c4108800c8268fc12f3e097df04d3f8228fc1343e29b9f33d08421004270842108441084210842b0842108590fc4108800c82c7fc1d04e7f8269fc1143e09a1f14dcf95285610842108422018263842a09c3009821084c109821000e1331907c224802112c0002729ea65f7d334ff13ff13bf327f343e99b9f3510c0210858108422018263e82131c2109c2109821089600b0210c00039a5cfc2d0880002729ea626fd358ff39a7f993f9a1f4cdcf9a2d0000000224fc0000000899f081f7fd8ffc4002800897f10c4105443104101645d14cef8a71fc5313e29adf999f9d9f1113f99184e10842109cf2e7e10881133e138421384e1384200b02138420004e1004215800c6cb5f8026c9ba6b15f34d3f9ab1fdb343f5b3fc351806018060000018006018112fe030e6afc4912406018060449f80c288bf14c4901800108403beefb1ef8040181394ce4fa6627d333bf2fff38ff333f3b3e9221f40b09c210842709c2110225fc2708427384e139f4108026084e1384e1080013bedfb1df84090867afc2b01806004d9374d2fbe69a7f344afcc9fcd0f90eff0f5c270842109c2708440893f09c2109c2100601084e138420004e7639f0802158560300c009b26a65f34bef9a69fcd2f3ed9a1f21bfe1a8c631a46b18c6891f3446fbd265493349a62fdf67d8dfe53359532bf9a7bf9a5f995f99df97ff9c7f999f9d9f995f219f30109c210842709c21102247c27084e7084013042709c270840009df5fd8d7c20347f085f4fc2b01806004d93532f9a5f7cd34fe688ff993f9a1f215fe1de8421084210ac2720e237c210842b380210842b0ac2700c2fabe10be9f84e0081410188a6e5b453ed97df971f9a7f6cd0fb6dffc84ff86be1084f100421445f8c0210800008041886900a227c60134401e4734be399df1ce3f8e6b7cb3b3e3989f1908f95f8421084210ac2718a22fc21084213802108421584e0104e10ac27004010184a5655453ea97df54d3fb6687d52f3e41bfc30908421384e1084220444f8421384e7d04210ac0109c27084e108001384e160560300c138401004d9374d2fbe6a45f34d3faa687c82ff86c318c6529ca3194a4a526d48d34a4da7d1f62bf6a5ae6e338eccafcd7fcbffce3fcccfcecfe0827c9c4010842887f100c01100300849108021a4431084018f23999f1cc4f8e5ffc735fe497ff1cccf8c817ca2c21385610842108c510fe13af4158421085670802138561804e15b341581a230561084020b0200802acaa8dfd510bea97df6cb8faa64fc807f872a109c2b0842108440304e6d05610982608422584270ac3009c2c09c490183030421000e150440001394cf3fa620fd34b7ef971f993f9a1f4cdcf9cfc3000c0000009084200cc0100660080240807181360be9b05f4d44fa65fffd60bf60bf3b3e9a89f27908421004210802108600004020c434805103e3008c200203c8fa39aff1ce3f8e627cb3b3e39adf18fff94e84e1084e1384210881103e13842709c21384200a82709c2108560004e138581580c0304e100401364dd34bef9a1ffcd34fea9a1f1fbfe1b5c030006000001800601810fbe030e6afc4912406018000187483e2100c00084201e607df3fc0200c09ca6727d3313e99aff97ff9c7f999f9d9f48fcf9e184e108421384e108810fbe13842139c2709cfa0840130421384e108001384010cf5f8560300c009b26e9a5f7cd34fe687bfa07f9a1f1f7fe1c18421000230849879f10870ebe2188023084210a1c7c030084303e6f8f239c9f1f47333e3a97f97ff9c7f1cccf8c7d7cbd4210861e7c2138421084215842186ff08427085600842b0842b08421380219e9f08040c83a0993f0523f8269fc10efe0993f1f1fe1a4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_576 : wideChunk book at3 at4 0 576 42 0x1294cb5fa5e9725c9a61d84e9297a5ce725d44e9e9739d2d7e94d25afeb9fdb1fe6e4ba8998bf8bdd2dfef973f74ddfba5afcc7e018003180600003000c6a00c0929f0187357e248920300c60000610840300061084901e0cfdb17c0200c09ca6727d3d4cd6fcbffce3fcccfcecfa4af7cf4e018060180030003000c030249fc0612449124060180602806124531240600042100f303ed87e0100604e53393e9989f4cd7fcbffce3fcccfcecfa4ae7cf4e318d2ebea358c63492f992f499464cd2698bf831f6c1f924d654cafe6d9fe697e657e6bfe5ffe71fe667e767e657cadfcc2e350c6519c6319464a5265192949b505fed7fed499cac67134bf32bf35ff2fff38ff333f3b3f82b5f28724461244210c43108c24922230dc248dc23085237e37086e10c4310c43118905be218863765d333ee989f9adf9aff97ff9c7f74ccfb8ac7cdfc2124461244310c423092210c4310c44888c34ba8248dc230c437a8431189057e218863765d34bee999f97bf9adf97ff9c7f74ccfb8abfcdcd0006018000008001954018009014600862000c03114ea0142480c068043101645414fb5bf8040201f97cd2fbe5fffd35fef97ff999f9d9f7950f9d4d4318cd338c634bafaa5bfcc94a4ca3252936a08fdac7da933958ce2697e657e6bfe5ffe71fe667e767f053be58fe8e7d1f473ace939ce73cc5fae5afce631cfa59d2759cc6821f6aff653349a5fa491fccbfcd7fcbffce3fcccfcecf97794a52f4b92ec2698923f7625b7e757d344a6657df30fe9739d2d7e9a3a8996bf7a5ce74b5fa68ea26903fed5bf3761333feec2662fe32efef977f74b7fc65dfdd2d7f2d7e88fe8e73b0e939ce73cc5fae5afce631cfa59d2759cc681df6abf653349a5fa48ffccbfcd7fcbffce3fcccfcecf963842158421085613af40084210ac2b0856138041084e7184210ac270088c08d2162b2a9e7f57152fbed971f5490fc6687cc1631a86a5247fcc6519264d3123be6d1b46a18d32fea96ff32529a1b46d1a8ae1a67fdd2efe696bf519294d0d33ff037ed53ed4d0d30be9a3b071a10842108021917f084270856108021084210ac21085610842708020c8268fc1d04e7f825c7c12e3e09a1f170b049124424884210c43119234b8a67c522be249281fc6e1b849199d411d3a12522124631892333a823884318c43308d363ed4fe21886611c821a8471a5278b180030003000c031a5d7c060180a01849124490180600006108403000210807981f6a5f00803027299c9f4f5335ff2fff38ff333f3b3e9297f3958c601c89f8c649abf1888910d2418c631087237e310842819f18003013249c9f274933bf2fff38fe4999f24ccf90a57cbfe8ebf8ddf10000000c0000c000001040bfb50f89fefc42080e2c8a727c5d14cef8a71fc5233f333f3b3e2285f2c7806000c00000000c5233e2300e0300e6d023a7c11b3e248231fc464cbaf80c6000e6d00020450f88c9a00e001c001084601c06815f69ff00980118c200a7efc0c1a40b43338421384e1384220ac213842138421100c109c2138420004ecd04090842000026e9aa2fcd2fbe69a7f347dfcc9fcd0fa78622108421917f0842708562084210ac21004210842b08421084e00840004bcf82bc7c1d04bef8269fc11f3e09a1f170b842100421084212440088e21080014d8fd04f8c019b1f18c401980230023c8fa397df1cd3f8e3dfe957e687c7c1c8af978802b08401304013802b084000180000000500061000200000000c0000010407fb4bf8a607c42080e2979f14c4f8ba297df14d3f8a3d7e64fe687c4503e79f00003000a01a44fc00300003180a01a247e5d7c5177e2018003014030a1e7c40865f813f69df80df695f00920911f9abf90df7892090bf34b9f981f82627f3313fd9adf99df97ff9c7f905f8f3f999f9d9f27ff27df55d0842109e447c21084217d3f08421384210842109c21689f00434e7e0a43f0004038320e825f7c134fe0903f04d0f8243fc9d7f86721084321be1084210842b084210842180bf0802109c010d39f8040c83a097df04c9f8269fc1203e0993f273fe16380010485f802101800000060002000001004d2fc200c84f841013ed23e011a90fc4011822c8ba297df1483f8a69fc51fff327f343e29b9f379800000060180018a417c4601c0600006300c031a23fc0010227fc464d007000c0300c000842300e03403fb47f804693e0119340481f82407c49147ff88029fbf04bcf8e3f7c0b46b8d1f7e6318ca8f9f8f7f8f5f8f3f4d0da368c636b4a8b9f4c51fc4efa694368c6d2a1dfd30c7e9a1b5023ed37f00bed1be634dfab5f326942fff2c5f8f1fa53f8eff977f8edfc2a5afd25e318c408ebf18871afe418c631080310802803f7fbf00c402649393e4e92677e5ffe71fc93b3e4a4df2137f95c84210c75f8421604216042108421084210c00f8421380210ac219ebf084e0180010641d04bef8269fc11d3e09a1f0522f935ff0cd6318c8324d5f8c891986320c838b7f2246620c8320e1d7c8919883861f9bdf9abf1cdefcd5fd21fb48324d5f908922a737f3313f34bf35bf35ff2fff38ff39bf3b3f39bf49bf39be4d3e93a008421473fc71f80608ddf10871afe310842101fffc791cccf8e727c7d1ccefcbffce3f8e667c64cfe5261084210c73f843017e10ac213842b086357c2008421085610856108421085a0fc200842708000c8268fc1d04e7f825c7c11cbe0993f263fe1c3ac2b085610842108c51c7e180bf0ac2b6469f8560505615ac21584200ac21084020b41f84020055954d1fabaa9cff8e1fa8df54c9f930ff0df6318c6000cd1b7e3192347c6408d602182358c6308d6008d62005ff7c0108024c9268fc9d24e7fcb8fcd3f9264fc84bfe48dff32f084218ddf08602fc31b7e108421085610842109c010cf4f84020641327e0e8291fc134fe08d9f04c9f92eff0afc210ac210842118a35fc2b8d5f8d3f08e347c2158421584200ac21084020cf4f84010055954d0fabaaa47f971f9a7f5522f92dfd57f9acc6318c66a9c9c26989c1f368c63194a4a65afe5afd34985f368c652929a2686d5d9f7cce3265d7cda8b5f2dfe6973f74b7fcb5f99d842108420084d2fc215842708561088210842158421584210842167bf080210b3cf84000641347e0e8273fc12e3e08cff04d0f8b868eb0ac2158421084220182697e158581589215856b085610802b08421000319be1000015655347eaeaa73fe32fead7d5343e9e193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 618 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_48)) (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_144))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_192) (wideChunkSafe sound4 g3_240)) (appendSafe (wideChunkSafe sound4 g3_288) (wideChunkSafe sound4 g3_336)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_384) (wideChunkSafe sound4 g3_432)) (appendSafe (wideChunkSafe sound4 g3_480) (wideChunkSafe sound4 g3_528))) (wideChunkSafe sound4 g3_576)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 618
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 48 0xc62657e657e61fe61fe5b7e61fe5b7f13abf2dbf383f44ff6aff89f1f18df18bf189f187f96df96df96dfc4b6fce0fe293fc617e6d7c60fe75fe5b7e6d7e75fe82ff1417e303e2fff367f2dbf367f447f53ff3cbf3abf433f353f367f3cbf3e7f353f433f2dbf423f423ed4e709c2138421384e108422018273e8273e82709c35d7e1800c0304e709c273e821384200182709c2108400384ecd04e13844758006c9a68fcdd34e7f9a5c7cd34ff327f343e99b9f47d3860108421585610842313c270c02baccdf8567d061517df09c76118210ac2b08430a804158561084201283064b5f8561804b080072cca64fe546ff36ff2fbf2971f94d3fca64fed373e9439ce739ce7d2ce639ce739cfa81daa3cb9fcc5fce2f9e12e7f33fe779cf317fa3d58653e5cfcf7985f84bafd9efcbafda0fcbafd6efcfefcbefcbafd6dfcedfcd3fd8dfcd0fa2be74bdfba2e8bac2f7f1745d17470e173f98ff97bf98ff745c2d7f1c3859fee2c7f68da32dbf6983f8cb7fcbbfcd4fe6627e697e6b7e6bfe5ffe71fe6a7e667e6a7c057e6a7c557d1d4b5fcb5fce9fccdfcbbfcb5fcbbfcb5fe29383f337e2f3f2eff2d7f2eff2d7f2dff2d7f397f32ff397f3a7f377f4985f161f99bfc4c2fcb7fcb7fcf9fe6a1ffb6dff5aff5abf667f3e7f333f3abfc4e7405000a000000008317bf1180b50bcf805dfc0a029b4a7e051220508cfa016a96bf0294002800101423016a16ff0000010c4602c02bfe01004a01c8c63f2f9a3f7f5f39ff2e3f34fef993f011fe3c54fd41c8000000d028002922230192977f02800528001024230212977f0000d00baf8002208c0602401005201c0d04853258467d01594c3f9615f67dd9b7f97dff4d3ffa5e7fd327f7e78547d24de972d7eb5ad6c5b16e48b9faf4b96bf80b8faf4c977f5cb5fb65b7d72d7eb58b7fc25dfd6c977f5b65bfd6c6316a4c0577e0d829d2dff996ff9a3f96ffa37f9b7f97df971f9a7f96ff993f00ffe270a028000000020e5efc46031b32fe06b45b7c0a00000000401180c035b2dfe069220509af96ff01dba049400086230160680401340724c6fc2799f672e3f437f4b7f3971f9cc9fd00ff2629fe97f18dc350c64190641a5c2d7e448ccea0da350c64190641a4891a4b21a88d1b88320c966912349456fc641bc92f7e3691cc8e63d88b4fd00fcbefcb8fcd3fc664fe3c88a6fa23b5af4b96bf5ad9562dc9167f5e972d7eb5b16c5a96c985f5e992efeb96bf54ddfa68c5b272fd6a96ff4cc6f8acfcc6fcbdfcc6fa9d427f9979fed09f8b2fd09fd23fcb8fcd3fd09fcc9f806ff1336b6529364dbc458fe72ebed977f983f161f90affc9b26cdb3975f68aefcb4fb65a7e5a7fc2b7f3975f969f159f9ca7307f298bf983f9de60fe5dfe7307f2985f96ff9c5f9b3fccbcff66dfe5f7e6cfe5c7e6cfc55fc02ff9367e297eb7a5bfe5bfe6efe6efe60fe60fe60fe5bfe6a7e5b7c557e61fe707ea17ed5fe5bfe7c7e6efc54fc547e5bfe60fe5bfe6a7e5bfe61fe707e5bfe7c7e8efc53fe8efe84fe78fc537e78fe82fe5bfe8ffe76fc52fe76fe6a7e76fe6cfe5e7e6efe887e61fe6a7e867e867e61fe7cfe7cfe6a7e7cfe867dd05816042c0842109c2708440504527c2c09e12e7e13b341805806858163021504e1384200282109c2b0840008a3f84e1143f08004631b96cd1fb7ad9cff971f9a7f6cc9fb6687df4fbe91a10b02c0842109c270844068595977f0b0210842709c21000331bf31bf307e13b34198df98df96ff0b0530283598df09c2b084000cc6f84e198df0800498df8519fe67da33f971fa33fa5bfa33f971fa33f993fa33f9a1f9d3efacf842b5ac25afeb2e7f0d56136cc1fd451feb096bfacb9fc355849b31bf3a7f31bf31bf2e7f31bf3a7f31bf0f36b30bf598bf94a5d7eb30bf30bf3dff5977f96252dff2985facedfe65e7fb36ff2fbf3b7f2e3f3b7e28bf3b7f343f367fc5d10856b585662fe12e7f584db307f5143fac2b317f0973fac24d98df98df98df99ff84e5fcc6fcc6ff9b5985facc5fca52985f94edfe65e7fb36ff2fbf3b7f2e3f3b7f6f3f3b7e283f367f4fbe9826657d387cc3fa70e96df4e1d896df9d5f4cb5fe26e7dd896df13ff4cb5fe2707d38c25387a5c976134c09dfbb12dbe257e9a25332bef987f4b9ce96bf4cb5fba8996bf7a5ce74b5fa68ea268117e0a7f37613317eec2662fe32efef977f74b7fc65dfd8c4e1389cd9fa70e9d7f4e1d896df9d5f4ccdfe38ec4b6f89efa666ff1383e94e138995f7a70e4bb09a604e7dd896df129f4d1297a5ce74b5fa68ea268f4b9ce96bf4d1d44ccbf844f828fcdd32be999ff761333ff19cbf7ce5fba6efe3397ebca938bf49b9f997fa51fa725bfe7cfe938bf2dbf433f49c5fc4e0fceafd282fe8277f2ebf423f4139f96ff9f3fa4e0fe2757e9383f89c1f9d5f11bfa4e0fcbaf887fcb7fd318c526efe65fe657e657f14a21f087f04ff983fc4bafe25b7d7463136bf8987fc4d4fe25b7e757e89fc4dfe657c437e61ff12dbf2dbf2dbe1b7f80d5f96df989fc562fcf1fcdafcebfcebfcb6fceafe0277e5b7e627f1417e10be09bf367f2dbf3abf32bf423f2dbf3abf32bf423f353e02bf30ff3e7f2dbf3abf353f50fec8a6be267e263e25ff3e7f383e25bf383f3abe237fc117f10bf0f9f0f1f0e9f0e3f0cff0c9f0c3f0b7f0aff0a7f099fa0bf093f083f04bf01bf9d5fa11f9d5f009f4058abbfc095fccafd55fe04a7e61fea17f13abf2dbf44ff89d5f96dfa27fc4e0fceaf88dfccaf884fcc3fe25b7e5b7e5b7f12dbf383f89c5f9e3f9b5f9d7f9d7f96dfc4b6fce0fcdaf893fcfff824fcd9fcb6fccafcb6fce0fcd9fd11fcd4fcc3fcb6fce0fcd4fd0cfe2707e707db3cebf883fcf2fcb6fcd4fcd4fcd4ff25b7e6e7e6a7c337e5b7c31fe6a7e5b7ed77ecbfec0fec0fe6a7e89fe5b7f9353e12ff2dbf577f353f65fe103e08ff663f353f44ff3aff557f353f44ff3aff557f353f663f5a7fc9e5fa85f9a9fa27fad3f007f9a9fad3f96df9d5f9d5f125f6df15f105f0f7f0eff0e7f0e1f0d9f0d3fa27f123f0c1f0b5f0adf0a5fa27f09bfa27f121f07ff045f019fa27faabfa27f11ff013fa85fa27f11df9d5f989f11bf3fb294a5332be9c4caf88cfbd2e4ba657d32ebf32be22fee995f9d7f115f4cbafa66d7e6d7df3c7e9759d2d7e9975f75132ebef4bace96bf4cbafba899fdf7cc3fcc44fdd2dbf69d7f74b5fcb6fcf8fa65d7f0223eea4b6fce0fa65d7f1417e0fbe087fe77134c3ee995f4d30fcc7fce5fbe72fdd377f31ff397ef22709c25332be94bd2e4bb8910ff10df10bf7084f883f882fa65e7c40fc407d380fff0fdf0fbf96df74b5fcb6fd16fa7989f1f7525b7e757d343ff8a1ff4cdafcdafbd21dbee0ddf74b5fa66e7e6d7e6e7dd49d7f979f4d0ffbd2e0a3f74b5fa78ea24247c1efc107c05fddc4cdcfba5e7d354fe023fc7d3efba5e7c017e927dfc7be61fdef9ce730fefc5a76987f7cb7fcc3f87cfda61fe797c3dfdf2dfef9e3f7cf01d7f68da66fdf2dff30ff373f6975f9e5fa11f7cb7f85ffbe730fef0f5f0abf8da66fdf2dff6975f7847f83cf81fffadcf4cffcbdfcbcfbe67fed2dbf31ff3cbf699bf96df9f1f7cddfccafd08fda5d7e5b7e707df377f32be1e7f7e7a617e5efe5e7ef30bf0ea709c25294bd2e4bb09a603c7dd896df0eff4d1336be9c471353f3abe9c3b12dbf3abe9d62717dd896df979f4eb138be94876fcf01d7f673a66fd32d7ee975f4cb5fbdee0a1f74b5fa68ea24237c1dfc0f7e76e2662fdd89cc5fc65dfdf2dfee96ff8d24fb23e739d6b46d196df76232dbeec4b6f874fc65b7e6a7c39fdd873ad68cebfcc3fc65dfdd2eff196ff74bbf85cfbaa57e3196df7072fc65dfdd88cb7fbb152be0ebf2f7f196df97bf9b3f8cb6fcbdfce9fcc7fcbcfba74fef30bf2f7f30bf31ff307f7985f8cbbfcb6fcf8fda61fe61fe7cfe32dff2dbf383f6987f987f9f3f7e1d8761ceb3a2e8ba32dbeec4b6f871fc65b7e6a7c387dd897bf9b5f74b6fdc37fdd88cb6fcd4ff1d2d7f89c5f8cb6fcb6fceafba5afe5b7e7c7ec1bbf174675fe61fe32efee96bf8cb7fba5afe63fc2c7e63fdd196df77232f3ee995fb839fda32dbf69b9f8cbcfda61fe32eff1977f8cb7fc65dfdd1f39ceb3a2e8cb6fbb12dbe1b7f196df7625b7e757e32dbf353e1b3eec39d67462ec4b7f868fc7146bf3abeec59d18c65dfdd88cb6fb835fe3876270fc0dfe5efe32dbee995f8cb6fba657e32dbee995fbcd4fda617e32dbf79a9f8cb6fde60fdd8c50ffb1c9c27094a52f4b92ec26980d5f7625b7c34fd344cdafa70f9b3f4e23353e9c3b12dbf383e94cdafbe61fd2e73b12dfe1a3eec265aff143fef4b9cec268ec2680dbe06bf376132ebeec265d7e32efef96ff74b7fc6927d57739ceb3a2e8cb6fbb12dbe19ff196df9a9f0cdf76232dbeec39d3aff69e5f7463196ffa35f9f3f761d8985f9c1fb3a318cb7fbb11c3b1196df74daf835f819fcbdfc65b7dd32bf196df74cafc65b7e5efc32fefcb4c1fc65b7ef307f196dfbcd4fbb189b9f64f38c4eafa7094a52f4b92ec26980c9f7625b7c31fd344ccafa7130c5f4e2d353ee96df7625b7e7c7d297a5ce76132d7f89b9f762617e707de9739d84d1d84d2e063f376132ebeec265d7e32efef96ff74b7fc65b7d51fbdefa1bf7ce61fdf89e3f9d5fb3ed3c7ef9bbf9e3f0c3fb4f1fdaef860fbe6efdef0bff7ce61fde17bf3c7e177e173f31ff699bf7cddfda5d7df43ff437f36bf513f6a01fb4cdfbe84fed2ebefa13f069f02ffa1bfa0dfe50dfd30fd06fcbcfd0dfd30fda75fe807e797ed337f2dbf3e3efa13f995fa11fb4bafcb6fce0fbe84fe657e847e85fe95fe74aff6a3bfa17fa57f927294e1384a5ef73dd36be9997f9b5f0b7f74dafd97f85afa665fd38995f0b3f4e1297bdc163ee96bf4cdcfba89a1ffa01f9b5f9a9f9d5f4e1d36bf2dbf3abe9d62717dd36bf2dbf2f3e9d62717e86fe6d7ea27e837e837dd4dfe99fdf74fefa67f7c19fc0b7e6e9b5f9cc5fda5e7d3317f403fc9d3efda5e7e807e927df1f39ceb3a2e8cb6fbb119d7f74cafcebf857fc675fec0fc2b7dd32bee7055fbaa57e63fe32dbee0a9f8cbbfba657e32dfeea1ffb506fd00fcf2fcf1fc65dfdd36bf196ff74dafd4af832fd06fc675fe837e6cfe807f8ea6ff8cebfd06fd37fd0bfd2bfda95fe3477f42ff4aff1977f96df9f1fb4f1fcc3fcf9fc65bfe5b7e707ed3c7f30ff3e7f0cb9cec3b16745d174675fdd32bf3afe14ff19d7fb03f0a5f74cafbb0e96dfb051fc4287e2e8cbbfba6e7e32dfee995fa17f09ff7623543f353f373ee96bfc51ffc684fe5b7e757dd2d7f3aff47ff403f41bf403f3cbf3c7f1aa1f7723427ee9b5fa17f063fb4675fed3c7f19d7fb4f1fc6a87e32eff1a13f8cbbfbcf94a709c252f4b92ec269809df7625b7c26fd344e1384a5e9739d84d1d84d27367e9c466a7d387625b7e82fde9739d36bf2dff47feec267f7f1423e0bbe04ff374dafa65d7dd84cfefc78f96ff7623493ea0f9ce759d17465b7dd896df099f8cb6fcd4f84bfbb1196df761ceb3a318cb7fbb11c3b1196df762ce8c632dff30bf433eec3a6d7e5dfe8ffc16fc097e5efe33afee9fdf8cb6fba7f7e32dbee9b5fbd1dfda61fe33c7f7a49f8cb6fde6a7dd8c717e5294a0bfae5f095fa4e0fcfefccbfcb7fccbfcdafccbfe29443f417e127f49c5fa50ffcfef848f847f846fe2657f149b9fa3bf979fa4e2fcdafd0cfcdafd1ffe282fe82fe84fe7f7e6d7e6d7f1417f3fbf423e0b3e047f477f89fdf9b9f9d7fa13f61742fe117f387e113f387f79c3f9b3fbcc3fce1fcb6fdf1387f527f7087f085f083f9c3f9fff081f07ffbcbcf83ef83df83cf83bfd4af83afdc1cfea57e5b7c1c7c1bfe70ff80dbf373e0d7f2f3f7a1ff069f067fa95f065fa17f063fa95f9d7f061f05ff9c3f9b9f05dfe02dfcbcfd0bf82cfce1fcd9fcd9fce1ff270fe8d7e70fe5e7e70fe8d7e70fe8d7c02ff9387f46bf367f4fbf387f3b7f3cbf2f3f387f46be003f493f387f46bf353f433f387f45bf30ff3e7f387f3b7f2dbf3e7f387e0aff353e0abf8b278fc14fe6cfc147e6cfe61fe797e61fe797f930fe09fe09be097f3cbe093e08fe08bf30ff2f3e087e083e07fe07be077e073e06ffc035f9b9f033f979f031fa1ff02ff02df02bf029f9e5f9b9f027fe012fcbcfcf1f811fcf2ff26cfe88fe797e5e7e6cfe88fc087f9367f45bf3cbf2f3e03fe03beea673f4fd32bf3c7a72f7f397bf9b3f9cc1fcd9f80dfcbdfcd9fd98f80cfce60ffc02ffe995f9e3d397bfb4bdfce9fce6e7e5efe65fe730ff437f36bf3c50dfce837ed2f7f4dff3e4bdfcfefce8efe5efe6cfe5b7e757fd33ff32bf443f2f7f367f2dbf3abfe99ff995fa21f9c3f9b3f9b3f97bf9b3ff4cffcbdfcd9ffa67fe63fe8d7fd397f2f7f3b7f31ff397f1963198ff8de378de6a7e32dbf353e02bf796df8e26a7e757ef353f5a7e027f196df98ff011fbc6f1bcd4fc65dfef2dbf100ffbcbcfc65bfe85fe807e85fe37a57f8f2f2dbf100dfbcf1fc675fe70fc02fe63fef353f31ff46bf79a9f98ff9b3fbcd4fcc7fcedfde6a7e60fe867ef30ff30ff3e7f79a9fbcd4fcd4fd0cfbe38c663fe378de61feb4fea17e38bc6f353f196df9a9f009fbcd4fd69f803fc65b7e63fc017ef1bcc3fc65b7ef1bcc2fc66e7ef307f196dfa17fa01fa17f9e3f8cebfd0bfc6f353f1e5e927e33aff387e007f31ff32bf387e003f31ff79a9f98ff9e5fbcd4fcc7fcf2fde6a7e6a7e867ef353f7985f987fa19fbcd4fcb6fcf9fbf9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 48 0xe739ce73cc5f9e5cfd75f48e07ce739cf317e737ffa83f9ebf348e75cc6fce9fd1cf9a5a7d73a7e798bf99fff1d73a7f31bf3a7f30bf38be6975f969f983f969f969f9fdfccbcff67f7e5f7e7f7e5c7e7f7e6dfe7ffcc5fc197f8b4f18c973f64bbfc2b0641931ff637df64b9fb25dfe06f7f06418d379f84c2fb25cfe5a7cddfd9397f31bf31bf31bf337f31bf2d3e6abed98df6cc7fd1dfe65e7fb477f327f36ff48ff477f2e3f477e62be0c7fc52d08601a8421086637c350b02bda0dd7c300c021373f08434f3e1a858158021a860198dfacc2f86637e1397e0969fd9a5f86637c2198df98dfa39f0cc6f86637e637e72fc1b0cc6fcc6f8020969f0cc6f815b97bfa33fccbcff68cfcdc7e8cfe977e8cfe5c7e8cfe64fe8cfccffc187f8df2d6bd2e66fd6b6558b97bf99b7faf4b96bf5acdb7d8b62d4b98df985f5e993a7f2eff38beb96bf54ddffa931bf397eb64e9fce5fad5e98df36bf98df97bf98df54c6fd09fe65e7fb427e6d3f427f4bbf2e3f2e3f427f327e0bffc5a58120280a416e290212d3f30be000000302205014200a4084b4fcc2f80003025a7c0a02b731ff2d3e03190014815969f985f1781e14932ebe0acb4fcc2f89e878a49a02ad9cbfa1bfccbcff686fe96fe86fe5c7e86fe64fe86fcc4fe70fe6e7e86fe6dfd8dc21263fc90290a42b48a2a486290d9fcd97cd8fc90240a6c3e5215a435ff2a489290d77ca6b7f5359f240a6aff5985f22a1397e597bfacbbf90c697f4d9372d3e4355fda77edcc7fcb4f95ad296e515bf2b4b2f7e5349f54b5fcbcfe65e7fa6a7e6a3f36ff2fbf2e3f2e3f327f327e67be623e0bbfc7574a82a0a8b9628915a8795482c6e69fe834df415152c1122c5132b9057ecbb98df29a5fee5a7cb31ffbf6e5efd05349f4551544a48b2117acc2fa255985f45af307e8922d796ff9c3fccbcff66dfe5f7e70fe5c7e70fcd1fe70fe64fe70fccefe70fe8b7d8fca52d3f2d3f2d3f2969f9dbf94c1fcb4fcedfca60fe70fee68bfe9dbf94c2fcb4f9a1fcb4fca5a7e7ffe5307f2d3f3fff2341ff4bd2f3f2a39fa33f9519fcfffca8efe8cfe7ffe8cfccffe86fccf7e86fe5e7e8cfecafe5a7e76fe76ffd2d3fe9dbf9b3fa11ff4d9fcb4fcedffa76fe6cfe847fd367f387e677f387e673f2d3f46bf03a8efccdfe76fccd7e76fe60fe76fe88fe60fcccfeab7ccc7ccbfe6cfe707e60fe7c7ccb7ccafcca7cc9fe7ffcc97e60fcc8fcc87cc7fcc77e707e94fe93fcc6fcc67e7ffcc5fe8efcc57cc4fcc47cc3fe82fed6fe7efe76fcc37e76fe88fe88fc687e76fe6cfe7cfe847e6cfc55fe76fc507e6cfe847e847cc2fcc27e76fe867e00798bf3cb9f9e62fcf2e7f0985f615efbe61fd854fe7973f973f39cc1fce75b0c17dea2fdf39cb8fcf317e75b0cc39d650fe6534ed6cbafcbcfcbafd45fcbafd14fcdbfcbefcbafcb8f916f8f9f829ff13ef973f3cb9f9e62fcf2e7eb9d3f8142fbe61fe04cbe73983f9e62fe62fce798bf5c0c0fdea2fbf39ce7595df99473aea653cf26ccbfcbcfccbfd2cfcbcff665fea3fe65fe5c7c8afc7c7c147f898b25cfd857bf599ff8142fc2617d92e7ef987f54b7fb1860bf08181fc2617d90977f99bf7aa5bfe05c3f06418d65595ac94d835b307f2f3f307f5e7f2f3fd9b7f97df983f971f983f229f987fe263f7cdf37d9ef96ff987f996ffcdf69d1fb3ed2ebef973ff3e5efe8c7ecfb4bafbcc07ed3b4bafce62fef3b4bafce60fe797f32f3fd9b7f97df9e5f971faadf1eff9e5fe4f2f97ffa39a973f5153fca67fd44cbed985f54b9fc6617d52dfea9bbf517efb660fd45f7ed983f54b7fbe61fd52dfef96ff987f696efb54f2b9f7aa4a9941fbd44c7ef6c5b2eff30ff2f3f30ff313f2f3fd9b7f97df987f971f227f1edf987f04ff5c97cf97bf97af979fcc1fcb7f978fcb7f976f96df965f963f961f95bf955f952f94df948f946f940fcc3f930f92ffcc3fcc1f925fcc1f91efcc4fe6627e697e6b7e6bfe5ffe5ffc897c7afc137c12fd39f39ce798bf3cb9fcc5f977f9ceb84da5dbe799ff99ff3e8eb819a73ae637ccd3cc5f9e5cfe5cfcbafd7337f02e9f34bafb65dfcb9fcb97e4794a65ff332ff3cff3fbf2fbf32ff2f3f32ff2e3e447e3cfe087fc52fe5cfcf2e7e73971f9ce73acb87cb7fcb77cb6fce5b3e5afe5abe7973f2d3fa39f2d1f977f3167f966fcbbf9e67fe67fce799ff5958f957f98a8fca87ce7593ef93df98977c677ce48fe477f2f3f99a3f9a3f979fecdbfce7fcb8fcb8f910f8f2f820ff18df3cc5f9ce73cb9f9e62fcf2e7eb84da597e7d1cf2e7fa2c5f5c0ab7cd029ff394cf9cf317e72c9f593cf99b23cc5fae66feb30be6975f94c1fca532ff9997fecdbfcbefccbfcb8fccbfcbcf90ff8f1f81fff148f973f3cb9f9ce739ceb63d458fe799ff3cb9fb661fcf2e7e73ccff9e5cff458beb619873e975329a337e76b65d7f32ebf2e3f2ebf3cff32ff2fbf2ebf2e3e43be3c3e07bfc44f6b5ad6bac19337eb973f99bf9effb3cb0fd6b5ae1397f473ea82d7507f4f3ec99bf5960fccdf95ffa9f25ca6a975f9cbafcc1fcf7fcddfe66effb36ff2fbf377f2e3f3ffe437f377f2f3e077fc4d392e7ec2bdf6320577f064193a3e573e56fe56bf33fec977f84c2fb25cfda567ec973f8158f957fc0ab7d909cbfa39f6b0a4fd93d7e4efe4cfe4b7ed8348e7e5e7f3347f347f2f3f46ff36ff2fbf2e3f2e3e433e42fe073fc5838c6318d26d9e557e9975f34b9fcbafcf7f98c6329af9bbf29df31944ebe97a65d7cc553f33265d7cd317f39a65d7e530bf32bf9995fecdbfcbefccafcb8f90af8eff81bff2657e5e7d23e4b9fb0a9fd8c6aa0c831ea2a5f6ccffb25dfe130bec973f84c2fb25cfda547e543f029ff6418f9bbf29df92a64e7ef512cfbdad691bfcbcfe668fe68fe5e7e79fe6dfe5f7e5c7e5c7c84fc777c0d7e6e7d44f39ce739e62fcf2e7f33ff3dfebafa4537e739ca67ce798bf394bfccff94afaca4fcd23ccffe9731be4dbe6969ff0cbf9d73a7f31bf30be6975f969f9cbf983f9f1f969f969f9fdfccbcff67f7e5f7e7f7e5c7e7f7e6dfc83fc75fc0bff8bbb9cf2e7e7973f39ce7d2d8f5148f9e5cfe5cfca3fcf2e7e739cfa5b0ca7cc3f9e5cfcf33ffa5cc6f994f3cb9fb5b2ebf9975fecbafcb8fcfefd2dfcbafcb8f906f8eaf816ff1165ad6b5ad9564cdfae5cfe74fe7bfe5efe651beb5ad7507f3d7ec99bf5945fce9f944faa6b5cc6fcc2fd1cfabd2f7eb969ff2a5d7fd32ff307f3dff427f9979fed09fcbefd09fcb8fcfff905fd09fcdbf815ff14acc6f943fcc6fcb9fd4a17e637eb31bf598dfad18f941f940f93ffcb9fd65dfe637c9f7c9efc9e7eb4f3e4efe4ebe4e7f31bf30bf31bf2e7f2d3e4e3e4dfe46bf31be4dbf31bf31bf30bf473f2d3e4a3e32bf31bf2d3e467f2f3f9979fe935f934fcdbfd2efcb8fcb8f904f903f814ff1bee318c632a567cc3fa65d7cd2e7f32ff3dfe6318ca267f4bd32ebe6973f997f9eff31952d3fe9bbf997fb1932ebe698bf997f9efff7932ebf2d3f30bf36bf9979fecdafd2dfcdafcb8f902f8e9fcf2fcdcfcdafcdbfaa8a52a6efd44cbed5354f53d44c7e4c3e4bfea973f54bbfb4977daa792dfbd44b3ed257f983f255f54b9f929fcc2fa88d7e5a7d5e251ff4ddfccbfbdb30be487ed231f979fccbcff493fc937e6dfe5f7e5c7e5c7c80fc747c09ff8b3f5b2949b26de2497f3975f6cbbfcc1f924fc891fe4d9366d9cbafb4917e5a7db2d3f2d3fe243f9cbafcb4f920fce57983f985f9b3fccbcff66dfe5f7e6cfe5c7e6cfc7f7c087f9367e47fe9575b26c9b2983f6cb7fcdb36cbbfcc1f91efc88efe4d94c5fb65cfe6473f3691bfcb4fb65a7e67fda46bfe233ff348c7e530bf298bf9cc1fcaf307f30bf367f9979fecdbfcbefcd9fcb8fcd9f917f8fdf8fcfcd9fd16faafa3bf22df9dbf22bf9dbf983f9dbfa23f983f229faadf227f225f9b3fa11f983f979f223f221f21ff21df9fff21bf219f217f215f213f211f979fa53fa4ff20ff20df9fff20bf209f207f205f203f201f979fb5bf9fbf191f9dbf9b3f979f1fff979f9b3f1fdf1fbf1f9f1f7f1f5f9dbf979f72153be3e7f447e3e3f447f3dfe3dfe3dbe3d7f423e3d3e3cfe3cbe3c7e3c3e3bfe3bbe3b7e3b3e3afe3abe3a7e3a3e39fe39be31ff447e397f62ff3dbe393e38fe8035b2d3ed94bafb6926d9b21c5f94bafb6926cdf36cb4fccbfb692d3edf3e6d1c1f9e252ebf7983f983f9cad29b3fccc4fcd2fcd6fcd7fcd9fcccfcd9fce3fcf2fcecfcd9f80dfa339c27084e1084e138421088038be139c70fc273e82709c2c0ac060ac27384e13842708401969f09c27084210000909c273802009b269a3f374d39fe6993f34d3faa687c05ff88ae70ac210842b0ac2108440684e158615985f0acfa0d4270d4270865a7c30acbaf8561a8421141615858108420030490ac308080004b329a3f94f3ffa5f7e5327f29a7f94d0fce6e7d2068160000c0300020080c68e0f80e058000300c0008420300dacc1f80c7d02a038ea0580c030002109ab124062b5a2040609e67d98dffd0dfcbefce64fe734ff69a1f9f10ccb5fcb5fce9fccdfcc2fcb5fcbbfcb5fe29383f337e373f2eff2d7f2eff2d7f2dff49cbf997f9cbf96bfc52617c67fe66ff12ebf2dff2eff3e7f9ab1fb5ffb11f9aff97ff97ff9f3fb37f9d5fe268901b21bdf00000189223017299bf04b4fa412d3e0000421180b000001884602c1203412034531193411a74041a377e090047588025019ecfa79fdd2fbfe979ff4b8ffa687ddcf0c6fa45d0240048000000031244602d2373e048dbf8daf81209cdf0346e034469d00b4cb5f825a7d200780010922301691b3f000001884602d2357e019df008eb1004a031d974d1fbbae9cff971f971f993f9a1f771c317ea8e4000000901a000c4f1180c94bbf825a7c006c8001092230212977f024009012000c423018090047a824090a625265d7c469d01594c2f88029021ecfbb697dff4b8ffa5e7fd343f6e78627d2c681a0000000000313c4602db2d7e0f01206cb0068a627801e03640008423016000003108c0501ad19bf008eb1004a042799cb8fce79fe5efe5f7e72e3f39a1fb72630fe86af4b96bf5ad6b62d8b49a8bd2e5afe130bebd325dfd7a6e172d7eb58d9fc25dfd6c5b68b6198b51a0333f06995096ffccb7fcd1fcb7fcf3fcdbfcbefcb8fcb8fcb7fcd0fe388a6400901be987f00062f08c067a72fc00024009006c7fc35fe000842301804a4001884604b4fa46a7c1e1a5f197f008fe04bdf824298a5a7e7307e234e80969f94c1f8802682141bf9979fed06fcbefd06fcb8fd06fcdbfcc9fcd0fd06ff2837c617d86480d20e5efc4a0325efe72fc0000000048035be2189406000097bf3106250180f0012f7e090d6c1004d040531cc4a9d01094c1fd00fe65e7fb403f2fbf403f2e3f42ff343f403f36ff403fca01f183f4f76b5e97337eb5b14c5a4d32febd2e5afd6b1abf6298b519b307ebd325dfd72d7e9c1a92d3e353eb62d3430d1f8c9fb52d985f97bf64dafe65e7fb36be34ff36bf61ff2e3f2e3f327f343f36bfc4cba0901a0901a82dc52042530be00000d0480d0480d11452040034be00780d04bdf825efd051480347e094915b8a6090a53983f056530be29a2d3983f14a72dfe0aca617fd9f766dfe5f7fd2e3fe993ff0d0fce1ff3c303eae35b37c9b8936cf987f9cbafb65dfe61fc67fe433bf268cdfc9b37ce5d7da333fe197f7cbdf8cafd9f3975f78c9fce62fe61fe73983f9cc1fca617e797f32f3fd9b7f97df9e5f971f191f18ff9e5fe4f2f8bffa93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 48 0x84e108421384e1384e798bf0844044bf09c2139c2709ce887e10802a09ce1384e7449f0840009ce2fca67c20484273cb9f84e7445f0ac2c01812d3e15858030212977f004d9374d2fbe69a7f34bcf9a6dfe64fe687c2fff8affe8fa3e8fa39ce75ad26447f3e8fa3a22f9f4ca39f5cb5f9a8b96bf3e8fa3a21f9f4b439f5ce9f9a8b997f39d6b318e27ca5fce363e753299a4d1fd25e7e92fbf2e3f34ff327f343e17bfc4adad6b533ffa96bf99bf995f975f441fd690fff487bf337f4975f973f99ff96bf9d3fa4cbf9c3f94afccff8d7fccffcddfce5fd05fe6997e8a7e82fe5f7e5c7e69fe64fe687c2eff88f21084210ac2b5ccdf8421584e3121df8421085615ad0e7c2c380215ac210ac27008270856138021805815b25afc275a1bf81426ce5bfc010184d5655d54befaa69fd536ff29a1f54bcf85cff130631a86a18ca54bdfa8d4975f435f350c65292867e934bdfccbfcb6fce0f9a89c1a92d3f32fe85bfef24d33fe70be523ed4b65efdb36bf9989f9a5f9b5f97ff9b5f9aff97ff97ff999f9d9f9b5f0b7f4efad6b52e7f2e7f2d7f2d7f8a21afeb52e7f2e7f2d7f2d7f4a4cffea74fe5afe94383f28ff98bf995f98bf16df977f9c1fcce0ff682fe5f7e5c7e69fe64fe687c2cff884270ac210ac2b0842108462433f0ad6863e159f4138561804e097bf09c2b5cb5f85610842159c010ad92d7e158dc15856b084020b0200802acaa64fd546fea971f552dfb65c7d5327e163fc4ad38581084c15842108422018263217f8567d04e1586637c270c027098d40ac21304c108446584cc96bf0b049018303042001c2a08800027299a3f4cf3fa65c7d34b7ef971f993f9a1f4cdcfa5ae739ce739e67fd6b4990b7cfa39ce73ccffad663334749d9a3a4eb98df31a72fd531bf4b39fa59dfd2a27e92e3f3fbf4b7f633f343f513f73fe72e5294f9331ff32be974cafa6894a15fa6737ecec2509fdc97fa5efe61fe6efdc9997f9cdf381ff3a657fd307f2f7e998ff7bb0f9bbf96ff9f1f9d7fccc4fcd2fcebfcd7fcbffce3fcccfcecfcebfcd6fcebf857fa9f856108421585610856138c4857e15842b58421584e00a4210ac2b0b0e0104e10ac27004300b02b64b5f84eb429f02849004061495957552fbea9a7f54bcfca687d536fe157fc461f47d1cfa39ce75ad26427f3e8fa3a12f9f4ca39f5cb5f9a8b96bf3e8e73e995f7eb32e65fce75acc69ebf37ff38d6f9d4ca669347f4abffa4befcb8fcd3fcc9fcd0f854ff113ca5332be9a7932f7e9725344e1e847ee41df725c998ff419f4d1d2dbe9a4bdffa5efe61fe6efdc93f7f98ff37df7b9ee74ebfe6627e697e75fe667e6b7ea5fe5ffe71fe75fe667e75fc29fd2cd615842b09c2b0842108462423f09d7a0ad72d7e1421f0ac2b620ff8560505613af415856b085610802b0a0bf84e0505610ac2b6004137bf080200ab2a9a3f5755327eab21f971f9a7f54c9f851ff13ad6158421385610842108c483be15ad06fc275e82b0ac2b64e9f856068561385610ac2b5842008601381416042159c020b0200802acaa5c7d53cfea993f5523fb65c7d5327e143fc477585610856158421084231242b5ce9f856bd05615860158581585615842b0b82108d6c0a0af8580508c10856c008c1379f08c401ab2a9a3f54f3faa64fd548ff2e3f34fea993f74dcfa46842b5ac2b2e7f096bfac2f1419faa0bfd666fe15973f84b5fd612415f98df98df9d3f98df973f98df9d3f98df9d3f84b4f9fafd6617eb337f296df98dfacc2fcc2fcf7fd666fe52dff7975f95676ff32f3fd9b7f97df9dbf971f9dbf413f9dbf993f09ffe325a52952d3f26aa2e96df7d152d7f377f3e3ea5454d5454fa2a5afdb2d3ed53dd32befa2a74fe5a7cddfe5a7e32d3ef96ff969f98bf7c65dfdf2dfed977f9e3fccbcff678fe91fe5c7e69fe78fe64fe6a7e6e7e78fd047d595cb5fea717d72d7f096bf985f9f1f5e992d7f2eff3e3ebd2d72d7eb99bf5b172d7ec5a4d45ad8b62d4662d8b49a04cbeb6994c96ff979f96ffa59f96ffecddfcbefcb8fcd3fcb7fcd0fe3895b9f47d6a717ce7d4b9f9d67d24e7d1f47d68fa3cb9f9f4b96bf3e8d43e8e739d673198749d67318d9fc98fd94e52627e9da1f6fccbfcbefd6dfcd3fd8dfcd0f9fbc6350d4350ca338c6a1a86328c94a686d3660fcd474b6f9a8a32529a4b5f9b2f930fb5332fe6973f70b5faa5aff19c4d2fe0fafe6d7e5f7e5ffe71fe667e767f013be84f5ad510fea67fe88ff53a7fa40ffd6b52e7e81bf2d7faa203fa01fe8feff53a7f33ff32fe7efe6c7e4bfe383f313f43bf313f34be7e7e7d3f35bf2fbf2fff38ff333f3b3e88700c00180602c0000040100e640df01cda02cd2d7e040bf0186813e2488c9a00c039b40580c6000c21080734cff80fffc071b00b000c2108c9361f25df00807181394cd1fa7a93e7f4d61fcb8fcd3fcc9fcd0fa78a86308c2109225884310c43119280fe25a65afc4b36846124880be230dc2309625884310d2a188c4809636096310c434b086bfe2189431bb2e993f751bfb8f97e5efe5f7e5c7e69fdd327eee257e7d1ce739ceb398e7d6a717ce7d4b9f9d67d24e7d68e73ccffae5afce6330e93ace631aef92cfb299a7293cff4acbf997f97df971f9a7f993f9a1f3b1a0800003000a019b41004063500fc100400001800500c22080c019b2d7e5a82000180a018441356569adf92bf804081a5cfcb2f7e06892081a5cfca09e67d99f8fd0dfcbefce5c7e6803f327f343f3e27e8424daccdfc2b2e7f096bf983f9f1fac26d983fa9fffd666fe15973f84b5fd6126cb4fb692d3f2e7ed997ff43cdacc1f9acf92afd65299ff975facbbfd666fe5894c2fcbafce2fcab367f9979fecdbfcbefcd9fcb8fcd9f9fefcc9fcd0fcd9ff181631b86c18c832286448cc41a5c7f7e360d831906450c891a483496a360cce96bf20c8349123491d029abf8c92f7e36906f2114471151cc7b13effa01f97df971f9a7f8cc9fc4fe7e3c48f08461184912c4218862188c93f7f1184912c4b1086218862309699d3f12cd2d7e43f5f1186974caf88c4809634b274fc4b1887350d2c21aaf886250c6ecbbae993f71f1fd06fd23fcb8fcd3fba64fddc503294e1384a5e9725c9a60fcfdd84d1384e1297a5ce7268ec26933f1f4e227dfe9c3d2e73b12dfe99fdfc508f9a9f927fcdc9975f762754ff17bb11a49f7631423e81318995fc4c3fe25b7f12dbf83edf3ebf3e9f96df9d5fc4bcfccaf9f3fcc3fe25b7cf97e5b7f1597f2dbf383f8a1ff9e3f9b5f9d7f3e3f9d7fa3ffa19fc4dafd05fd1ff9a8f926f8dffcebfccafd6efcb6fceaf9f0fd53f8b4fcc3fcb6fcf9f9effd0cfcb6fd1ffd1ffb47d4300d4300c2b30be16425dfc2cacbbf857096bf2dc300c20109eef8421385815857096bf290f6fc213c1f0d4213858158560084213858158560204e70040d0c00a2aa52f3f2a8bf9514fcdbfcbefca5c7e5327f2337f08bfe2c9c0300d43009eb33fe18425dfc2bace9f857599bf2dc30084f77c35a843509c300ac2baccdf9487b3e108421386015856008421386a158560204e7004120d40a2aa5a7e5e7e5a7e967e5e7fb2d3f51ff2d3f2e3f2d3f327f2d3e66be113fc5e192e7ec977faccffb25dfe130bec973f7cc3fb25cfd8c8420c84b5fb1ea96ff81dffc19063595656b25360d6cc1fcbcfcc1fd78fcbcff66dfe5f7e60fe5c7e60fcccfe61ff88a2409044c6f9205a92058d6617c8a84b9f95d5977f21a3a24c7f90f6fcb721ecf96e4895b7983f22a32dfe54df04346858dca77be5215a4715244948822244b212899486cfe56b4a52c4ad2b8b154b5fde5e7ef313f2f3fd9b7f97dfbcb8fde64fee663f7087f65debf9eaf9e9f9e8fde373cff8cb7fde5b7e343cbf3bbf3adf3a9f9cdf3a7f89d1fce6fe0e77ce67ee723e71be70bf39be703f31fe6fbf39bf32be6ebe6dff7365f363fbcc1fcc1fdef7163fbcc1fde5b7ee69ff2dff3e3f313f9989f9a5f9adf9aff97ff97ff999f999f345f32ff085f083f71b08421a86153cdf084270c02b0ad053cbf0cc6fcc6f858109c300ac2b0042109c300ac2b014350c20793e13d662fc3084e5f857596bf0ae078fe0916278be787e139c01048350290a969fccb4fcf3fd19fcbefcb4fcbcfcb4fcb8fcb4fcc9fcb4f996f83eff195e018042783e108421384effc2b0ae6c7cef7ceefc2773e76fe76be1804ecfea0fe8e7c2763f0977f09d7fd41fd1cf857096bf05c300cc6fcc6f84331be1384e7fc2b0ace6fce5fc0138ff0842709bdf856159b9f9b6f80d87c273802015ff08a1f81469bea979fccd1fcd1fcbcff66dfe73fe5c7e5c7e64fe64fcd0fccafc1eff901a1a84210c0350c0270c02b0b1053adf0b02183262fc270c02b0c2b2efe00d42717e10d42757e13860158580284e7006a15d666fc35acc2f857596bf0d6b30be0922e0906a092252d3f9969fecdbfcbefcb4fcb8fcb4fcbcfcb4fcc9fcb4f994f83cff18a6018042108421385815856521d4f86637c300c2b30be13c25cfc120c02198df0c19317e138581585600842c09c2c0ac2b01027801a103430028aa96652e3f29e7f969f97df94b8fca64fe464fe0effc4f7ce739ce798bf3cb9fd61369d3f9ce73ae12d7f473e681ce798bf39d2fd41fd3cf99ab99bf3cc5fcc5fc8eb99bfaccdfcc2fce2f9a5d7e5307f294cbfe665ffb36ff2fbf32ff2e3f32ff2f3f3ffe64be0ebfc52392e7ec977f632108320c8b8e8feb33fec977f84c2fb25cfda743ec973f81cffc19096bf63595656b135ff6c1b1983fccc1fcc9fcbcfd1bfcdbfcbefcc1fcb8fcc1f991f839ff119e018042108421805816056521cef86637c300d4300c2b30be16425dfc120c02139bf0d4218568e7c2c0c2b2efe0084219ebf0b02c0ac040c200081a18014574b329a3f951bfcdbfcbefca5c7e5327f2341f071fe2a0bd2e5afd6b5ad8b62dc9399f5e972d7f0985f5e992d7f2eff38beb96bf6cb6faf4b59cbfc25dfd6c96bf977f5b56c6316a4c0e57e0d82a12dff996ff9a3f96ffa37f9b7f97df971f971f96ff993f06ffe285901a0681482dc52042530be000000301a0501a585c000180d0280a1145201c9f80c61005205453048524cbaf82b2985f14d0f14934056530bfecfbb36ff2fbfe971ff4c9ff8c87e70ff9e979f4c9806010842108601605815948723e198df0c0350c030acc2f8590973f0b2b2efe15c34109c7f86a10c02c0b02b2c2e108641379f0b02b010d77c30814a0695a0515ea96bf9665347f29e7f9b7f97df94b8fca64fe463fe0dbf373eb521084210d43098df985f09c350ac2cda0e37c2109c5f843509c4fcc6f9c3f84e1a85616002198df604e198df0ac331bf31bf397e0d84e700d2f842b98df9d3f0cc6fd6617c2b98df96bf0cc6fd6617c12dcc7fde5b7c12d3e198df03772d3f467f9979fed19fcbefd19fcb8fd19fcdbfd19fcc9fd19f98df834ff1ea421806010842c09c2c0ac2c290e17c3081c1f86010842c09c2c0ac2c00430acc2f84f0973f2dc300cc6fb0270cc6f8561580813c001801a198df034ad9665d94b8fd19fd2dfca5c7e5327f2319f067fe280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_144 : wideChunk book at2 at3 0 144 48 0x631a86d1a865192649b54368da319464a52654b9f9b4996bf34b5fa706a28c94a65afcd4f3e603ed499cac671dc269fcdafdc2fcb8fcd3fcc9fcd0fe3879b18995fc4c3fe25b7f12dbf89c1f9d5f96df9d5fa27f137f995f4b5f987fc4b6fcb6fcb6fe25b7e707f138bf3c7f36bf3aff3aff2dbf896dfa0bfc505fcfff97ffcd9fcb6fccafcb6fd08fccafd10fcd4fcc3fcb6fcf9fcc3fcf7fcb6fceafceafb07daa4e2f9a86975f35152dfe6a2706a2698350d4d18c696bf519c631a5d7d52dfe64a5265192949b47b7e5fbed499cac4c4fe2b17f1393f32bf33bf767f68ff693f693f813bf459b549c5f350d4351b307e6a26657cd44d306a18d337e6a68ca369c6319464a5265192949b47b3e5f7ed499cac5a1fe2967f1d995fa8ffb0bfb0bfb45fb45fc09cfa06d4a18ca338c6975f328d44a526a1a5d7cc9a3ea96ff351384e138351464a526d1ebf97cfb52672b19c771313f35bf35ff2fff38ff333f3b3f8135f3b1a65fcd46cc1f9a8e96df350d4a18d4519c631a5d7d52dfe64a5265192949b47abe5efed499cac4c4fe2627f134bf32bf35ff2fff38ff333f3b3f8133f3cb8c6a4cbfa8d2f7e6318d2ebe64cff997f4cdf51933499464f92699ffa511faa6efe5a7e6efd332bfe995f4e0d33ff4a21f3d3f2f5f969f49a5efd536bf9989f9a5f9b5f9aff9b5f9adf97ff9c7f999f9d9f9b5f131f55ba944cbf351b4983f9c1f351d496df9c1f350c6a1a932fea351c6319464a5265192949b47a3e5e7ed499cac4c4fe2967f134bf32bf2fbf2fff38ff333f3b3f812ff413ce97bf745cea4b6fd92c7e2e8ba387264fc5d31ff2f7f31ff32bee98ff995f7263fc5c81ff73cffb465b7ed307f1b4632dff196df8cb7fcd4fe6627e697e6b7e6bfe5ffe71fe6a7e667e6a7e667e6a7c4b7d47eb5ad4b9fea5afe5aff144c3fd6a887e5cfe7bff52d7f2d7f4a4b9fea5afe5afe943cdf2eff98bf1bdf99ff96ff977f9c1fcce0fcf3fd05fcbefd52fd52fd64fd64f88cff112e975f318c6975f3525d7d30fd46b18d32ff32fea9bbf325e9328c97a4d2e7ea96ff6a62fa70f995f4e0d2e7f44c1f3cbf2edf924d654cafe6657e697e6d7e6bfe657e627e5ffe71fe667e767e657c45fd40f39f47d1ce73ad8f5262f9f52e7f38be7d1cf33fe7973fd1d6c328fa3ea12e7f2eff38be7973f6e0f2e7e798bf3ad865425cfcf27cbafced3b612ebf9975f9e7f975f971f9fdf97df975f971f993f9a1f113fe298c6350d4a261f98ca324c9a1b544c1f368d2d7e634cbfaa5bfcc94a686d1b46a2a6efcd2e7ee977f34b5fa8c94a686d1e2f973fb53434b9fbb0a96bfc6713cff84bff9b5f97df971f9a7f993f9a1fc088fa85d6b5a4bdf973fd4b5fea9ad6a5cfe5cfe7bfe5afe7c7f54a4c5fe92eff58d4cdfcb9fcbafd0f0fcb97e5dfe707f3383f3cfe973fca11f97df971f9a7f993f9a1f409f5a9c5f39f5a39cfa62d2b99bf3eb4739f473ad6934baf9d2afcec599673ad6631e0f971f9d275329da545fd28a7e939ff2e3f34ff327f343f32bfc3bb59f415ae5afc270ac270ac296fe138921385615842b084210ad620182953e158581581415856b085610802b08421000277fe10040154bcfaabc7d5347eaeaa73fe5c7e69fd5343e9e24692248849108421884648929fc492503f8dc37092333a823a7424a44248c631246611d3a108631886611a6c7cb7fc4310cc2390433098ecba68fddd74e7fcb8fcd3fcc9fcd0fbb8e4b5f4998fa01972d7e0380cb99bf01c0b028071b007018d4018d40180634baf80c03014030920308c90252f80c39abf1244901806300061084030002108073bdf2ddf008030265e7d3313e99a3f4f5339ff2e3f34ff327f343e910ff58b92cfcd431a5d7cc65192c7cc95fe947e6a24bfa49fa48fe138350d32ff32fea323bfa519fd26997f5192847e93206f9ddf96df8e2fa4c2f7ea989fcce4fce4fcc4ff66b7e677e5ffe71fe667e767c437c42fd49ce1384270842109c27084404aff09cfa0a4af85227c060a3ef84e7084e7d04e139f4108028a3e109c2709c21000273b9f2d9f0812109d7f8560300c009b269a3f374d39fe69a7f3256fcc9fcd0f881ff140f3a55f9ce739e5cfcfa5a54fa53fa52fa51f9f4739f5a3cb9f9f487ff443eb465f3229fa27f9cfa3cb9f9f4b421f3205f9dbf96bf9daf96af9c6dfc6d7ce943f473e93ff337e6a24efcbaf8bbf8a4fcbcfe65e7fb36ff2fbf2e3f34fe937e933f327f343e203fc66f605810b021084210ac2720d25fc292be16056c487f0342c0b1810b021585613802c0842158561380613b3f084ebfc270040a080c16372d9a3f6f5b39ff2e3f34fed9a1f6d22f87fff123e318c8320c84b5fb3540ff357e927ec641906231fc25afd9a6b20c83107fe12d7ecd35027ea0fe8e7d9507f473f5d7f317f39bf5d7eda53f83690977f9fffccbcff66dfe5f7e5c7e69fe7ffe687e7ffe917c3f7f8a8a70ac2b0ac2158421084231248f85691fe91be138d22fc270a44f85615b121fc0a0ac2b5842b0840158421080413b1f080200ab2a993f54d1fabaa9cff971f9a7f54c9f87dff1186318c63354e4e13436a9383e6318ca52532d7f2d7e9a1b549c5f3194a4a689a1b572cff338c9a1a62fe2d4d1b2eff8ce3b8a5bf971f9a7f9a9f9a1f96dfa2dfc242fa109c2b0ac2b0856108421088060ad20fd207c270ad88ffe13851f7c2b0b02b12d32d7e15ac21584220ac21084000966f84000055954d1faa68fd5d54e7fcb8fcd3faa687d3c4494a96ff52a4d6cb7faa916aa6efd4da23afbdcf54b7fa25fa9b2dfea47bf42bf73d52d7e75be597f27c9f8b4c3fbf0a99bf975f9eff8ca61ff330ffd9adf9aff97ff9c7f987f989f999f9d9f987f0f9f4fbcfa3e8fa39f473ad69323df9f5a9c5f3e8fad1ce798bf5acc644df3a22f9f4ca39f5cb5f9a86a1d127ceb5ccdf98d2ebe757e593e749c5d7d94cd3b4479fa563fcb8fcd3fcc9fcd0f87aff12dea1a86a18c6699c634cbf9a8ea4b6fce0f9a89c1a86323bfb688ebef4a4ca525077d26d1d4f963fb5e672b19c4bffe2697e6b7e6bfe5ffe5ffe667e767f01e3e7fb9ce7d1ce73ad69323bf9f5aa21f39f5a3b16659f5a3b34749f473ad6634c6fccff9fc752a99a514fd25c7e939ff3fbf2e3f327f343e1dbfc385cfa39ce739d6b4991d7cfa3b34791f4739cf317eb598ccd4c5f962f9e475b0c654299a4b8fd25f7e92e3f32ff3cff307f343e1d7fc353294a66f8bdd84d1297bdd32bf2dfee4a1dfa6737dcec251cfdc9a4e6f9d3fcdd89cc1fba719bb0f96ff96dfccb6fcd2fcd6fcd7fcbffce3fcccfcecfcb6fcc4fcb6f874fa22e73e8fa39ce762d26473f3e8fa3e8e73ad6659d1c7cfa651cfae5afcd45cb5f9cfa657dfacc6a79f3a5f3a4ea65334ed2917e9643f2e3f34ff327f343e1cbfc3f9384d1299a5c9726732fe9c451bfd3474b6fa68f467f725d32bf2dfee4d90cfec972501fe2747ef73dce96dfccb6fcccfcc4fcc4fcd6fcd7fcbffce3fcb6fcccfcb6f871fa22842b5ac25afeb2e7f096bfac2f146ffaa30fd612d7f5973f84b5fd666fe1284c6fce5fc2637e5cfe13a7f31bf0ba02fd6617eb337f2a8befd6617e617e7bfeb337f296dfbcbafcab3b7f9979fecdbfcbefcedfcb8fcedfa36fcedfcc9f86fff17f6b6ce9364d8ba5b7e746cb5fcb6fcf8fc917fe4d9366e96bf9d1b2d7f31ff2f7f31fee8ba747235fc8e87e53b4e5b7e5317f38cbbfce5bfe52eff353f9979fecdbfcbefcb8fcd3fcd4fcc9fcd4ff26a7d1a7d48d61584e15842b0842108462467f09d7a0ad72d7e1465f0ac2b6231f85605056159f41585187c27022ff84e15ac215856c0056108420104e7fc200802acaa68fd5327eaabff54e7fcb8fcd3faa64fc377f8a1a5294bd314a52f4b9c9a4b5fbd2e7393476128bbf72abf9b92ec265d7e2f76232dbf2dbf996dfecd6fcd7fcbffce3fcd4fcecfcb6f86dfcb6fcc4f9d7e73e8fa39ce762d2645df3e8fa3e8e73ad6634c5fe8e8b7e7d2e74fd72d7e6a1a873e96b350c727e553e749e5efd94cd3b4459fa561fcb8fcd3fcc9fcd0f86bff1035e972d7f0985f5e992efebd2e5afd6b5ccdfc16c5a4d45ae66fe12dfeb62d2b6318b51b502a7f5a60a54b7fcbcfcb7fcc4fcb7fcf3fcddfcbefcb8fcd3fcb7fcd0fe26e7d10ea1a86a18c6519c634cbf9a8a983f351d2dbe6a18d32fea96ff32529a4b5fa8c94a4da391f2a5f6a4d2e7ee563389c9fc4d2fccafcd7fcbffce3fcccfcecfe0357d04e018042108421805610880a0a8300ae1a0d43008541a85618565bfc2b08450585810b0260840058601100c160602480c004b329a3f94f3fbe5f7e52e3f2457f94d0fbe6e7d12c215ad615973f84b5fd60f54c1fd55584b5fd65cfe12d7f584a131bf397f31bf5973f98df9d3f98df83d55985faca5aacbbfd662fe5854bafcab3b7f9979fecdbfcbefcedfcb8fcedfa2afcedfcd0fcd9ff146d61584e1585615842108422018275e82b5cb5f8514fc2b0b02b12d32d7e158567d0561504e1604e15ac2a0ac2c0ac4b4cbaf8421080070951f84400015954d1faa68fd52f3ea9cff971f9a7f54d0fa66e7d44dad6b99bf5ad4b62d26997f5ea5afe717d68a3e89feb62d32ebf2d7eb5ccbfe96a5e98b6198b51a67fce3fca87e5a7d2652a6d7f363ff453f36bfd9b5f9cff971f9a7f993f9a1f9b5f9b9f4af084b7f98d585615824d2dfe6d42b0d560a329489be9724d2d7f529ffaa4d5abe8692a61ff330ffd9b7f97df971f9a7f987f9e7f993f9a1f987f9b9f3bb6b5ad6b62d8b96bf52e5afd6b5ae0b5ad8c52f4a36ae53beb52d345b5696cb7fe65bffb2dff2fbf2e3f34ff353f343f2dfe1a3f89e7f3634a52a5a7e65fd4d9bbf5526efe707e63fd4a5225fa9b2dfea447f9bbf441f43bfb3d52d3f32fe85bef97bf7aa74fce37ca6fe5a7fd2d3ef995f97bf987f7e153a7f2ebf3dff31fed9e3fccc4fcd2fcf1fccefcbffce3fcf1fcd6fcccfcecfcf1f861fb16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_192 : wideChunk book at2 at3 0 192 2 0xfad4e2f9cfad1ce7d31695ccdf9f5a39ceb5a572d7e73e8f2e7e75accb39d6b318f77cc1fce93a994a59fa545fd2d37e951ff54bf54bf593f593f8e1dd842b5ac25afeb2e7f096bfaccdfc26d983faa5bfd615973f84b5fd61284c6fc2637e5cfe637e74fe637e12d3edacc2fd662fe55acc2fcc2fcf7fd666fe52dff2975f95676ff32f3fd9b7f97df9dbf971f9dbf971f9dbf9a1f9b3fe2d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 194 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_48)) (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_144))) (wideChunkSafe sound3 g2_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 194
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 28 0xd510fea717e5cfe7bff538bf2eff433f2d7f3e3f89d5f96bf131fd4e2fce2feb4307f2e7fa96bf96bfc505eff5a163f973f9effd4b5fcb5fd25afe5cff52d7f2d7f4a070f856fcc5fe262fe5bfe5dfe707e5e7e707ea2fe707e8a7e6dfe5f7e5c7e69fe64fe687c0eff8d3f538bfa9c5f99ffa23fd4e2fcb5fd1ffccdfcf8fe2757e66fc3eff5a183fd510fd10fcb9fea887e5afe66ff14179fd6a5cff52d7f337f4a4b9fea5afe74fe940dff0abf99ff995f99ff9bbf9cbfa0bf979fa0bfa59f979fed05fd47fcb8fcd3fcc9fcd0f81cff19a4b5fce2fcb5fcf8fce9fd28fcb5fcf8fcc2f8c0fcb5fce2fe2757e5afe717e5afe5afe66fe66fe5dfe5afe5dfe7c7e7c7f149c1f99bf161f977f96bf977f96bf96ff96bf9cbf9d3f9cbf96bf9bbfa4c2f86efccdfcc3fcc2fcb7fcbbfcf9fcbcfcf9fd78fcbcff66dfe5f7e5c7e69fe7cfe687e757f8ebb18995fc4c3fe25b7f189c1f9d5f995f15ff987fc4b6fcb6fcb6fe25b7e707f138bf3c7f36bf3aff3aff2dbf896df9c1fc0bffcfff853fcd9fcb6fccafcb6fce0fccafd11fcd4fcc3fcb6fce0fcc3fd0cfd13fe65e7fb36ff2fbf2e3f34ff327f343f44ffca27f17df68d49c5fa098fccbfd28fd03efe5bfe7cfe938bf2dbf433f49c5fa505fd05efe5d7e847e82f3f2dff3e7f49c1fc4eafd2707f1383f3abf2ebe2bbf2dff4c63149bbf997f995f995fc503e7c36fc297e60ff12ebf2dbf2dff3abf2f3f3abf313f2f3fd9b7f97df971f9a7f993f9a1f9d5f037f71377f175f173f171f9f3f9c1f16ff9c1f16bf15bf14bf147f141f13df135f12ff121f117f10df107f9d5f0f7f0f5f0d9f0a3f07df9d5fa11f057f9f3f989fccc4fcd2fcd6fcd7fcbffce3fcccfcecf81af819fa92d6b5ad510fea717e887c5b7e5cff52d7f337f32bf2ebe2d7faa51fa51f973fa9dfd4b5fccdfd25d7e5cff52d7f337f4975f973f9eff98bf169f96bf9f1f99bfa3ffa4e0fcbafcf7f8b3f8b2f86bf850fccff839fd30fcddfce5fd05fe682fe79feb97e5f7e82fe5e7e5c7e69fe64fe687c0aff8e6f538bfa9c5fd6858ff5a973fd4b5f8b0f8aff8aef8adf8acf8abfea717c557c54fc547e7c7e829fe29bf3e3faa51fa51f973fd0a2fcb5f89bfd04a7c49fe5cff52d7e20bf40f3f0d5f09ff07bf071f05df053f043f979fccd1fcd1fcbcff66dfe73fe5c7e69fe64fe687c0a7f8d965cfe5cfe7bfe5cfe5cfe62fe62fe62fe7bfe5cfe717e66fe5dfe61fe5bfc52fe5cfea77e5cfe62fe717c50fe66fe5dfe5d7e5bfc497c47fe5cfe62fe7bfe5cfc527c42fe5dfe5d7e5bfc34fc277e67fc1bfe67fe66fe7c7e72fea7fe5d7e707e6efe847c147e617e847f3423fd9b7f97df971f9a7fa11f979f993f9a1f027fe3ffd4e2fea717f5ad6a62ff52d7f2d7f8a0a3fea947f538bf2eff38bf433f537fa9c5fc4eafea717f5a145f98bf9c5f143f99bf96bf975f96bf973f973f96bf103fa50347c26fe62fc1b7e62fe5bfe5bfe707f3383f2e3f383f3cff36ff2fbf2e3f2e3f327f343e04bfc6892d7f2d7f2d7f2d7f337f337f30bf2eff2eff3e3f2d7f38bf2dbf8141f96bf96bf99bf99bf977fa3ff9eff96ff977f119f96bfa93f977f977f9f1f96bf13ff96ffc549f867fce9fcbbfcf8fce9fd11fcb6fce9fcc1fcc2fcb7fce0fcc3fcf9fcf9fe67cffb36ff2fbf2e3f34ff327f343f3e7f2f3e047fc7732d7f38bf2d7f3e3f2d7f2d7f337f337f2eff2d7f2eff2d7f2dbf813df9d3fa51f96bf9f1f985f13bf96bf9c5f96df139f96bf9c5f99bf137f977f96bf977fa3ff9eff96ff96bf9cbf113f9cbf96bf96df0f1f985f0cdf99bf96df05bf96ff977f9f3fccf9fcc9fcbcfd1bfcdbfcbefcb8fcd3fcf9fcc9f810ff1e7d294a4bafcbafcc1fcb7fcb6fe04d7f1383f49c5f9c1fa9bfa525d7e5d7e5bfe5bff1417e247f2ebf496ff96ffc631383f4133f0c7f095f997f96df995fc4e0fccbfd11fcd4fcc1fe2707e60fe867e757f33abfd9b7f97df971f9a7f993f9a1f01ffe4eafcbcfb3496bf9c5f96bf131f96bf96bf975fa4b7fcb5fcbbfcb5fe2825ff32ff4a3f2d7f3e3e25be257f2d7f38bf2eff433f2d7f38bf2ebe253e24ff2dfe24bf2d7f2eff2d7f8a0bf123f9bbf111f995f101fc503bfc317c24fc1e7f12ebf2dff2dff2f3f99a3f9a3f979f9e7f9b7f97df971f9a7f993f9a1f01df9b9f7912e7f2e7f2e7f2e7f4c3f2e7f317f3dff2e7f38bf53bf537f337f397f3c7f377e243f2e7f2e7e23ff2e7f317f3dff2e7e23bf53be237e233f397f2ebf377f4c3f4a3e21ff337f543f2ebf427e187e123f4c3e0d3f4c3f337f47ff543f53ff2ebf383f427f47ff423f537f477f4aff653f9979fed94fcbefcb8fcd3fd94fcdbfcc9fcd0f80bff217eb5a9c5fd4e2feb52e7f2e7f2d7f3a7f36bf32fe22ffa9c5fa21f115fd4e2feb52e7f2e7f2d7e227f4111faa1fa51fa19fa9bfd4e2fcdafceafea717e987e947c43fe9bfe9bfe7f7e7f7c307c23fe62fe6d7e62fc137c107eb97f32f3fdae5f971fae5fa5bf971f971f993f9a1f015fe38096bf96bf96bf96bf99bf96bf977f9cbf977f9f1f96bf9c5f9d7f995f10df96bf96bf10bf96bfa93f9cbf977f9f1f96bf109f96ff995f99bfa6ffaa1fa9ffa9df96ff9b5fa93f0bffa6ff977fa3ffa6ffa23f067fa6ffa3bfa57f96ff9c1f9e3f9f3facdfccbcff6b37e5f7e5c7e69fe64fe687eb37e6dfc04ff8f3e5afe5afe5afe717e5afe7c7e66fe74fe5dfe5afe5dfe5afe75fe657c41fe5afe717e5afe7c7e66fc417e5dfc40fe5dfe5afe5bfc407e95fc3ffe5afe717e84fc3f7e5afe8ffea87e9bfea87ea7fea77e84fc39fe95fc2f7e66fe75fe78fe84fe5dfeb37f32f3fdacdf993f9b7fa47f971f9a7facdf993f011fe3cfa52949fdfa4b7fcddfcb6fe2757f1383f49c5fa0bfa9bfa525d7e92dff2dbf8c62707e938bf417f537f2ebf3fbf2dff427f36bf417f417e16fe113f3fbf2dbf3fbf89c1f9fdfa23f9e3f9e3fc4e0fd1dfd0cfd5dfe65e7fb577f4b7f2e3f34ff327f343f44ff373f577f36fed7e94a505fd03efe5d7e92dff4c53140f9f0f7f0f5fa4e2fd27c7e5d7c3cfe5bfe980f1fc503bfc3b7c3afe938be1d3f433f4a3ffa13f9fdf9b5f0e7f9b5fa0bfa0bf0b5f087f077f9b5f975f059f04bf96ff979fccbcff4397c38fe6dfe5f7e5c7e69fe64fe687c03ff8d2695fc387e8d7c37fe8d7e617e8d7e88fe617c377e8d7e7c7e617e7c7e7ffc36fc367c35fc357c34fc347ea4fc33fe617c337ea4fe7c7c32fc327c31fc317c30fc307ea4fc2ffe95fc2f7ea4fe8ffc2efc2e7c2dfc2d7e8d7e88fe88fc18fe8d7e76fc11fe8d7c0f7e76fe7cfc2cfe7cfe5e7f32f3fd9b7f97df971f971f993f993f0b1f0aff009fe43fa9df0adfa23f0abfa23f9effa9ff0a9f0a7f0a5f0a3f0a1f09ff09df09bf099f097f095f093f091f08ff08df08bf089f087f061fa23f085f083f979fccbcff66dfe5f7e5c7e5c7c207c1ffc01ff89be62fe62fe67fe67fe67fe887e62fe717e67fe62fe74fe66fe6cfe60fc1f7e67fc1efe67fe887e62fe717e67fe62fe74fe66fe65fc1e7e987e947e62fe717e987e62fe9bfe66fe7f7c1dfe6cfe757e67fe887e8d7e88fe88fe6cfe67fe76fe72feb3ff32f3fd9b7f97dfacff993facff9a7fb95f9a1f005fe3bfc62657e657e61fe61fe5b7e61fe5b7f13abf2dbf383f89f1f9d5f075f073f071f06ff06df96df96df96dfc4b6fce0fe01afc1a7e6d7c19fe75fe5b7e6d7e5b7e707e6d7c197c18fc187e6cfe6cfe88fea7fe6a7e6cfe6a7e7cfe6cfe867e89ff32f3fd9b7f97df971f971f993f9a1fa27fe513f82ffbad98bf98bf99ff99ff99ffa21f98bf9c5f99ff98bf9d3f985f995f975fa11fa61f05df99ffa21f98bf9c5f99ff98bf9d3f05bf995f975fa61fa51f98bf9c5fa61f98bfa6ff9e3f9fdf975f059fa35fa23fa19fa9bf99ffa21fa35fa23f99ff9b3fa23fa9ff9dbf9bbfacffccbcff66dfe5f7eb3fe5c7eb3fe69fe64fe687eaafe6e7e054b7fcb7fcddfcddfcc1fcc1fcc1fcb7fcd4fcb6f82bfcc3fce0fcb7fcf8fcf9f82afcddf829f828fcb7fcc1fcb7fcd4fcb7fcc3fce0fcb7f827fd1df826fd1dfd09fcf1f825fcc3fce0fd09f824fcedf823fcedfcd4fcedfcc3fcf9fcedfd11fcd4fd0cfd0cfd42fe65e7fb36ff2fbf2e3f34ff50bf327e007fca85f045f7df2eff2eff397f397f30bf2eff30bf3dff2eff38bf30bf2eff30ff2dff3e7f397e087f30bf2dff30bf3dff2eff38bf30bf2eff307f2dff4afe083f4aff53bf2eff47ff4aff2eff3c7f2dff46be07ff397f443f46be07bf397f367f377f353f433f433f65bf9979fecdbfcbefcb8fcd3fd96fcc9fd96fcd0fd42fd3efbdaabbf03bfaabf039fa85f9d5fa27f9d5fa27fe4eaf81bf81af819fd13f818f817f816fceafcbcf815f814f813f812f811f810f80fff0077e6e7c06fe5e7c067e87fc05fc057c04fc047e89fe6e7c03ff801bf2f3f577e017e013e00fe00bf44ffcaabf9b9fa27f979faabfaa7f003fe542fd3efd13fcbcf800fd24fbd9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 28 := (wideChunkSafe sound2 g1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 28
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x2e37c0dfee3fc0d7ee47ea6fee4fc0cfc0c7c0bfc0b7c0afc0a7c09fc097c08fc087c07fc077c06fc067c05fc057c04fc047c03fc037c02fc027c01fc017c00fe5e7f32f3fd9b7f97df971f9a7f993f9a1f001fe29f = true := by decide +kernel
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
end BudgetB11U2
namespace BudgetB10U3
open SixInputPrefix SixInputCompact MorningSuffix
def shortCode (s : Nat) : Nat := if s % 32 = 31 then (s >>> 5) % 1024 else 284 + s % 32
def shortTail (s : Nat) : Nat := if s % 32 = 31 then s >>> 15 else s >>> 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 284 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-284]?.getD 0) && wideEdges book next width ts tail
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
  let xs := wordsFor roots ((code/4) % 64) ++ wideExtras dict 6 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def widePageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (wideDecodeState dict total (fieldsAt pages width i)) else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def book : Codebook := ⟨[],#[0x7,0xb,0x13,0x23,0x43,0x83,0x1b,0xf,0x33,0x17,0x103,0x2b,0x27,0x4b,0x63,0x53,0x93,0xc3,0x47,0x8b,0xa3,0x183,0x37,0x73,0x87,0x3b,0x6b,0xe3,0x67,0x1f,0x113,0xe30080,0xd3,0xc7,0x123,0xe30860,0x2f9e180,0x203,0x4f,0x2f,0x10b,0xe30824,0xf1c180,0x5b,0xcb,0xb3,0x143,0x9b,0x57,0x5551c0,0xe308a0,0x171c124,0x61,0x107,0x97,0x1e71454,0x7b,0x1a3,0x1c3,0x590430,0xab,0x1154590,0xe7,0x163,0xa7,0xf1c554,0xf3,0x124830,0x31d6590,0x193,0x124860,0x11c1060,0x3f,0x830490,0x115451c,0x8f,0xf1c388,0x2e9861c,0x77,0x71,0x133,0x51c388,0x8610c0,0xe1,0x18b,0xdb,0x31c1060,0x45,0x6f,0xc1,0x303,0xeb,0x145451c,0x1248a0,0x5f,0x1755124,0x31c590,0xf2ca68,0x1755060,0x25d71c0,0x31,0xcf,0x51,0xf1c698,0x69,0xbb,0x5550c0,0x824180,0x1e68a2c,0x2f9e590,0x153,0xf1c590,0x49,0x187,0xe30490,0xf1c288,0x1060830,0xb7,0x12b,0x430824,0x171c32c,0x51c32c,0xa2c31c,0x259e388,0x2f9e388,0x9f,0x51c288,0x51c698,0x17551c0,0x2590430,0x37d71c0,0xc9,0x213,0x239e590,0x25,0x4d,0x55,0xb1,0x11b,0x14b,0x1e3,0x243,0x283,0x31c490,0x31c554,0x51c180,0x29,0x59,0x65,0x61c554,0x14d3698,0x31c3698,0x37d7180,0x1c1,0x223,0x11c590,0x15,0xaf,0xd7,0xe9,0x127,0x147,0x1d1,0x4308a0,0xf1d754,0xd1,0xf24180,0x11c3698,0x2fa6180,0x75,0x117,0x1c9,0x61c124,0x6308a0,0x69b6c0,0x171c388,0x259e180,0x379e388,0x35,0x79,0xa1,0xfb,0x82411c,0xe1c554,0x171c430,0x1755430,0x1e60824,0x219e590,0x379e180,0xd9,0xf1,0x129,0xe30454,0xf34590,0x171cf24,0x1e714d0,0x2fb6590,0x3fef3c8,0x2d,0xb5,0xc5,0x111,0x161,0x11c554,0x51c124,0x534f2c,0x171c180,0x3fe71c0,0x39,0x85,0xb9,0x181,0x191,0x20b,0x11c490,0x51c080,0x555060,0x61cf24,0x61d754,0x630860,0xe71454,0xf24860,0x11554d0,0x115571c,0x1454124,0x145571c,0x171c530,0x171c630,0x1f6d3c8,0x369861c,0xcd,0x173,0x1d3,0x313,0x11c430,0x11c698,0x14d171c,0x171ce30,0x17554d0,0x91,0xa5,0xe5,0x115,0x121,0x125,0x151,0x169,0x16b,0x171,0x195,0x19b,0x1b3,0x1c5,0x1c7,0x291,0x403,0x11c530,0x31c698,0xa69e70,0xe1c080,0x1471e68,0x1671454,0x171c590,0x1754430,0x1754590,0x1f651c0,0x33cb690,0x33cb6d0,0x379e590,0x37d6590,0x3fef388,0xd,0x1d,0x6d,0x95,0xa9,0xad,0x109,0x131,0x13b,0x15b,0x185,0x189,0x1cb,0x263,0x2c3,0x301,0x343,0x383,0x388260,0x830e1c,0x861e70,0xf1c080,0xf24830,0xf551c0,0x1471e60,0x1754124,0x1754180,0x1e30824,0x25936c8,0x2fd71c0,0x31c36d0,0x37d6180]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0x55555555,0xffffffff,0xff000000ff,0x3f3f00003f3f,0x555500005555,0xaaaa0000aaaa,0xcccc0000cccc,0xffff0000ffff,0x3f003f003f003f,0x55005500550055,0xcc00cc00cc00cc,0xd500d500d500d5,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xf0f0fff0f0f0fff,0x2a2a2a2a2a2a2a2a,0x3030303030303030,0x3333333333333333,0x3f2a3f2a3f2a3f2a,0x3f3f3f3f3f3f3f3f,0x5555555500000000,0x5555555555555555,0xaaaaaaaaffffffff,0xc0c0c0c0c0c0c0c0,0xc0d5c0d5c0d5c0d5,0xcfcfcfcfcfcfcfcf,0xd5d5d5d5d5d5d5d5,0xf0f05050f0f05050,0xf0f0f000f0f0f000,0xff2aff2aff2aff2a,0xff33ff33ff33ff33,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffff00ccffff00cc,0xffff3333ffff3333,0xffff5555ffff5555,0xffffaaaaffffaaaa,0xffffc0c0ffffc0c0,0xffffff00ffffff00,0xffffffffaaaaaaaa]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 13 1 8 #[0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 12 17 14 #[0x9ffe5ff83fd8ff63dc27e23f88be37f8dde3bf8eee4bf92f65bf96fa,0x287f]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 11 96 20 #[0x24fe816fa616fe616f6588fd58dfd58efd58eed592fd592f55957a9d6fa916fa616fa616f2016fd,0x812fe01ffe612f648efda12769d2f6952f68d2f6812f67d2f6011f648ef5a167a0157e9d6fe956fa,0x34bdea0e7e9cefe94efe80efe60eee60ee601af6a0e6e9ceee94eee80eee68ee6a127e9d2fe023fe,0xa083e808be608be608b6207be206bea0d7e9cdde80dde60dfe60df600bfea0d5e94dde60dde60dd6,0x818f7614f6014f69c27e9427e8027e6027e602760177ea087e9c8be948be608fe608f6007fe006fe,0x17ea277f01dff003fe005fea207b00afea187f9d8ff818ff014fea18779d8f7998f7958f7858f7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 10 221 26 #[0x1647d675957a01d5be80716fa9d85be98595729d85bca6616f29185bca1616f26d85bc80a167900055f409d6fd0185bf40616f5,0x1a5bd6858e6901539b6758eed6963b9685927901549f67592fd0235bf407d6fd6164bd685927101549d67592f58d64bd5f592f5,0x61623f58588f50161ff6858d7901535f5858dfd61637d4058bfd0002bf6858e7901539f6758efd0243bf6058ef96163bb5858ee5,0x9d85bfa0616fa01653f686167201855da7616f69985bda5616f202463da1616f68185bc806d8f661653d40594f5a1621e405487d,0x2547d80811f6a1239d6748ef59523bd6348ef58123bd5f48ef50144bd40014f5a2759e809d57e01d5bf80583fd00073fa86167a,0x287dfa8612769d84bda0612f6a1239f6748efd8123bf40014fda2749d80752f6a2349da8812720122bd687d27602845d809d1f6,0x2869d809daf60256bd8081af6a2739ba880e6a00e2bb6868e669da3b9a568ee681a3b9a89d27e01d4bf80a237ea2049e8048afd,0x22377a89ce7e01d3bb80383fd00e17f6880e7a00e2bf6860e6e9d83bba060eeea18399a760ee69983b9a560ee68583b9a060ee6,0x8183778050dfda1835da760dd699837da160dd68183759850df501437d40a0b7e0008bfa860d5ea18355a660dd6958375a834b5e,0x1423d40a077e0181bda88083aa1820fa0608bea1820da1608b681822da82073e6081ada89cd5e01d377a880d5aa1835fa760dde,0x95809da16027681809d809d77e0185dda89c83e01d22fa86087e9d822f80508fda1821da7608b699822da5608b685823d98508f5,0x9d853d80994f602153da0614f601843d80a147602753d80954f602053d80510f601853d407427e9d809fa06027e9d809da660276,0x2753f80814fe01805da89d87701d639c0603f6a2661de7998b701813d80605f6a2161de7858d701827da8818730182bda861476,0x9c17e02875fc000ffe0280df808017a02829e806017ea2761fc0758ef0180ffa88187b0182bf80a147e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 9 284 32 #[0x1d616e29e6616b201c616e29e1616d29db616f20289d6790009d57d000756fd02861679027616fd0286167100061575027616f5026616f5021616f50006d8f5,0x1d592fd0288d6790287d679a18592719d8592f5a27592710275527501d592f5a2359271a1f592710285917100055175027591f501d5957a01d616ea9d859572,0x9d858ee599858ee502460ee585858ee581858ee101b60ee50286967100069575027696f5a2758e6902754e6da1a58e6101a54e659da58ee5a27592790275527d,0x99858df501b60df502858b79000896fd000a0a7900060afd00060af5a2758e7902754e7d01d58eed00070eeda1858e699d858eed81858ee9a1858e6101854e65,0x818594f10006d4f50285947100055475027594f5000914f5020594f1a1858879a185887101854875858588f501b608f502858779a1858d79a1858d7101854d75,0x18583f5a26616729e6616b6018584f5000718e6a21616729e1616d6018589f50286d8720276d8f60206d8f2000610f5a18594719d8594f5026594f5021594f5,0x814f5000510f50287567a0007557e00058ffd028583790005437da276167a01d616ee018583fd02859479027594fd020594f9a27616720276157601d616e6,0x287527602848a710289d1760288117200044af5a2748e7501d48ee5a2348e75a2048e71a1f48e7502851275027512f5020512f5000a14750009d4f5000954f5,0xa2768e66a2068e6201a38ae50287527e00048ffd02848a79a276127601d612e6a206127201848af5a2748e7d01d48eeda2048e79000a147d0009d4fd000814fd,0xa2060e6a01838aeda2760e66018383e5a2660e669e660ea6018384e5018385e5a2160e669e160ec6a2060e6201838ae50289da7602881a7200068af502838a69,0x81850dd501840df5000609f502850d7502050dd501440df5000509f5000a227ea2660d5602888d5e02874e6e0283837d00000ffd02838a79a2760e6e018383ed,0xa206083202874d5ea2760d5e01d60dcea2060d5a02850d7d02050ddda2760d5601d60dc6a2660d769e660d96a2160d56a2060d52a1850d7502650df502150dd5,0xa2660836a21608769e160896018248f5a18508759d8508b5026508b5021508f5018408f502850875027508b5014408f5000504f5000506f5a206083aa2160836,0x854f5020614f501d6026e01d602669e6602369e1602560007577e027617760287483e0003c8bda276083e01d608ae0285087d027508bda276083601d608a6,0x20610f2000798f60289d476000754e6000503f5000505f502881472000513f600050af502851072027510f6020510f2000794f602861475027614f5000994f5,0x206017202860a72000658f601850175a276147601d614e6018503f502899476027994b602885476027854d6a2061472000613f601850af502861072027610f6,0x288147a00050afd027601760287586700060fe60286037602660176a2799837026603b602860476027604b602160176a2785857021603d602860976027609d6,0x7417e000a0f7e0276017e0287586f00060fee0286037e0206017a02860a7a0005017d0289d47e000754ee000503fd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 8 213 38 #[0x289d645c400275517501d6d85b8800287567900001d55f40a27616790007585bb40a27616710009d855d4001d616e502899859c409e6616b502885859c409e1616d5000a1b61c400276d8f5,0x9e66163a96885858e619e16163b140a1b60e610276d83b94081b60ee10289da59c4002769575a27696398409da54e6502875649e4001648ffca2761649c40758592e502875649c4001d55275,0x1c53968858588710286d821c6899858d710286d835c4000060cf5000a2259e4002860a79000a1829c40000658f502875639a4001d54e6da2761639a689d858e610276153996899858e61,0xa1841c40027610f500081843c689d85947101d61653940616503f402899651c409e6594b502885651c409e1594d5000a1b51c400276d4f500081b53c40a27594710009d551d4001d594e5,0x5940ff00a1d616620006163f940a18583710006150dd689e6616320266160ed40a185847102761612d689e1616520216160f540a185897102761627540a276d87200075b6398001b603f5,0x2881449c400289d47500001d53940028814710000144fd40028510710009d443d40020510f100001e53d4002858f790000153df40a1d6166a0006163fb40a18583790289d651e4001d594ed,0x2860e2984001960ee5000a1a29c40a1a38a61000a123df40a1d612660006123f940a1848a7102875239b400289d47d00001d53b4002881479000a1129c40a1d48e650289d449d4001d512e5,0x2851035c4081440dd100079437540028509750000283df40a183836d0000183fb40a1838a6902860e0d94000060fe5a2799838980998383a502860e119409d8384a5a2785839180858383c5,0x79423d40028504750009d412d40a1d60d4e02881435640a1d60d46a2799834580a2650d750288543556881850d5100061337540a1840d710007983754002860975028814354400144cdd5,0x289d420f4001d508ad028758209800183c8a5a2785820580a1824875a2761420d40758508a502899420d40a215087502785422540a18408710289d420d4001d508a502851021c409d4408b5,0x289d441c8001d510e60005100fd400287947200001433d40a276147500075853940028994750009e652d40028854750009e153540a20614710000184fd400283c83d02875820b800183c8ad,0x9940ed40021501750289e151580021503d5000a184dc80a1850a710289d841c8001d610e60006100fd4002879872000a1d5198000050fe5000a140dd400285137200001953d4002850a71,0xa140df4002850a790007580598002860f6602799804d80a26603360289d810d809e1601560288580d580a2760956000a1961c809d8501750287585198001850fe50286140dd40a2799436,0x1d6016e000a183db800275017d000a1d51b8000050fed]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 7 85 44 #[0x1d6d4e500001b503f4000a1d5946100002860c7100002865871a2799858e21a2785858e410289db60e61000a1648f7802875859261000a1d61669000a1d616610289e6616310289e161651000a276d87100001d6d8e5,0x28998583310289d858431028858583510289d858951000a1d6d86200001b60fe5000a1b60371000a276107100001d610e502875859461028616503700289e659431000996503b40289e159451000856503d4000a276d471,0x28998383250289d83842502885838345000a1960e61000a1848f650000287546d000a1d512650000287546500002851371000a275107100001d510e500002879471000a1858f69000a1d59469000a1650378000a1858f61,0xa1d5082d000a183c825028758508250289e150815000a1d508250289d440831000754408a5000a1e50871000014308f4000a2750435000a184cd51000a1e60d51000a144cd51000a1e50d5100002860f6d00002860f65,0x9e150155000a2150355000a1d6106200001840fe5000a184037100002850f6500002865471000a1d5106200001440fe5000a144037100002850c71000a1d61465000a2799435000a278545500002861371000a183c82d,0x1d5016d00002850f6d00075850165000a1850f65000a2650335]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 6 12 38 #[0x286103d840a1440f61a1d51020840a143087002875441840a1b60f610287584186899650330a215940d400a1d6d4610286d40dc00a1d6d861]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ i t, at8 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 12 0x400400400400400400701f01c00200380f80e001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 12 := (wideChunkSafe sound8 g7_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 12
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 48 0x315fc07800c31084118c60a800600510068020080ff049800418c6083fc6037fc0008178320c8420218003000d43ea87c0ec30000100406f8440fa7c044d17c08ff00f8029dfd3ffa9ff01be02fc02f859806f84006f1803f02d7ec07c0bdf800002f08431005f082a9f00fe00fd50faa1f0893e0227d50faa1f04d007f023fd50f816be3007e06ef800047f543e0560080210350820106072308440181f9a2f81180168be302750faa1f03b0842023084032110421108030001f0850b01f02b1006fb01f029003e0001a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_48 : wideChunk book at6 at7 0 48 37 0xc01000c63190614efe0ba002fe303580f809f03b1806fe01e77f4ffeb1fc0bf80ff003e166fe10040c6300f0800af88609230844018c610833823e04fd63f815f017e017c2d57c201018d80f803f041082010840811f06b084310005f82a001801600106000208003600a20880018060a718001027ff102f8c03441080004fc010673f000e9f84204e3e0263e026006100d06400c240430403c190030908405700300421101a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 85 := (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 85
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 48 0xc0800000000484200000108001304890081809ffc64094154010a41813ff94050148328c84210840f700a15efe400c17d015451817bf9085014a0914a5214a067c85289485033e20002028060080a7090200d904421844308c42108630b01f0c302309023108231086008482208837876843208424089610842110c41084450a4e20ac4402fe2ae010c805fc001040328004384010d5000218840009231840008573f800101c2010842630006c18c82000626e3e000000100631086311d73f8d73f80800040102108435cfe3188434084202be31813f0811f0804c6e3e420c83191c318db8f8c646e3e3100421890c431904318c6302be320c4318c3357db8f8d73f8440db114aa10c09f8ca378c64294a5294384fdb8f8c2204f8ca323a2419064023e4190641946f294852108e70a2808f842b9fc440881f440884318c6208863087084220846210421088400842dc220c621884210c4210841085cc400000100258300000004000035c06f8550f884360be03fc297fc1ff5d7ebafc1aefaa1f11180f88421044df60be110c6308c200842748000000000000038d82f854c0000000000000000008c07c000d188000004004b060000001800006b0277f517ee47d53fad3f5a7e007c37c2108441084210984108401017e027c2a87c42004e29a1084212042108421319f6bfe31319f18c431042276fd50f8d50f8842103fbf633e008c6000400184984211042027c2a87c620842100fe200be0007e25e135ff1319f20c43108426bbe2135df1082111d0822013e21b5ff088420004908cc01802109001084010801f18b846320464088601fc832086173fb5df10950f8020e7094aa08c02f902228de5214a50cd7daef8860082ac6519064744832003f20c8320ca328de5290824e00fc00f800a87c200847 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 48 0x3188030002110c447806000425108623004251f00004603e0000010040109be1ab80000000147c2001c0001c00484c10000009820008c1097e018d200240000c000000000440480613fc00004a34984fe409fe0080000846129082218002003ae328c8320c8137c8320c8328ca521424f91ce2104ecdf004bf010210041ee900860600231801cc2849f0046509c0401022294a18a188200000208401104411fc20f8041543e3108c201fe2c71844018c436e3eb5fc0318582f904218c6383fe2761093bfa7ff53fe11fc06f845f51be1d63fb71f0000108822000266322a1f20c64087e0fa2faa1f1904210421f8478bec17c22000001842143f743ebafd75f83884410844200c00dfc49dfc49ffc4a7fc4107c16f81bf128df189886107c645afe20002101c40484200884208840d7c4308c4302188200001ff8020077e10804112c19faa1f20840afc5660be01880c17c6200c621bd82f944218c63743e26a1603e9dfc1ff83df5efe057c14fa8df0fdffb05f00013f8328429020f7ca028c8311481204022071f7d82f8d73f8020de24efe0efd3ff839f027e097d46f86fefd82f80008fc1952a881073e219405294a409420115640f7cfb05f20440a37f603e9dfc19fa7ff5efe047c18f821f10506fe00277f4ffea7fc1af82ff03fea2fc41c0cfc2020404101df0878ca320c832031f20c8320ca32948570be42118c13b8f8017faa1f004000046d2010c0c004000039b7d50f8c8c07c14f8812f884087c20afc415bec17c0110c6320c20001ff5a7e01043ed7ee87c13f823f03bebafd75f864c03190032000318414f906310c630e14fb01f0000004fe0f3014aa00c12f900028de4094a4294a50f52fb01f00c22047e0f319464191d120c8087c8320c8328ca3794a4211ce22d62c61f03fe008480081df08d20022185631000018c210a3bf00004603e00000100401085ed27c0000005603e00000008020004000f9bf001a4f8000000090012008000004000002b4fc0110ae = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 48 0x1c7c2200440206ff07b0800dbe501064184a42100420033edf008461082218442180015a9df58beaffd63fac7f53fea37c3470001000000000500c412a108420042110d4ef8d62f8d5ffac7f58fe353fe251be2c61345f53beabfd63fb21f58febdfd46f87f80a058fe400c17500080000a039045294a5294a40cfc000d7e00040049425104ed7e0000000000900000080011065a028c0b1fc84280a5014a1a7ca4084a5215c51290a1a7c011942600400010252062a40ac7f10ca0294a5204a1010ae1071e00000011c000000000420380019fc02398074880508adcfe0000000000000120000050843550146058fe421405280a50cbe529485290ae2894e0000070002000040fe1432f8043288c000002204a521436520163f8465280a5294a40148570038c10000010420088220c7e187c020aa1f188461098844c67c8109031f83d8431f8021000010840038822004e00803f41042410c2110c211806122c64084440c8822b100017fc001002df88401082c67c8318c630c3e27613842108c4187c4109c2109c41388c1084e21082210827184624d17d65f85ff0bbec87d59f815f51be1eaff8000008020802210842385b84105df0148320c6521082010632071bbe110a2cf88421084208820088354b2fc2dfb17f643eacfc09fa8df0d76fc0010001008011084211c2dc21484410c434084218c6218865188464916b1902cf8c6817704632059f0846208ca208881388840eb085210846112c2108422108210884149c8b5882218a6842708423089610842110841084420a4e2088625ebf8950f8c63543e03fc264212d1f5a3eb1fc2bf853f01bea37c3ad7f1040000041080091040108422088421078481204421844228c041a024084441bc4411373f80005cfe10abe102afaa1f190421081c4000abe108001100001002000400004231078c6010002084630088f0004108c0010421113085210846112c2108422108210884149c4110c4bc000840009c22000010002038173f80010a7e10a3e29a9f9044603e000440f60a7e10084218420184201044230061007f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_144 : wideChunk book at5 at6 0 144 48 0x143e0000021080308043108427b3e09fc3fc827fca12a82b28844528aa5294a5283cc27fc4ef879f58feacfc12fa8df0d73be000003080421004310842047e1c3000830008c3fc8a6fca1afc8acfc813fc805fc4c40902408c430944518084410442093f2096411f37ec07d3bf897f4ffeb1fd59f84df007e2126fc000277f4ffeb97c4cf84bf5a7e007c424bf8401210210834832008561fee17d4df940cf9434f95ddf9424f89980200891f0b65f0877f0ac7f0895f001bf113ea37c534270842112be2088213842138922118210892210447f84411a0633a000000100011000110401608df0808a87c44600106319187f914df9433f9166f9041f9049f898c824fc400844018c2021c84100410075843208424089610842110c41084450a4e45a0415896416123e3823e237c3afac7f59be0c7c10f87a91f000303fc39fae5f11feb4fc17f81ff1091be100881543e2081df09b064190842b0ff0e3ea6fca22fca197cab37cae17c51c288bf08001080a3014a2014e200401bfc42c4faa1f19180f887f1085f10800c7c3ac00113e100420084e1088c000426088c00842b088c010017f8064e018064010030887f20c6218c619a1fc0138427084200002110441870140310be4010a049025290a529438442f8027084c1080210882108832e3180600082218c0348c820fc00284a319844e4107e20000101425090c00040410708c000880208c40f87df08c4202e7f0006c0006348c53605bbeb17c40fad1f0ffe9ffd46f87084207c021042608c43008e31044010002109ffd73f800318c60e210ffe1084611082000421088420902210838c22004210886b77c6b17c61f7c3df877f1a7ff128df161084220c3ef8c4311c4230c6310cc218c6238c472086238d0318b0d6efa9bf4ffec5fc3cfa7ff51be1c27ff010a4208167bf5cfe00345f0f3e318409ffe42f874843df88210884810d01108404880908461184274ffe10884610c980000000104428c6421084205d803cf84802829f3e1088c212042104421044308441be0083027ff280a4011c2f9464204242108216000421dfc00001a2f8421104211003af8036f89784210843bf882209c2108448108c108469108270e7e1104e3304674010600ebe5014802071f28c842108421042f5f0873f000020838 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_192 : wideChunk book at5 at6 0 192 21 0x31addf53beeffd68f8a9f4efea37c385dff881f57fe15fc53f847f51be1aaa7d75f90a318c60e6153e1ffd63f8a7f0a7e117d46f86b8453f802100001084000844210047008471118c8a87c831aa1f087e1220461204621046210c04084622084221046188f84210c612042210d6ef8d4ef8ddff8a5f6cbe34efe251be2ee0084221bbff187df1abff147e257c6107c4a37c4e42543ee57d6efa9df597ed97d3bfa8df0ffcafa9bf55fe17fc50f83ff51be1a268beb77d4dfac7f0bbe1b7c1efa8df0f50dc9faddf53beb2fc4ffa77f51be1c393f537eabfc2df89df077ea37c346a77d57fa7ff643eb1fc1cfa8df0d71842200c8a2fc89ffcaa7fc8167c820fc824fc4bd2faebf21550fb65f189ff18c29dfc3ac210c40137e297c3dfac7f147e0b7c3ac228fc41004403804048421101220242308c223899f0884b10c4a1f189df18c81543e412fe4543e0afc3d6cbe287c36fac7f567e0a7d46f868 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 213 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_48)) (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_144))) (wideChunkSafe sound6 g5_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 213
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 48 0x318c621845f19021f89edf90245846b111011ac6470c6307fe108e0222024077e1108411081bf8802088454719064083e42b49f18c812b4233088f09164203ff2142110481188612088420822110b99790ac210842118902084c1585a158d6812d190ac210846b0ac41084423082212c2c60c648f1a8aa07bea507f077ca3203bf084410966a1a04482894210aa0a84a50542529420884456109025884310dc230c423096210c6311862234481a1034232258d434090310c80d7c8b60d0325d085215f54f3e44148523a20e7ca42837f2988b290a44148a3128a51480d7caa2b9e5415a5715e58c4a57152b5cd6d5b96fd279f6833f6ade87ae6b821eb533f1d69ed7b8614018fc1f4751f47f9e9f7dd47d3d54f3e9e7e90a4230a45fad0c884210440cfc43063e11088300d201242330049108430005308cc00042110800080000808d48120024000000960400793e06018048dc0481290000c00560000003840000c00bfc2022f177c120480c0480c2440c031800000c0018168000000006040000004002df02521004846319864992e27bf73240bfe4c931a8c324c533f384a4d70b3c02dfc4b12c4a6e547f2c4b0a8fd44fa7dfc631897391c4e230eff00016f8000000e001c004800720c000000080009004000000000040088786318c0320c20afc6322dff10d0418c8e10d6bf8c63008821004210813f806100c43217e5f9085707e3238a42908588c8c27c842006420c601906360be0208800106320c6421b5fbcbf2044097c2112ebf18462191d0f8400084010829f173204610842188621a1c23096bf8dc230d081a048108621a04818862188623116bf886218c8fc21404610862188704fbe23096bf884310c4310e8230de81a0481886f120629a9a5f886218c94c22885215c4496352c48b2827f290ac220a42bc8b5fd445315029285829a5f94a58bae5695858bae56c8af2c4b0cfec17c12faebf1842209550f8c2218c2000c2008452c8120024000000960c00047e04818048dc25afe04a4004818008800000e11000303fe008c90c3e06024060240612235afe0630006000c00181180000000c08c000008077c004a4800908ec7e00021f000000000c0000900120000000000003000000e0000070012002400491d0f8801112c9024884210c43438621244b5fc6e1246c12042188621a16310c46188621a08319018428092210c43827df1884912d7f10862188621d0491b0481886298d0b1887050c642f19864992e27bf732407fe4c931a8c324c533f384a4d70b3c01dfc4b12c4a6e547f2c4b0a8fd44fa7dfc631897391c4e230ffe0001df0000001c00600090018418000000180012018000000000080110ef84210848188421084c67daff884c67c6310c43517e3723e365be354fef2fd78f8c0bf8d3bf929c67c0000000080000240000009080614efe1517e1723e154fe1623e165be04fd40f90d84d7fc4c67c8310c42109aef8c4d77c421a8bf1a8bf1a8bf1aa7f60bebc7c603fc69dfc8d7000000004d7fc20380003800709800000090840060421037e64efe6517e6723e654feb4fdd2f80df503e54b5df000e001c0073be0000200a77f0bedf0bf1f0a8bf0bf1f0bfbf013ea07c7a4f0800000001900000002100181084896a77f6bb9f517ec9fdaa9fdae97dea07c80ebbe001c0048000000010a77f0bebf0a8bf0a8bf0c43f0ad3f00bea07c72c0df800a87c204efea2fd45fa8bf54feb4fd69f801f157304c1098210846111901033e130d6ff8902404c1318213084240421108413815f023e11044325b017f1208cffc6e1b8481b8481210212063189031204218c621890c67c07f88621888219046312e8421044067c4302fe11084210900008c11980210801084404fc06f8068004023aebf18069088c11982230001016584510a42c48b2b8862c6a502be5215a4715044148a22a64a290a814942b5a5295e5895058bae4bebec67c09faebf22ebf1800100c011800100021189fb5cd6d5c56fd279f6811f6ade02fdeb9ae001fdeb533ef6be200fc6b4007fc1f4613f47d1fe7a7df76ff47d3d485209e7eb0a55fad0c88421044047c4301fe110806f8975f90034804c08cc0130421009f0005308cc000be0084200040008400f95184419005f90ac27c62214402c8023846d0118027ca428001000611800100081210184a2a803fa941fbb7f2888017c00080a20170a12c239a894515405054000400505442e10a4290adaa91f22ca4291d1007e5003e5214e46148522d4451c94528a4517e5914e5794af695e56943 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 48 0x1886267c6412fe2188000093f084091018110045f8442108010882310de110840faebf28c4d18523134623075f2cb8463204640886257c83208644efe4123e4703e167d4ff9020f9039f9146f8f295f6bbe212a1f0053bf893f11febdfc1ff871f131485123e55383f20c423fd4050422090a1208835042209441288a20144d18643118a2691682b00000000204800000420030210852d4efed4ffeec7d4ffb641fb42ffbd45f901c252a82311be4088a37948529549dfc2efa7ff5089f53bdf503df506ff528df1f91bed77c430053bf88bf4ffe21fc1df86df113455089f5283f847e518843f842208c8a0282a1294a084412882a128402aa230e06a794532438ca320c8e8906410be419064194651bca521229dfc2dfa7ff0afea7fe20e7e21ffe21afc8fc42f883f00150f84014efe207d3ffaf7f06fe1f7c34fa8bf17f200221856310800243ff23a7f228bf528bf2035f207bf2067f193085214852148e887ff2bc8b8e8a1f7ca4290a4614c46288a51481efca65389f2c8a5694e5916456c8a1c2288521624616352c48b2879f290b22073f290af22d7f51158506ff2928a829a5f94a58c6e5916310d7e57c7458970f3ec17c3bfaebf2042209550f871f08861b7c6308001a7d69f80410ebe39e0c81cfc855afe3010a0095a101c409048b20438f94211048408c4308441210812088651541bfd4a0fe32f94040dbe108825004b35018204944a142a0a84a2a8211054a5054222f020014620842018c43205a1205a02308221569f842c0288412884220042067f11164223085214859553df918523a21afca42869f290a722ca45948a228e4a14819fd4a2b4a72bca58c4af795ed296522c38cc324c9713dfc5920cbf26498d5aff86498a67e6d2fe528f34dd446de031fe258962535afea8fe5896151fa89f5aff8c6309efea9efd48fcb9cae2751ff97c000c7e000030f80003800c00120030aa87c0000000c00090040000020000000ad3f00444a3b143f8180000000000c080070300c905ff01c0c485a15800000180604200000908400131646009a601800000090121000e0600000000908c0c97007031245a7e060000601815000c2316159090d01444115452013ffa8025408090d4e195c00088319144108a5194a55bfe513465238a4714682949ccf12442108a21be83789624893ff8a0248e84703e360a4210c2ef8c4b1c04b1886f134650b7e55bfe268de37960d834ffe34fbe36114af95c1f9151f8d8490e8319182f90641913ef8de4190742507050c8a5383f1c06f79284a1284a179bbec17c604ffe00000110885128200843f4a804850b7e52013ffa80151820928a0101e1211440846528c45134a138c452946f2910c6319064191d12386618c832306c20c686106419068220682adff1906470da4211047115a0284412941fa8805efe228c652a80254140c0d4e1aa8050302128a35294b7fca298d44a289450d055051f295d8428092212843827df1c04b1244bdfc421859f1886f134501247453bdf1b0534a85f188701346a0afea5bfe298df009fe3798dd835fbe319182f90641928380d3ef8d8452bea0fe11f9243612434fbe419069f7c89f7c70507e32283f507ee0fc7e1c204a1284a113ef9b5b3ec17c60084415097bf9400000802043f4a0ffc12a82bf94805efe1088a55002a328185280a028bf0846a28c4a5055f284e312945544a4bb18c6419064a295f2506618c8320c83220614fc832306c20e034314b7fc641928369084411c4a610c430a7e32309f1086411060230023846b00d23210000800208950f800100001010bc63299f32cce32326319664210659908377a147c27fb50d4386342188850a3e50088318020110630008010801016451046d01644289611aca4a00041a1084210c4312de13fc6f1304210864189633098210d434b0425a46238da23bd43f944d1b4a137c6949478420004310442097e0125eff906210de111842000491886808001104411fc22f800010c40cfc422718c24f806c797e520c83192821a0630006c18c647080018c436e3e10fc000006320c18f884318c64e300062184bf19024f886000d8108d022202410001108427b7e0080e202440488091002110463188c110c482adc070000090400000e03800004821480e03800000820380e04812149c00148121c8043211442c4882c8892c6a521423f95e4715846148522a04a298ac14942a8ae2c4ae2b63a2b0b1970ad914a5363fb71f7b7e47b7e0084412802200422088000004e408840014610886000c816882b004e022482209a110c00210641848b0100c080840a1104450ebedc87845f7041f721c8a03df72147fba0e8839f8eb8e70dba043f8b49f8ba2e8b94afc1df8ba29f7e29f7eb48d6a9e7d3dfbaf78c631d8f5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 48 0x310000004016dfe16dfe16dfe16dfe070fe005fe251be2c640048000100000000008400100000856dbfd6f3fd6367e70e7d8e1fd6a37c7a421084210ada367c41134270842108562188c13842139c22185870e022684e460427388c47928c6af8550f884360beb47d68fac7f19fe35fc15f89d846bf8822080000880208821004420882210d3f0804111841184435afe112c41204425884c27c14f941c6360c832386623866238631906458d0440d041906458d0440e03430a347c6d238ad2148823888238a16afaa1f11180f884202d1f803eb47d63fab3f187e09fd46f8c08d5f0802108421004260802130446008000804c7fc4befc4ca7c434fc4307c12fb11f0a81f2518c40180010886200ce30002128c460000461fe4537e41a3ea653e4567e417fe451be442121468f8c45084601904108c001a8800148e10825690a15882212ca4a14610086d115a4673fc0f7fc855d7e51808acfc001046219be2260002119fe20880012422108230800110821109a4f8809000404844d1fc20184423084110842197e4f61000204811880008c4318880204812080008c4a18884567e1030806048b20963220625908327c9a42288521624615c431466f9485911c5215044288ac128520c9f521502c4b2914a5734b12c8af695d1b95054a10800337c2008465f8421613e10ac41089a00a42108021088c00042230020004220042301238100064193e20842018c42205a1205a00b065a042900c8110880010612004119102219200000000000000e360be15b7e15b7e1657e118be15b7e0047eb47d46f8eac63299f32cce32326319664210659910377ae18fed4350e1798800000400b5bf0b5bf0b5bf0b5bf0b87f001ff1a8df1632002400008000000000420008000042b6b7eb6b7eb18ff37a3eb70fe851be3d21084210856d18fe2089a1604210842b10c460b02109ce110c2c38427134272070139c4d23c944210002008462f8027084abafc22680290840009c2112c00004200002070fe1080230fc22f7c96c260842709c2118be2088213042709cdd0856210901384e1384221082709c271b04d27c2738c2230443183e6177e5ba04001882bafc05900272846268888000821880018c400100c20c632116bf8f3842b0856109c272044609c210842709c43118270ac272044b09c2709c4a1182722d8e1fc2b12c82ffd62e7cad504001882bafc001880ac002728462689500014410c400281850c63529a5f8f484510a42b8892c48c28c3f290a42b0882b48b5fd442905ffa98a8166a697e5295cf2c5fa2c8ae8dcac2c4b22b908430fc0008042183e2188437844610de113d9f1084200d21084034842110842300601008fc10c82ffc0008042180411904f10cb4009241bc02610401054418882580644008020f8cc324c8b242f7e4c931ab5ff0c9305cfcda5fca51e6a22d7e433380e001c000000017be1000e7177e038120609e17b3e039c003801809820000013040011cc2cfc04e78180000000000c080070301201c4f03000c0120030e108000024210004c5918020580600000000960b9f0800703000000004846064b803905bf8180001870a8006118b20b1f012684290a4291d116be5215a464785167e52148c290a622d4429058fa94532857f96452c625794e59489f42108441084210984108401153e277c2a87c42004e24efe24ffe253fe2097e215be0afc11f8946f93c84210848108421084c67daff8c4c67c6310c4108d3ff8d4ff8c24f8c55fbcbf043e3517e34efe4cf10c56f8c82afc431000008409101811844008842188629fc4df840c0882048c210882bafc831a06148c68188c0a7cba42488421104343868118494884248c63608464884318c461192297c4cf88621a04d1908b7fc8e1a06828fb18318d842106c20dc3430632108320dc34320bf897f19064191c381464295c1f96234208e2388e238a3d4faa1f1aa1f108424efe297d3ffaf7f08fe09fc51fa8df17753ec67c0118c00080034efe9ffd4ff8a7f04be287c53d2fc17f20004284220aebf28442210a1004227fc4ec2288521624616352b88628a3f290b2238a42a08851158250a4a290a81625948a52b9a5916257b4a88e4ae2af47ec17c50faebf204220946110c6100023008227fc53c08005188210806310881684816802c20865a042900c84108800106101041110c320f084220844ef8550f8c410842257c4237c0217c49dfc4267c49ffc4bdfc4117c3cf865f128df25b09aff898cf906218842135df109aef884108c4bf8d3ff8d7ef8c21fb05f0c7e3517e34efe4921044277c436bfe1108400092119803004212002108021107e34efe34ffe353fe3137e1dfc30f933 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 48 0x1c00380000004001c0001c400000008440204ca6fd29ffd2b17d2aefd4dfa9bf5a8df223084010802120421119f22be31ae7f00020384021a9df1ac5f1af9f1aaff58fecafc6a7fc4a37c99c67d73f8173f8061129df55fe9ffd90fac7f58febdfd46f8bc842467c210842108420080e2088221004bcfc4b17c4affc4ca7c4b97d4ffb91f0a81f229c01000a01882a2fc2b17c2a7fc0affc0ca7c045fd4a37c5bd01412094402c7f09463295400aa6a0600a0117f1a9c3551410904a2a8231294b7fca1c1154195512a89450d058a2fe00000000000001200012001c0088007004000000000000500006000020c7c401084457c0b9fc0000822227e21082110d4ef8d57f8d3ff8d90fac7f58fe35efe251be46a13042108c4457c41084c10984158826084e210822108271850bcfd0b17d0affd72fae5f53fee47cca07ca84028489f900353bece7d9cfab3f223e167c44c89f8426084c10bc5f084210840253be25fbe25fbe2643e25cbebdfd45f8540f900a00100001407294a5290aa727ece7d4dfa957fa959fa887fa9defa946f8e9e00000011c00000000042038000388e6100a1328bf32c5f329ff4abff21be40fe6a37c8b501415094402c7f0911f1ba1f295400aa6a510ff0280437c6aa295067d4aa28aa5066a52dff5070a5109f195512a94417d4381948400223e2088260092208c2210870084e010972f884210de1100001884310481108854211c471094521fe310c423892210c4310c4d124471e1471bd03850621c283809425086383c94c37c0000000000000240002400380042fc003802000180000ea080104fc00028640aa884f8c2a814805cbe1104a55014a028104fc404a9441fc220a8a10882a5155129551508c4961084210854520be2306410ae5f08421104460b033084f308941c4c4113427128273aa21c123843309c21504530b0270ac7f0842113a1f134320cc2709c333903f1415067c2154e029864a1ffe11361a0c943e7c382f1c070000039c81f8001000e03800001c00084073a85f01c0407c0711cc001c07488001fbe011c07504a1d50fff105532900b97c22114aa001401fbea508095287df854a18545084aa8954a2aa2a11892c2108425147cf8c433098212e5f108621886612c5010d4348a029c0621c283788ea12a229124822088611886110c61603e34efe35a3e370be355feeefd7cf8dcbf8c29f8eda0000010042dffc2abfc2abfc0affc0abfc0a7fdeafa8df17980640100001044205a2f8c8dffc8abfc91efd57fabff23d3f229ff1b85f1db00021000248861000215cfe0004070804210d7cf8d7cf8d7cf8d7cf8cff18be3097e251be492118862000210300303042004221884018f5f1dfe1084625886f190712fdeff946318c6340c63dfc9e42908421084621efe2304e13842139c211052231827084e108842304e130f3f1dbe113022318411309f0b0680a4b4c216042308c510d0230de210846118641a04618846118641a04612d2578f1f1bfe268d0278de573c6df8ca340de5aae7f1ae7f0100008165f8f5f62fec87d59fab3f08fea37c5c420847af882000841088c000402104223040310c223086d7fc226842108846089a2088421e7e4bb18c200044000c2000ce308800100690008c3fc8aefc83c7d4affc8acfc8acfc8a37c8863084851e3e508c8108041190210008028c822bc44784ad09426104423143800402115a46a10973f8c6210d0210875f88638fc210806b2fc63bfc6c5fc6c87d59facdf1845f128df23509821084418eff1886811849488421d3e31306c108c910870f8c63108c918c4630daff89a310de258d0342076f96ac4310c8218c75f8c8310c6322cbf20e7f2317f567eaffc8acfc8107c8a37c79475f8426085e2f8421084410044b2fc43a7c4397c4c87c4fdfc1ffbf1f0a81f1f70842108a41cfe310d025884397c4980862189e25bc42190621a0531944d788c91886f134681bc99c21084220dc310d02588541088cc0862789721086340c4340a631bc4d68de2690845b0681bc94e2288638fc8511863214a5294aa597ec5fd5dfa959fa959fa959fa81efa946f8fc8e3f084c108421084220044b2fc4387c4c4fc4c87c4b07c1dfc43f0a81f1d9084c10982308821084221082309846088a208d29430ff42bbf40dff82bff567eb37d6a37c91e318c8320d0e1bfe4191c358c642106820c881ac8a2324320c686146f2bda47946ef918422d84411eeb94c842108c4208421104010898ef8a25f8946f8963f89b7f8dadf8819f8dd90012000040000000002100040000211a52b61feb51beb1b7f353feb6dfe86b7e40e1084210c4312de36fc6f1244210863189633092210c634b0425a4af78c471b44726043691834a49c631942f99a641919318cb5a0c832d6831bbd7346cfa1a870bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_192 : wideChunk book at4 at5 0 192 48 0xd2010c0c004000121ff913ff9201faa09f9160f9058f9145f8c580852dbe000ca038001204a15277f713e9ffd4157d441fd4f07d42bfd4a2fc7b5afc0001180f800000401004aff85b2f84b3f8493f8563f8566f8032f955f51be40b800000005afc2001c0001c00484c10000009820008c12bbe0340ff3125f32e5f3169f0c3ee97ca9fa81f2a509c21084212cfe2088c1384e708427084e240827384210890209ce108cc8118273287f2b7e1134271bc6b5fcafc21084210b4411182c0866158427c04420b2410842b108460b0211b5e2684e568427388c37928900120000600000000022024032cbe0000251a4cb61feb537eb2c3f3207eb59be527d46f921c8597c010000108c2521044300040159bf957ffa880f9566f9569f94a3f94b1f9018421084215b4b0f882268581084210ac441182c084273844a0b0e109cad789a13b543f9601f8427389a57955c6519064190aff906419065194a42959f239c424608f923f537e3ffd57fc566fc43ffc435f929aff80aef80810802cdfcadf921f5cbeb37d69f87df0d3e2df480430300118c0466fe45ffe4807ea1fbe48fbe40f7e40cfe31614acf8023284e020081114a55337f23febffd455fd43efd4b37d4b4fd4e27c7c4228852162461624594aaf9485910a8f94857916bfa88ac28a6f948527d50534bf294b18dcb12c65c2c621ffcaf2d7084002abe1004254fc210b09f085620844d005cef8421004253fc2111800084a5f8446004461003ef80a5ce160421084241951f104270ac2d09c4f09c4b304253fc2d088225856108862088225a081247084e1604210a8a537c4109c2b084a5f842208821684e28298269833089426866208a7050491c080032149f1042100c621902d0902d011842947f0858051022510844108061081efc445a1084210882108561084215882208973f896ef8979f89faf898ff8a1dfa77f4efe1503e466608426084c20ac48084210ac4210421688420884208c6d27d0b77d0bcfd0fd7d83fc0ff4efe9dfcca07ca8426084c10b09f08421105a2f89caf896ef894ef8965f8983fa77f4efe1503e3da13042b084210842268be2727e25bbe253be2597e260fe9dfd3bf8540f8e7842108481884210c4b9fda4f8c6b9fc6310c435bbe35e7e36afe382bf18fd9af8c0bf8d3bf92984d27c4b9fc8310c42109a2f8c4d17c631a9df1addf1a9df1acbf633ecdfc603fc69dfc8d420044010442287e4efc630ae7f000203842010d6ef8d62f8d7cf8ca2fad1f5b7e34ffe251be4ba108421106517c6911c6248846108631a446198424141f273e21b4434206811c621b49f11c622484718983423a3416fa1fae7f02e7f00c225bbea6fd3ffb17f5a3e4ffd3ffa8df1790943f004210ac210802038041104420004b77c4b17c4507c4befc44f7d3ffa8bf0a81f233405090452009ffa80154c8090003538657048418d4428424114a508c452adff286442b8652948e28d0522127fe20844227be0109a4f8809000404844b1042210d01108410884118442184810884b11238011089df8173f80001049bf8442084221addf1a9bf1a7ff1b17f267e49fc69ffc4a37c8d42108423113bf104e10842b1084608427108413884209c414a16efa162fa09cf931f24be9ffd45f9940f9508000000010a319084215caf954dfb39f55fe562fe525fe5703e451be37e0137f090254efe4d7d9cfb17f25be177c424dfc010982158421084200004b77c4fbfc49ffc4c4fc44afd3ffa8bf0a81f1e735f1044100849ffc40108001012113441104421c022088210882508822134423102a0284a229004cfd400aa64292ff0006aa10ad87c24b7c83543ea214ae294a50b4a55bfe50c8a5253e3294a5673e51bcbd424cfc4108844c7c021349f1012000809089e2f882110895f8868088421a02308c213a7ff08442923e22971c471084229097f8c43108e24892238f0238de81be8210c8310c4b1886f70de22886218def253092df104223080900844afc4000062104611084378427108421c0221882208844021494f8c25794804ffea028a0081a2024256904e27d440882528422094a5134a5134a2311bb427084212844d0b0270927f0cc270e0271408d87c2108562543e298581095af134322923f089a19148ef86457e709c210842124fe208827098c497c270e0271b04e77c463042108902118260846640827243e1104e3237e12b50a48fc412b4a40121f5000103545101222bc8223fea204a5184a5084a2694a528de51188dc2108422908ef8c4330982111bf1404310d227896f108641886614c621bdc3788e510de29124842108421688223058de0421084e13884161c2108562108c1604236bc4d09daa1fcad08de1912de000000010031054df813ff8162f815df814df814df9146f8c1e50000000401537e0537e0537e0577e0537e04ffea37d46f8c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_240 : wideChunk book at4 at5 0 240 44 0x108421090218842088d4f99bf18975f8c61118621086b77c6a77c6be7c6effd68fadbf1a77f128df27b04000004108022088d3f999f0082a87c621184377fe328be355fe35f3e35fd6df8c56f8946f92ed4faebf22ebf18c6153beb77d4efacbf5a3e697d3bfa8df17908d4f943f233e69fc6af9a3f153e1c2134fe00840000421000e2088013802013f5f1141f12bff10d3f11a1f14fea9fc2a07c8a6322a1f2046453bea6fd57f8f5f803e67fc52fa8df14f188442046121881188440844410caa6fcaa2fd41fa8bf2b0ff2b0ff2b0ff228df20b023090231082310860084822088379545f953ffa94ff9478f9468f94cef9146f902a34bea2aa658a8aa715ca2a83f2a83f513e552bea2b0ff507ee507e9f7d4a0fd5554e6a52a305295554d5482a0aaaa35da9caad54e544d968fd50f8c821084697ccff93ff58feacfc61f8a3f51be2ca001a3f084000880000801000200002118a1df889ef8972f88d0f8860f8a1f65be1503e466133fe2088200002200868084011086808402084421044d1844210d6bf844d20441109621309f13fe50718c020004108c60111e000821180020842461fe4537e433bea22fe4567e417fe451be4561214cef8c450848018c410900018c8028420208412b4a118842684ad215c3080a34088b23d08cdf8975f9062188421197f10cc8f842210d4ef8d6ef8d4ef8d65f989f6cbe34efe251be49210842200c00119bf113bf1115f1199f30fe5afc4277c5842708421188ccf882138421388271182109c4210442104e30a1fafa09cfa15ff985f2d3e26fd53f9940f950820000caf802031fe10804112c2a87c8210d4ef8d4df8d57f8c77f983f2cfe3133e251be47e2144510c865fca429064210ace7cae57d4efb7ff2acbf2b65f2a77f228df1e50b01f32fe657cc9f913f1d7e607c4af87ecaf800000401000210844e57c4bffc4bf7c43a7c45ffc49fbedf0a81f1c9081327e501464188a409020208ace7caa6fd9cfaaff28e7f291df2891f228df1fb93f00426085e2f8421084000004b77c4bffc4bf7c4397c446fc47fbf1f0a81f1fb10c8f944550963228aa5294a5277f537ea0fd4efa83f727ea0fd65fa83f2fbea0fd3bfa946f92e88c8f98ff26fe637c71f97bf11be1bf1fe00002000020084211393f13eff133bf10e1f1179f117efafc2a07c725204c6f8865014a529025080857094a77c9afa9bf52aff52b3f50f9f5089f528df20f31be10ac2108421084200094ef899df893ff8990f8972f887f517e1503e3b210842110c410ac240ac41584225082b104447a9bf7a8bff28bf7b0ff61fec3fd6a37c8a421904212044b0842108862084222852710562218bf7a8bf7a7ff829ff78dff2ebe587d6a37c96c02190c5f800208065000870802553be54ffea53fe51bbe528fe52c7e5517e3da8c4fa8aa995b2fa8aaa156ffa8aa0fcaa0fd44fa83f2fbea2b0ff507e9f7d41fbcdf5283f52955aed4a555559a91f54155556a9dfd54556aaa2aa7570fea87c64603e607c45efc420173f313e60fc99fac7f567e1e7c6840030fe100420084e1088c000426088c00842b088c0100b8f804c1fc44c7c4b97c4617c3bfad3f26f0983f1044100001108bff80434042008845e7c434042010d02089a30886b5fc22696ff0882213442613e1d7cafe018064010030981f20c6218c646cbe423be425fe447d57f9159f9039f9146f8fcc0f8027084e108400004220884c1fc45ffc446fc4b97c4fdfc38fbfbf0a81f1f180a0197bf200850248129485294aa2fbe4b7d4dfa87cfa887fa959fa837fa946f90697bf004e109821004211042110983f88bcf8895f8972f8960f86df5a7e1503e3ef18c030004110c601a4642efe00142518cc461fe4537e42ebea21be4567e3b72177f10000080a12848600020208b207cabffd442fcab07ca2dfcab4fca137c7e4242975f188a109003208215000351000295c2095a5285a2134a52c7e52c03f184051bc456928c6519064190b9f906419065194a4296df2108c6453bf929f537e427d57fc559fc45afc401f929b9f80b8faa1f004000277f2dfe9ffd72fac1f167eb4fc00f8c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 284 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_48)) (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_144))) (appendSafe (wideChunkSafe sound5 g4_192) (wideChunkSafe sound5 g4_240)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 284
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 48 0x31906a2a848fa941fbe1f2a8a04ffea0fc03507e9f7ca0c1141fc48a8840a8fc209881e0830329081288aa0fca3184220a94154c23988900aa6a536bf50e012b5437888f5162a2c544728535070a14d429a87d8360c6319064a0df411fe4a295f11be37928378d834ffe34fbe36114af95c0f916a8fd58f8dac577e444949f8db84ffe319045f9163791037913ef8de498cc480cc4a0e0a98e0482844fa9b5f8e04a4153f928b533e4a419ef928851febae1084290a42c48e8887f2c6adf7c8e2b888210a42c8922b48b2bc8b23a4521485691c5791c5711ca6d7e42cc932c0932c4902b4ad2bcad2c5fa2b9bc2b9fa2c5fa40d084293f459e852be87293f56fee527e8ca2c85efef43a8e43ae851fef4f3e8527eeda7df573eee214bfd97af885f107fe721ca4fd0a5fdca57d4af87bf7ab1f75d49f877f75d17f71cbf7e8e8a95f8ba2e8edca4fe8aafdcadfe2ab7da9fb7bf8a7bf77229efdcadfe1af881f6dbf1745b6fc55bfb96cfb55fa45aafb55f6fbf462bee527ea4fe3b8ee3b8ab7f45f8c83507ea507e217d41fc37f86bea5140bdfc6a210211054a507e01a83f4fbea0fc0a8fc8a0fe24507ea57c20547ea0fc0a2fc40f283f02a3f18c2110541fa82a0fd44f846a27c44f0541fa89f507ea0fdb5fa87e095aa0fc6f111ea0fcaa57d41f954afa83f2394a0feaa0aa3f5283f0ebea1289f7538c6c1b06320c89f7c704fbe20fc89f7da9f881f1c0941bc6c1af7f18c81ffc8b1c0881b69f250701a7df1b08a57d41fbbdf22e4ae7c7e628bf2224a4fc7e62a5f227df19889f7c66227df1c141fa89f1f89e507e1f7d41fb6bf1f8944fbe9e7c945aa5f2513ef873f2510a5fdb1c210852148552be4a295f0f7e552bed57dbef92857110421485215a4595e4595c40f3e521644915a44fbe57913ef91d2507edafc8552be4513e552be4513e552be4815a5695e56962fd15cdb95cfd162fda8884210f4390e466e1dfdd7459087a1ce7232eca2cf439ceb7108cd83af873f8390b3fdda8285f8bdda8f1d6b15df7f9f0533efb55f44f3eaafe977e601c7e0a67df6a468fa5df9f2a5f7aa5f4fbea57e8f563f4527fe52ff54f3e1a7c31fc13dfd390533f4ad13cfd769e7c29fd2f4ba119f7c37fa7df573f4e295faa95fa295fa295fdd2edb7dbcfd1bcfb53f6abea57e8a57db6fa95f56fedb7d6cfaedf557f0afc30fa7df637ea57d3dfa7df573ea57d3dfa7df557ebb7d3efa95f5dbea57d55faedf55beaafc28fd13cfa79f52bfb52bfb52bfb52beaafda1631800310c38f8c81bfc4310c61b7c036475f2848b08da22202368c9410d031800360423f088808c8e100011084310c33f85ff0040c08122030204842208c8309fe31186140c46189091a66a8ff0b4210842909c21189e268521305a194c35f84e6e866168da81350a3fc296d8210a4270846d0b44d0a4270a42110962584c16b42df864360922109a1936e340d0876109e2688424892310e8258d02308c2688424892320c4b1a04613e69e7c49374b31346f40de851fe2336c24892320de278d02315e197c2bf8a43609a959fe328de573dd6f8d0fc8d09069545550ae548ac554b1a869f55576fc2bf2c5455067f550b1548b254cad540ad51541fa7df2a95f507f2507ea8fd4a27ca197d5e2a95f5283f54eaa47d53a291f54229e7d53aa91f54550aa79f54f0a17d556299f5424a67d55c27bf5430a82a6a82a0c679d4745d1dbafb0c7f1daadf0c3eebc5d40bff10bbf1d3953fc6ee0b7f17295f0b3f1563ee0aff1527ee527f14fbf5523f44f3f14f3f50abf54f3e9efe378ee378ed067be0f83e8fa279f7e93cf853fa279f557e147dfa804ff83e8ea299f7aa7fa28ff7dfcf4fbeea2a5f7badfa297f7ab1faa79f4f3f44f3f050bf44f3f050bf14f7f0e5148fc788aad654bf64f7f6e2d5f56bfab299f09bfce72dab2b9f573fcb2f5f563ea97f89eff69efc24feb84c6b9f097e9efd3dfa7bfe27bfe291fe37bf6f7e9eff89efdbcfb4ff6f3ec6fd5cfa7bf637eab7d8df847fe2d5f5abea47d3dfa91f55be6b700c00180000006012c09be064825f812100235f82403c943f80ec50fe04cac03b143f92206018c0000701d8a97c09958070b400000e04812048400380e0480e40045f0ac0c0ac0c47d2962589613dfcb89efc24fe13dfb1bf08ff2e4e5808bf896142fc953fe14cfcb9372a3f96167fc9d2fe152fc95cfa89f4fbf84f7f850bf84f7f850bf1be373bc768239c9f7dd17476eb476ab7e3b766810fe2e8f1d78ba37703df52be9f7d4afab9f7293f8b949fc549fa7df077f5073f44f7f1a4775523f1e4771bc7675695f083f58d53dfc7758d635dc5bbfb55f6a7ed57dbdfc55bfd6356a7f556fed4fe12faedf6fbea57d8dfd54afd576fd556faedf587f555bf54f7f54f7f555bf1deeaab7ebbaeeaab7d2442100020c810fc85083e31881ff90856d7e3238256848b115e122c8588c8b7fc8420061091622bc2318061188631837f004220904122c206080c0916412c6160c4b209686b40d0318c641906470d0e07be4745bbf8d0340d6ff9223411ce2323c1a51622dda1a5d618c832386e2306922c6920c832306822c682adff19243911a39118461164620fc6340d03190641913ef8e09f7c1df913efb53f84be380d035bfe31906419183491634914af8d04a388c8ec694588b75c69758832506e2307e22c7e507ef37c644fbe3547e44fbe3547e46118459189ce9545515522b1552c6a0e7d555dbedf7cb1550af5037f515522b9532b5502b5542adff507e5507f2507e9f7d4a27cac47d5e2a95f527df507ef37d5354d5054d558ed5054e3a5565c5425c5563b5430aac148faa934f7eaa4148faab0523ebc6d654bf6e5b8b57d5afeeca67c1aff2dcb6817fab9f54bfcb2f5f563e0b7f8a67f60afd3dfeb64c6b9f067e9eff89eff89eff8a47ddafb7bf6f3e9eff89efdbcfb4ff853e9efd5cfa7bf637eab7c14fb1bfe2d5f5abeab7d3dfa91f55be6b700c00180000006012c06be064819f812100018f81803c943f812cb0132b012cb12235bfe063000600e04b152f8132b0121180003812048121181803818039013f80880302b2211a6c1b06318c8323868702ff23a2ed7c6820c6c1adff2446c22e3a199962225c199d918c8322c6622066239a419163411034106468da478da47148822c88220f8e31b06c18c83227df1c13ef82df227df6a7f0a7c7020c6c1adff18c8322c662206620c8a57c6c22e3b199962225c199d920c8b1f8881f88e6913ef8d44f913ef8d44f913efa83f2208b220884bf2962589613dfcb89efc15fe13dfb1bf053f2e4e5804ff896142fc978fe14cfcaf372a3f96167fc9d6fe152fc95cfa89f4fbf84f7f850bf84f7f850bf1be13dfcd48fc53cfa26812f890467fe370dc240dc2409081090318dc21890210c6310c48633e087c4310c4320c8e517ee517ee517ea9fd96fb11f5e3ee027ee4efe6ff8000000e03800204be101c0001ce0380e7e800130000380e038001080e08fc0ff8020381b0f8121304c10193bf9945f99c8f9996f9953fb11f5e3e047d40f9f7e04800280400001203812000700000070240008412901bf00427030090b42608269dfe6ee7d45fb27f9b2df9aa7f9af1f8281f3318cf80008fc000361f001800361f001210000000000024200000048001004614efe1517e1517e1517e154fe1623e15a7e037d40f99e8021f83e8c27e8fa3fcf4fbeedfe8fa7a90a413cfd2b4aa8bf6c7ea2fd93faabf54fedf7d78faabf013eaafd3bf96de038007000000004087c2039c0ff80e06c3e0604c0600e7000e0001df098000000067c21080205fcc9dfcca2fcca2fcca2fcca9fd69faf1f00fea07cef703000000000008c27c6038180900e168180001df04800648200000008c20091a9dfdaa9fdafb7d45fb27f6aa7f6bfbf00bea07ccef6287f03000000000004f080e060192037e038240600000000264800000214882122da9dfdaa9fdaee7d45fb27f6aa7f6af1f7b69f34fc12000000014edfca0381800019f000000801201c3355018002580a8200a944fa77f517ed8fd44fa8bf513efafd44faa7f513eb4fc01fa81f38b085214856d548f9165216a47140bf9485391852148b511472514a29285914e5794ad6d53bfa8bf6c7ea2fd93fd553fd569fd569fd400f9b6ce54bfe759de6eaa7d5efa8ff02bfacdef7cab1f52fea4fd49fdf2bd7c07f80bf523f751ff7d931a4fc09fa79fbef7bbeeec57d6cfab7f56ffbbed6cfb8ff013eb0ff6a4ff6b0fd56fa79fdaadfbaa9f553e54e4090212042108621a0464015f1a1c04fc461011f1208dafc6e1a5d612516199d91251612102120631a4494297f199d91244218c691186611806f807f10d0238d023918260d646237a551545540af538a8554b1a80ff55576fb8ff2c54037d45540b1538ae560b254cb2507e5507fe2a95f507ee507e9f7d4a8fcaa2fd4a27caa57d5082b0ac2a6ac2b154f7eac413dfaa74523eac553dfab11e2aafd2a6ed2ab1dac9f7c1f07d1f44f3efd279f017f44f3eaafc04fbf5000ff07d002fd14cfbd53fd147fbdb4ff9e9f7c01fd152fbd45fd14bfbd58fd13cfc142fd13cfc142fd53dfc148fd148fd400fa39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 48 0x4214046108621884612d7f10862188621d0461bd03708c310de240c53534bf10c431a7df4efeb47d4dfa7df70be9f7d57fbbbf777e9f7d6dfa7df077e78a1144290ae224b122ca44fca42b088290af22d7f5114c540a421fe5829a5f94a58bae5695c58b2c56c8b12beab47d68fa9bf72feabfeaacfea3afea0e7eaa37cfe42100089f84010911f0842c27c21308211340173be10840109821000213040111802000010098ff89e1f897df8972f8960f8874f837f623e1503e74a040019087f88210804310c816846158089209a10b0022044a2106808c80484041158ff957df9486fa83f653e5583e51cfe5623e5503e6c69541f95582c9552b5552bd512b9442fd582c9532c545550b127d512b941faa3f2aa3f507ea27caa57d4520fea4fbea0fdddfa94afa83f4fbeaad559faa784f7eac2b0aae13dfaa154f3eaaaa6aac148faa35daaaaa2a2a8aa344f3eaad482fafb84200021217e2088221109f0092213e1f109e3108700899ff887008962100024844210443784000884110442583e1024001012111861108c112c4110442308440fd05510001090a41fc6220c420002420c8419450009251402269470109a51c0625800121443507e4194ab07c20900a091412115e50944d215c5190a9f7c841bca5203e81b5b39cdb350bede562417e196da640fe6d9a85f6ea0d865b6513ed513eb3fdaac7fc407fd9513ea97e6a47e6a17d42fc270d28ff8279f9a7bf828ff51ff5dcf87f640900120000030007ff8120601237096bf81290012002422000003844000c7df80605adbf5adbf5adbf5adbf1ebeb37d80d7d68fa8df365c000000701c001ffe1000e0000e701c073f4004842001c0701c000840c008e038120489016bfe20199af997df9995f9879f9997f831f5e3ecc7d40f9de9024884210c43109225afe3709237092210c4310d0b1886230c4310d0418dcb6fdcb47dcb6fd6dfb2bf1e3eb37dc0bfdcb47cc9739fa73f4e93a0e739ce9398cc3a0e939a681f3eccadbfcadbfc8fdf52fecafc77facdf5a3ea37c9cdad6b6adabce87efbd6fd2ecb5b56d5e5ee7e5766adaa1fd42fade9f7d7650fed5acff88f7f9bf5350bf16b543fa87f7ea3731f085012442188621244b5fc4218862188741246e1246218a6342c621c1431a7df5b7eb6fd6dfa7df72fe9f7d6df8edf59be9f7c16fa7df5a3e7131986498e6487dfc9926351864983e7e70949d2523ed6fdadfb5bf6b7ef47d48fb87f4f7e0aff6a37ca2701c003800000003efc2001c070240c1202601ce001c00c04260000008400100cf9fcce67ccfcfcd21fccd9fc13faf1f5a81f327c0c00000000006040038180900e2401800600900187084000012108003035f3fb5ebfb5ccfcde8fb5b3fc978fb540f97ac03000000004b07cf8400381800000002422048071a00c0000c3844003060635f3fb5f9fb47bfa89f7a3ed6cff275bee503e63f5aa27db350bed50ff56c34db4c7afcd42fb543fcdb01e3f0d36ca27d67fb567fcda3bffc3b7e0ac7d44faa5f9a85f9a85faa91f4f7ee1fe6a47eb386a7c8291fa8ebf523e397d1a4c1304260842709c211ebe2088c1384c61e7e139ba1585a3a09c1f88c851fe139ba13182709cdd08544f884232321384e138422108c1384e138ccc6cfe130c223058230c74f9871fa40982d0842109c27085a208961484c1684f3523e139ba3a05a25a147f852db042a27c275a85f09c2d308425852db04e13842b1084b0a42709c6d9367f0b4a112c2c1346f68e1f459184d108421244929078f8c43408c2309c1f8930533e249ba3a09a342147f88cfc88424892310df01a04612449190621a0461c8521bd9613c621bc4d1a06f7b9ff40b085a168421384e10ada3bfc4112c290982d0842709c2158882585216cd48f84e6e9681689a851fe14b6c1384e16984a0fc4b0a4270b4ea1fcad9367f0b4a112dea5fc2c134a39fda37fd27c21184d1084912541fa876f8c43408c2309c1f88424892310c43408c24f952f8926e8ea268d0851fe23794bf892248d41f8de81a0461aa3f12a3f1f98a97c5e1887e127df1a07ef3ddf497ef8420fac475fd2cfb5147fbf901d3f07d1f4b3f3451fef73ffe7a7df1cfe9f7ede52ff452ffe7bbf4852f7a279fbaa9f8285faee1ca279f827bf3ab43fa87f50bea17d42fa87f4f7fc1cbea3ff8a17c71fa85f50fea67c70fa8ff73feb3fd43faa5f1bfea5fdeefa7bf50be9e7d74faa9f1bbe9efce5cc13042608421184464046df84c35bfe240901304c6084c21090108442104e347c62f844110d09dfd0357d09ffd0bdfc38f84df087e0d7d0a37ce6c367c48233ff1b86e1206e120484084818c6240c4810863188624319f187e21886220864118ce1a7ee4ffee5fbe1bfc25f841f067ee517ee4efe73a1084110dbf10c6cf8442108424000230466008420042110cff183e01a001008ebafc601a42230466088c0004034efe34ffe353fe30dbe31afe0ffc18f9e7c6c18c6320c8e1a1c357c8e88d3f1a08e1a06c60c636108458d6cb1112e0d63430632108b1a0881a06860cdf17fe32386623866238702b46d23cad2b6bf2c48e7e88e5d88e7e88e46523702400105a00000901c09000209000038120004209485bf803208180484c1384134eff34ffeec7d4ffcc35fcd40fcd97fc145f99884510a42c48b2b8862c6a51a3e5215a4715044148a22a64a290a814942b5a5295e5895058baf54efe247d3ff885f53ff50d3f5073f5197f551be73f47d8cf8cff5d7e45d7e3000201802300020004234efe337d3ffaf7f0cfe0dfc64f90b800844128c0008c4219012010120818303024310211884420424110441a0a9dfcae9fcaa2fd41fa8bf2865f2b11f28c7f2a81f3314aa2a8aac164aa9635197eaaaedf6fbe58a9c542864fa8aac162a995aa815aa715ca0fcaa0fd51f954afa944f9463fabc552bea0fdca0fd3efaaaac615354d5054d519aa75523ea9e13dfaa184f7ea9d548faa93546bb53a7c53ab75461a5e36b9adab8adfa4f3ed18bed5bc5efbd735c05afbd6a67ded7c457fa79f4efe23fd3ff883f53fe9e7c31f8a7f137e9e7d46f98a80c3f83e8c27e8fa3fcf4fbeedfe8fa7a90a413cfd614abf5a11be9ffc40fa9ff557e187dbef899f557ea2fd55fa77f2f9084208862f88630fc2210c1f12ebf20069009811980260842177e000a6119802cfc01084000800108adf1a77f18bff1a7ff1af7f185ff14be25fce9c220c82f7c85613e3110a20164011c236808c177e5214000800308c0008004090a9dfca2e7cae07c3ffa9ff285df28a3f307c0c000000000013c2038180900e0900e261800982400004c03000000214882122da9dfdaa2fdaaefe0fe7daa9fdabc7dea07cc9f6287f030000000000041580e06019216fe03824060986000000004c0300000021488210b1a9dfdaa07da9ffdb4fa9ff685bf6895f7a8bf377094550b5f5283f76fe511059f8001014402e142584735128a2a80a0a8000800a0a941fa77f117e9ffd41f8b1f507eef7d41f859f507e287cdfc215858108422089e1484e160421088620a42b968272482b12cc108942585620b044157ef4efef74fef517fe517ef0afe27fc49fbd40f9b484290a42b6aa47c8b290a474457f9456f9485391852148b511472514a29055f9645395e52bda5795b54efe227d3ff87df53ff50abf5153f513bf5517e78e9545515582c9552c6a29fd555dbedf7cb1550af50a5f5155828a3f54cad540ad550ab7fd41f9541faa3f507e287d4a27ca27fd5e2a95f507e9f7d41fbcdf54d5354153556bb54eaa47d55c27bf54309efd55a89df556ab4fd549a7bf552a9e7d558291f63d2962589613dfcb89efc4dfe13dfb1bf133f2e4e5812ff896142fc978fe14cfc84afcd6ffaa3f96167fc849fe152fc95cfa89f79bf84f7f850bf84f7f850bf54f7ea47eab4ff09efe6a47ea9e7d33c5d16421e88a1d7dbae8ca2c84ffef4f3e8bbb6ee3b88e3d0e739197293f46448f88ff8390eba147fba3110fefd3aeeb980ee393ffd155fbb7155bf14f7f1637eee453dfbb7474631745d156feebbe1f11be9f7e2e8a7df8edca4feb48d6adf7e89e7dd7bc771dc771d9c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 48 0x2efe000000000003800038007000e0024010000002800000e4180015e7e158be153fe057fe0653e02e7e0517ea0fd40f97f84248a02108c29a83f5175f1a04b1c0531244b97c42118501886812c7014c5e12446f297f1792a97c6a8fd41f973f1a13efdc4bf2b1f1784630c437a07e14c69f7c4a27c6840fc9f7ddaf8a6659fea0fd4af89aa0fea2513e3f3d58f8fc8caf5842809221284380962488b8f88432dbe310de268a0248e8a2d3e360a692cfe310e026a85352dff14c6f8686f4fbea77d9cfa9bf4fbeacfcb2f959f4fbe20fcfb4e13842608421188b8f8821318b7f84e168fe138981388c6084c1096bf10602304c208822108271850a77d0bf7d09ffd0c87d72fae5f5efea2fcca07cf0c20016df08021300270844108a6009c01096bf084211340100420004010100253be267be267be2583e22c7e1ffd45f97884270a421085452d3e2084e138421088220c82709c5852453808229844a14c2d507ce4fd9efbefff3ffff3ffff161f77befafd44fa81f3692038000000074967f0800701c00000003844049d4cf80e0381234ac0038c0001d421a4095af3f5ac5f5a9ff62bff2bfe55fd8a2ffca07cdbc2124501084614d41fa8b2f8d0298e02989225cbe2108c22c7e310d028bfe380a62f09223794bf8bde2c3e3547ea0fcaff8d09f7d49f8944ffa30f8c43f27df527e3f0a634fbea0fd44f8fc9f7ddaf8944f9967fa83f2bbe2513ea0fea2513e3f78adf8fc852fecdb18dd328ff31944fccacfa26851fe650be6e9972f98cb9a1a5fa147f9942f994bf9bab59fea27cabfa149ff9e3fa89f327df52fea4fd0a5fcca17caafa89ff291f32cff4fbe54fd6a97d266318c8320c941986320c8320c881951f20c8c1b08380d0c52dff19064a0da4211c44295f4efee17d4dfa95f55feeefd7cfa95f72fea57c3dfa7df5a3e78b812000000000031151f01c0903007030090ac07001206000c0040000001101cef802008169dfd6cc7d6e27d6a7fde0fb43f5b9bf0f3ea2fce060090480950000024120300c000250252002800c012a67fe0c0240c2543faa2a70660513edffd57fac5f547eaffd51faaff547eabfd51fa9ff7abea37cf2ca529c26894a5853fd895bd89a270950becffe0b51fec563edffd57fac5f573eaffd57faaff573ea7fdeafa8df2cfc07000000000029fe1000e03812038a00380e001ce0004c10004000041080cbcfccbf7ccbf7d2affd2cefd4ffb27f763ea07cc9f01c000000000121000e0380e038560380e0000076058100040000e2084c032f3f329ff33e9f4abff4b3bf63f9f8281f2ff085214852162449485214852156429bea67fe4290a42c489294b2916252b4acab7ff55feb17d57fabffabd3faa9ff52bee17d4afaaff363384e1084210906537c410b4270b4271242713c260b421684411182178be11044110441205ebcfdebf7debf7dd4fabff7bd3f53fec9fd6e27ce1c210002088452fc024bdff20c421bc22308400092210d0100022088a1f93bf0000218893f884363be3293e362fe358fe42fc7af8c38f9b084c1084e138423114bf10426084e139ba1088281202709c2708442104e168fe138922484e710446098460a1abfa1a1fa1d5fa1a1f909f1e7e1b7d96f9940f9f584c108461184220ca4f8d0230d0230929108c2326c210c4c1a19611846488c23084318d02308c9120a0f939f1186d12c6846446428ff188681350f5fc6f87c531a04e1c04b1a1191a1051fd2d421084b1184220e8380963409a2127df12fcac7c461088c547e21c04b8684dc08c2588431bc6f120681289f14204c7c532346b1c10a3fc465a8ff18c7014e0f5fc7014c8e2388b60d0fc8e10523e9ba10ac215842709c81118270842109c2710c4609c2b09c8112c2709c2710c4609c8b27fe4afc2c12c885925f7b0ff7abbf7945ff3fdf20fe3bfce46318c6b1ac8320df428be470d04a0da318d63590a41bc8e1a0881b46b1ac8523243238681bd8aa13df253e3991a34ad52f920f51fe335147fa864a2a34247e482a6473152f91c45b08876490a279f4e708a216244164449485287e5791c5611852148a8128a62b05213ff2a8b12bcae2b63a2c8b14a87f2b6452d565fb17f577eacfd5ffd559fd559fd434fd546f9f28421080050fc2168fe10ac2168fe009c41089a1084210002708821000271044009c000004b2fc4507c4c4fc4c87c4b07c4b07c33faa7f0a81f39102210003213ff08443000640b441580270112413422180040904309160200e1010ab2fcaaefca4f7d41fabff2ac1f2ac1f2865f2a81f3630882228721e4efdc4dfdc872284bfdc8257ee845fa8eb8e76d65fb17f577eacfd5ffab3f59bfb0c7e9e7d46f9629826084c108423113bf1042d1fc2b1202b119190982630424d7c418090108496f88420884139c4142cbf4139f4313f4321f583eb37c2ffaa7f3281f3b9305610842109064dfc410982b13c261202b0849af856d1044158422188222058b105eb2fde4cfdee07d60fabff7bf7f0bbea9fdaa07cd7cc15842108423120410982b0b4261202b0860108d6b1056108846104425858c18deb2fde4c7deaefe8affdeb37dca9fdaa07cc8c21305a10842a292ff104260ac2125be10882208a0a40901585b31284198941c4c41f2cbf627eaeffcb07fcffffcb07c2cfaa7f513ea07cdcc21204b10862188c8257e3108c25884318c461888d120684644b1a86858c4412c8b60d0372cbf72bbf7129f4fbeaffd60facdf7057f7a81f37f6b9adab72da49fdab7a1eb9ae087ac92fc75a7b5cd4f3ec77d46fa8df7abeabfd3cfb6ffdb5bf4f3e14fca9f01c0038000000020927f01c07030090980901ce001c09004130000008407384010198ef99ebf99f9f99d5f99d7fadccf84ff75be68b812000000000020ac070241201c1201c00982400004c48000004290318208c2d63bed7afed577f053fed75fed733ef54fe62610ac2908421104414ac92f84e148421088420a43209c720a4211084b4916b10583405ec77deaefde48ffca7fdeebfdce67deeb7cd048120024000002003c9f0300c0246e02409480000242b0000001c200006023fe102d7cfad7cfad7cfad7cfab3f59bec09bec5fd46f9a8e73f4e7e9d8731ce739d2931d8741d2931d0c23bf95f3f96b3f9243ea5fd5ffab3f59bec5fd46f939b5ad6d5b579d121f7adfa5a87f5adad6af2f5bf2b50fed6b543fa85f5bd6bb287f9ae33237ef51ff350bef573ed6a87f50fefcc7668f1986498e6488ffc992635186498477e70949d2523edbfdb7fbcff6dff037d3dfb87f4f7e127d3cfa8df29dc07000e000000011ff0800701c0901c4809807380e00020130400000210004033e5f33aff347ff3321f4b67f08bee97cca07cc9f01c000000000181000e03824038900380100000c4842b000004842000c0d7cbed927ed79ff481bf26cff254fed503e5eb007000000012c23be1000e038000000090881201c6803000030e1101801a00d7cbed79fed237ea27e1cfc9b3fc9d2fbd40f98fc6318061233e31916ff886820c647086b5fc631804310802108444fc0308c0311168f9200f9168f9163f90bf567e4087e60e10800467c2008421085600842008420084010911f0082009c21613e109843089600b49f10020131ff12fbf1329f1109f1117f07fec47cda4811842108621884612d7f1b8461a103708c210c434090310c4310c4622d7f10c431b968fb946fb94dfb97f55ff127d59fb96dfb81ef9b08424084810c43408e3408e21084310d2230cc231043408e3408e310d2230cc299087f89834118e61fee537ee22be9f7d94f907f567e6ae1084290ad22ca47448af95c44162459085215a47148c2b88e2bc8b290ad238b2c10ae227df23a4a21be49948a8fcb1540af54cb12b4af7e8ad8e8b12b8ad915eed15f1d21f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 48 0x2108007dfc20084faf8421613e10ac41089a00b9df08420084f7f84223000109ebf088c0088c201e1f00983f88f9f88caf8972f8960f8a5f5a7e73670b0210842120cf8f882138561684e2784e2598213dfe16844112c2b084431044112d040bd83fbcc3fbcc9f963f677ef7efe28fdfdfb540f9c384270b021085453dbe2084e158427afc21104410b4271414c134c19844a13433104538283e60fe647d7fff8a9ff8b0ff960f8a1f5a7ea27d40f9cd81000643d3e20842018c43205a1205a0230853cfe10b00a2044a210882100c210eff88ac1fcabffca797d41f95ff2ac1f289ff331085214852148e89e3f2bc8b8e8a787ca4290a4614c46288a514877fca651ddf2c8a5694e5916456caa9dfcc7fa7ff2bbeea7eab07ea377eab4fea007cf1e330c9322c91dbf9324c6ad7fc324c3a7f3697f29479a89cdf9291f6cbe637d4df959f55fea47d66fa7bf137e717d46f980e03800700000000edf840039cecf80e048182785ecf80e7000e00602608000004c10004731cbf0199bf98ebf98c5f9972f9966f897f5e3e70fd40f9d9e060000000000302001c0c0480713c0c003004800c38420000090840013164601acdfda757dabffe6cefdab37e4bc7daa07cc76018000000025874fc2001c0c000000012118192e00e43a3e06000061c2a0018462c8727c0d66fed5ffed39fea27cabfb566fc849f9bdf503e71a10a4290a4744e6f948569191e14e5f9485230a42988b510a4393ea514ca38fe5914b1895e539652ab37f313ebffcaafb3bfaacdfaad3fa8a9fa89df3bdad9ce6d9a85f6f2b138bf051fede4ce1fcdb350bed383f06c147fb5c5fa89f6a89f59fea27cdfff8deff94bfa89f78ff09c148fa79f553f04f3f54f7f5153f34f7e832608426304c131b210882812021098260982110841098ddf9b9f089c11042cffc2b12048120261044118cd9fa16efa179fa1abfa20afb1ff66be9dfd3bf9940f9ff84ddf842167fe10b42167fe10ac41104210842108561104210856108822088420ae7f129df12ddf129df12cbf131ff1307f4efe9dfc2a07cdf42220c6428661286620b481688a81144418ca1108a510c4428963194aa61bea53bf0dfd79fa965fa98ffa983fa93bf9540f98c98c6e7c260b3ff0b4480b4480982630426084dbf883e1202108426d7c42104411044210463363e853be85bbe853be8597ec1fd9bfa77f4efe6503e75e60b43309850098500982136fe19842d98822084210888208822088a2094ad87e0c1fe0e57d4efaf3f82cbf8307f4efe9dfdaa07cd04c1686613066130a013043e0cc2108dab104210844258823108221344118df04eff061be9f7d79fc165fc19bfd13bfb540f98c982d084daf8421088220866130bca0fde2f04c1513e10cd44f8941f882208822507e20a83f507f087d3bfb0df683ea77da0fb93f683eb2fda0fb07f4efe9dfd44fa81f431184d108421906258c427cd3cf88c5989e3809e210d41f8deb1886268c45134621bc6fa30dfa29df6dbebcfe8b2fd83fb37fa277f7a81f36b1b3f1208f27c6e1b8481b84812102120631b8431204218c6e10c4b9fcd8f886218882209ca77dcb77dca77d8efb57f63fecd7dc04fdc9dfcdfc0d8fc1f46c3f47d1fe7a7df843e9f7df47d370a42b0ac13bfb0df53bebcfd55facbf71fecdfd55f809f557e9dfcb6c81244210882188c235fe2491e4f8d839092342c4218c6230d0241abf347e2188623104410c6872ddf729bf727ff62febe7d68fadbf727ff428df3a708421384e108c46bfc413842609c26084421182131a9f343e113822404e168fe138a42488c139c41104414a16efa162fa1a1fa0d6fafbf5f7e9ffd45f9940f9faa02888229006afd4012a040486a70cae0004418c8a20845294452adff289a428965238a3414aa4efece7d57fa98bfa968fa8d3fa848f9b18421357e0084d4f802168fe101c2168fe101c00084210842b0842100822088420052012ddf127ff127ff1313f12fbf11a5f4ffea2fc2a07cdf4914042108461354534fe340963809a2488d2f8bc2488de52fe27a54cf8d51f8a03427dfb8970d0842309e328d0258fc268a02318621bd0380a63a0a6342070a3b5f14cca17d511347014c707e8704653ecf12442108a21bc4b124468fc5012474219ff1e0491086677c6258e0258c43789a5134ab7fc4d1bc6fa277f673eabfe8c5fccbf98dfa08ff37f384e10842108c468fc41384c6343e1385a3f84e2c04e231821084cdf8842304c208827108413882942ddf427ff427ff4313f32be62fd3ffa8bf3281f3c33852108421094867fc4109c2709c271602713601084222082c1044d088a2685a20c1cafc1c0fb3df5fbf0703f0327ee07df6fb540f9aae038000000000242001c0701c0701c07126600000001c215800248000388224812b61beb4ffec7d3ec577f05ffec577ed503e64e133be100426080e0084cdf84010800108841134013842108a600802008049dfc4667c4cf7c4c4fc4647c45fa8bf2dd2450108421184d514cbf8d0268e026892232be2f09223794bf89f0327e3547e280d09f7d49f89b08b7e2108c2323e328d02613e3f09a310e14b8e0298e8a98e1476be299942fa8c7f8a6380a638419ef8e0851fea8374ca3fcc631a6d31be86a147f9943f9ba6317e652fe6ead58fb57ffa149fbdc5f98cb6a16bfa14bf9943fccd451ff7428ff3285f313f38185f3285fa187f5a99f40d8c6320c832386618c832306c20c686106419068220682adff1906470da4211c44453bfc54dfc8bf55fec5fd7cfc568fc443fb968f9a6842108421189e23058dd042108423485216242108442588c158c42684ed50fe21344d0ca09dfe09ffdb4fc47f8313f8185fa2a7f6b69f369fa73f4e73b0e839cec3a0e73a5263183f2ffe741dccca9bfb27ffb2c5f577ed67d4dfadbfca8df27380241202540000090480c03000307e1281290014006009533ff060120612a1fd5153820513ea6fd4dfac5f547eaefd51fa9bf547ea6fd51fa7ff51bea37cf7e0fc00c000038007000e00244000000000000000500000390610b0df027ff02c5f02bbf02fbf02fff03a7f2a81f2d7294a709a25296181f624bffadec4d1384a85f67ff09b158fa9bf537eb17d5cfabbf537ea6fd5cfa7ff51bea37cb3f01c0000000000c0f8400380e048122800e03800738001304001000010420330df4a7ff4beff4abbf4afff4ffed8fd40fa81f32720380000000001d25ffc200252a67c0701c091c00700000025211000718000394417816c37d89ffd8b17d8aefd7ffafff63a7f7a81f35b0852148521624494852148e290ab2394cffc85214858912529652294ad2b2aa6fd4dfac5f577ed67eaa6fea9ffe2a37e2a6fcc9c21084210cc62118299a99f08421085e3108c17842310a613cfa10cc62118382319e61be9ffd62fa89f577ea27d7ffa89f773f0503f34ffe6fa409221204220862117df1248f27c6c1b0491a162120631890340905efcb8f886218882208681b94efb957fb93ffac7f5f3eb1fd6dfb97bfa146f9d384c1084e138423117df1042131827098d90844140826098bcf96ff089c11202168fe138922488c13882208c285e7e858be8757e8757eca7d95fa9ff723e6503e7ff9cfd39cec3a3a739ce74a4c639d8747725dfcb3f9d07a332a2ff2b17f2a7fdfefabff653ecafd4bfa8df2a5405088251005efc4518ca55004a828181a9c35500a0177f109455094a5bfe514c8a12d44a28682aa25507ea77d9cfa9bf507eacfd41fb97f507e5d7d41f885f3fb084212f7e10979f0042d1fc203842d1fc2038001084210842b0842108822088420052253be25fbe24ffe2643e25cbe25cbebdfd45f8540f9be = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_192 : wideChunk book at3 at4 0 192 29 0x1237f1208dafc6e1b8481b8481210212063189037084218c6230c48cfd0df886218882190684394efb96efb94efb1df5f3eb47d6dfb93bfa146f9ce842108421084c1084200a31f433e2543e2100271237f11aff117df114bf1235f233e3ffc436fc99429084210846246be2304e13842139c211052231827084e108842304e1322ff42fe113022318411309f0b0680a51057d06b7d0eafd0d0fc8bfb2ff1afea9fcca07d04c24884211043408c24a44212463189223244218c62308c945be857c4310d02690445bfe470d034394efb94dfb957f949f5f3f007d6dfb86afa146f9d8c63196642106699c641b2b3210836515f9fff6a0c875d4dfdd45fad9f517ec3fd7cfb0ff5b7f951be50f18ca67ccb338c8c98c65990841966420ddea29f3fbed4350eba8bfba7ff527ea7fca2f921f22be3f7f2a37cae5233f515502c54e2b94551541f9541ff8aa57d41fb941fa7df51515fa941faa105294a5555055155545557e94e54555aa77f537ea77dbffaedf597ebb7d68faedf44febb7d3bfd546fa488c7d50f8d50f88420233f45be6afcbdf943f227e897c68f8bd8c7c000000000000024000000908021377e1353e12f3e145fe1223e1447e33fc11f90d842145be100000084210ac00004210856000421006420844c27c019084112c019040253be24ffe25fbe2283e2787e2443e337d45f8540f9b9c6300800104231804019c0208400222bf2183f2229f5177f213ff210ff221ff1f9086221514f940220c600804418c002004200405914411b405910a25846b292800294efa93ffa83f53fea27bea21bea43bea517e5503e6c21144290b1230ae218a897ca42c88e290a822144560942910ffa90a81625948a52b9a5896457b4ae8dca8aa27f34fea6fcbafaaffaab3fa8ebfa8cbfaa8df3e50840044be1004288fc210b09f085620844d005210840108446000211180100021100211804c1fc4887c4697c4b97c4b07c43a7c64fad3f0a81f39b02000c887fc4108403188440b4240b40160cb408520190221100020c24008232204560fe55ffe543bea0fcb9f9560f9473f9463f9540f9b6821bf83e884fe8fa3fcf4fbe827e8f3fff4f52148560a47e95a279f4f3e9dfd4dfa9df6ffeaafd65f9f9f6cbeaafd3bfa79f51be67e10842867c2a87c6208421423e140fe00090df890af88d1f88b8f889df9f7f3b7e218be4678000000020a19f01c0001c0038409000004842003021084c6e7cc687cc5bfcc85fcfaf9d9f183e07fca4429084210846242be2304e139c2109c2141fe20a427384210a05f1082738822304e650fe210984f86426852853be84ffe85fbe8273e7cfcebf8bff517e6503e7eb08c2320481423e4190432213f220df219ff2dbe53fc84dfc87c7c82f7c74423e001c003800e77c000000136fe141fe1417e12d7e126be13dfe2efc0ef8f484210842129106f88c1604282fc33084f3088216342108444118381044d09c4509ce26865060ff0703ecf7d7efc099fc0c3f8b9f54fed503e70e10842108462788c1604300cc2108d3808592084211096230703109a13884d134321a5304eff04ffe9f7d4ffc098fc0eafd145fb540f9afc2508d03f902428525214a55209f33be607d480fd45a7d44bfd47b7d42d7c7940fe001c00480000000009b5f0a05f099bf0a01f092df09ebf167e067c72c21084210a8a80fc460c821403e108422088c16066109e611283898822684e2504e754438f29df333e9fffcffffcb07fc54fc58fa8bf513ea07ce6c80090000300000000011012018120004ab3ffeb2ffeb3fbf32cfeb257e7a7ce9f9088421084310c4b79fdf1bc4c108421906258cc26084350d2c10969188e3688ef50fe51346d29fbf1a53453bf44ffe9f7d4ffd094f9e5f39ff4517ef503e79e1144290b1230b122ca7dfca42c887c7ca42bc8b5fd4456147b7ca43d3ea829a5f94a58c6e589632e16313c7e57d4fcf997f537e597d57fd559fd453f9e3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 221 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_48)) (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_144))) (wideChunkSafe sound4 g3_192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 221
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 48 0xf7c1f07d62407e8fa65ea1fe0f83e8fa3e9978ffff3b3f7d7d47d13cfbfb484142fa99fac28a3fe1c557ebcfd7efac5f753eaffd55fbd3f53fec9fd8afb89f62becefd0b7bfcf8299f7daafa5df980fdf8299f7da91a3e977e7ca97dea97d3efa95fa3c7afd149ff94bfd53cf8f1f1d7f04f7f4e414cfd6144f3f5da79f1bff4bd2eaafd8efb17f577f117d57f8b7f137eaafc26fa849826084c1084e13842310fdf11827098c3efc2737431b7c2d1202d1190a3fc2737426304e139ba10883e1191909c2709c211084609c261dfe3a7c2713029104460b0c377c460a10c77d03e7d0c4fd0eafc5af899f093ea9fd614c168421085213842313c4d0a4260b4299a91f09cdd0cc261350a3fc296d821f0533533e1384236ac4d0a5b609c290844258961305ad1cbe190d82488426864d1b7e340d1063bf01eff0577e9f7dd4fc04bfd153faa4842789a21092248c4312de3d7c681184613442124491906258d02309f34f3e249ba5989a37a147f88cdb092248c837ac68118af1dbe387c521b04d4a87f2886f2b9e367c687a97f1a28c77e8aefe83cfdb6fbfdf167e24fe8117d696b6739a8ff6ea6a1fdaa1feb11e3f06cc77fcd47fb75350fed50ff06c1aa27d4bfb558fa89f50fea27d67ff876fc144fc13cfcd48fc2f350bea47d74fc14cfd54cfcd42fa85f84d61facbf627eaefd60fabff587eb07d61fac1f087ea9fd70fa81f6179ca8ff51ffad6ee3afef951fe3a7f439fee397ef9563e38fd49f8e1fba97f4f3e9e7d48fae9f5d3f7dabdf597ec4fd5dfac1f57feb07d66f841f54feb8fd40f9fea1fd43fa85f50bea17d43fa99fb279fd0dff50be377d42fa87f533f651fe36fd67fa87f54bf652fe367d3dfae9f5d3e9e7d42fa91fe2e3f63bea07d5dfbb1f53feb8fdd7faeff733e0ffdd6fa61b5952fd93dfdb56533e35ff9ce5b56573eae7f961abeac7d52fa7bf533fb4f7e347f5c5dfebe7d7cfb59f5f3eaffd59facdf56be0f7d8bfa8df399fa7e9cfd39ce76246bf98e780be750fe9b1d43fa2e7e9fbd39d2754be6c9ce74a4c749d0719feb665abfe5a1fe61efe590fac1f59be0e7d96fb13f503e7a3f4ea1fce739ce7626cb39fa750fe750be7eaee750fe73aa5f39d8a1fd43facea1fce74a7a64a52f90cdf5b147fb57f51ff13fd47fb59f563eaffd4cfacdfe2a7f627ea07d124a5364a87f4a589627b61abeb4a7a950fe94b18c4f5699285f4a87f75d2a1fd8c65943fad324ba432fd6a5fd9a6affa6b3fa1a7ec97d5ffac1f59bfc65bec4fd40fa0ca1fd43fa85f50bea17d43fa7bfe0d1f51fea1fd42f8cff50bea1fd4cf8cdf51ff959fea1fd52f8cbf52fea5fd3dfa85fbed71fbe5f75fef3fdd7fc0df6ebed9fc1bfba5f5c7ea07d1f7393efba2e8edd68edd9a0c9f8ba3c75e2e8ddc317d4afa7df52beae7dca4fe2e187f1527e9f7c5ffd45efd13dfc691dd548fc771e4771baadf5a3eb47d4dfb97f55fe2dfd59faadf06be94ab0ac2158421084e14906327c460a4231fc2b0adaddfc265e44f0ac4b7e8295b8bf0ad610ac2709841588c148421384c2188c14845df84e208961389016096163d8ffbde1fbd7dfbd72f8b5f583e0c7d88fa8b9ea6c94a52c4b12e40c5f4f52e2fd9c4f596b2f49b252c4b2c9b2d2c4b12b449c5fa5b25b34c7ff4a07f4bffdcdfb29f8a7eb07f4cbfc17fc8df3a18c6e1ac6320c8c1a48343861f910330d6358c641918341068220682cc6b239ba1a576239fa1997620c8c1a08e69103f145cf8e441bc8e2b48e2308e2222c7fe2befe2307da9fb29f167eb07e2c47d39ca53d4d929625894fbf017fe9ea5c5fa52c4b12b4b15cfa7ac533f65ed366258a67d365f951fbc7f4a7df547eb6325f4efecc7d3ffb25f713ec97d9dfbc1f783ec97d97f82df517e8fb5b39cdb350fedb5622f7e0a3fdbc98bbf9b66a1fdb98360a3fdae2fd44fb544fa87f513ea5ffc2e7e0a5fd44fbc7f84e0a47eeaa7e6a17e17af26a17d42fc148fcd3dfac3f63fecc7d7dfb9bf653eb0fd60fac3f11fe0afd88fae1f503ebb610f7bca97e0a67fca5fe0a47d76fd45bfa7df527f0523e9f7d3cfc35e16bfe54bf0533fe52ff04f3e9f7e09f7d49fc229fa7df4f3f0d341f71bf071bed07da6fc18afb6df167e9f7d6cfb41f783e9f7d8afb41f64bfe587eb0fd60ff94bfaa5f6ebe9f7d8dff98dfa7df587eae7dbaff94bfac3f5c7e9f7d55ff970fa7df587ea4fd71ff948fac3f5dfe9f7d61ff970fa7df587fe55be9f7d3cfa93f5c7e9f7d61fac3f163f4b6d654bf6e5b76533e2bff96e5b42afd5cfaa5fe5854fab1f14bfc533fb147e9eff7c5dfeb6fd6dfadbf5b7ecafc4dfacdf56be0a7d68fa8df385fa7e9cfd39ce762457f992715be7ea6c9b22e673fe7ef4e7ea52a97cc639d293198740a1f3a19966bf965ff95f7f9883e267d66f825f5e3ecc7d40f9de9ea6c94a52c4b1365a53d4d989efd3d45d364a552fb38965943faccc4b13d59989789ff9399a66bfa787fa65feac7d95f897f59bfc5e3fa503e72f74d6318c6599c8157e831ba673febd1ba8b9ac632cc83233a59908419ed465a85dd9afdd98fde47fb2ff657e257d66f823f5e3fa663e6c6529b26c94b12c4f6c2a7d694f5364a589627ab4493dfa7aeba6cc4b2ca1fd7e62543fb84efc9ccd335fd2fbfd0a7f64becafc49facdfe311f663ea07cf2631ba6b18cb327df80a5f418dd339ff31966419065ab1f3751b3596647919ca7df513e852fea27d0b5b3ecd7d97fafbf5b3ee6fd6cfbd3f123eb37c10faf1f64becc7d0ad0fea1fd42fa85f50bea1fd3dff051fa8ffe285f143ea17d43fa99f13fea3ff2b3fd43faa5f13bea5fd4bfa7bf50bf74f7eb8fdf3fb99f7e7ee67de8fae3f6cfe07fd78faeff503e8fa8ff51fea5fd4bfa97f5ebea3fd64fae1f523e26fd49fa91f527eaa7d47fac9f52fe267d4bfaf5f51feb27d58f897f527e257d49faa9f51feb27da6fb33f51feccfd92f893f5b3e247d49fb0bf69beccfd70fb03f52fec0fd55fae3f56bed9fd4bfae3f557eb87d49fae3f5c3ead7d49fae3f557e23fd71f88df79d9ca97fceb3bcdd54fabdf51fe22ff59bdef9563ea5fd49fa93fbe57af881f0f3ea47eea3fefb57be9dfc31fa7ff0b3ea7fc26f83df06be0a7d5efa8df3cb49f889f4f3f7def77ddd8afad9f56feadff77dad9f71fe1dfd61fed49fed61faadf4f3fb55bf7553eaa7c30fa7ff0afea7fc25f83bf067e09fda8fa8bf6a3e9dfd03c8120424084210c43408c8117e343844f88c210fe2411b5f8dc34bac24a2c333b224a2c24204240c634892852fe333b224884318d2230cc2307ff0ebe21a0471a0472304c1ac8c7277f7085f727ff72f7f093e0e7c18f825f5873d4d9294a64962517327a9b493dfa7ace27a8b652952ff2d2589459366198959bb20e3f24196ed277fd28bfd2bbf527efe7d53faa7fd2f1fba81f3ab3db2c9f4d9294a64962506ca7a9b4841fa7ace26c8b652992589459366198959bb20dff24196bd277fd281fd27ff6d3ea7fc23fc4dfd455fba8bf3ab8c6c9ac632cc8322e6e9ba6b18cb32108375aa47cdd770d64672b32108c9b21f7c35fb50659fe875d3bfddd3fdd45fad9f517e117d96fb11f623f7503e7a29545515502bd4e2a1552c6a207d555dbee3fcb1507ff515502c54e2b9582c9532c941f9541ff8aa57d41fb941fa7df52a3f287df5289f2a95f5420ac2b0a9ab0ac553dfab104f7ea9d148fab154f7eac478aabf4a9bb4aac76bb7d3bf85ff4ffe157d4ffaedf087ebb7c15faedf0f7edf7df07c1f47d13cfbf49e7c3cfd13cfaabf0efefd403afc1f40e7f4533ef0e3f451fef0dffe7a7df0dbf454bef0d7f452fef563f44f3f050bf44f3f050bf54f7f0523f4523f50d3eaafd3bf85df4ffe14fd4ffaabf083e19fc32facfee3b8e751d17476ebec31fc76ab7c30fbaf1dbaeee393ffd155fbb7155bf14f7f1d31bf5dfeed715dfc6e9efd5efbb49efd3ffd1d18c74ebc6eebc55bfbae17fc2efa7df8edca5fe3b7297f8edca4feaa47e8a47e29e7eaa47ea16fe89e7e3b4f3ea9fe3bd2d5f8ed3cfb3df8eeeaa7dbf739dc7728e8ba2adfdca4fd5bf859f8ab7f8e7e15fdca4fe3b75ddc72f7fa3a2a57e3a7293f8ddcda7e3b7293fa2abf72b7f8aadf6a7edefe3a4f7ead7dcb67f8a2fe374f7eaf7dcb67f8c8fc2af853f6dbf156fee69bf156fee69bf156fee5b3ed57da7fd1a7fc58afb55f69fed57c28fd18afc76adfd5efc77a647f1dab7f09ff1ddd85fc28a513efd13efab9fa714afd14afaabfa279f557e137d4afaabf8efe12fe89e7d4afee974fbe127d3efab9fa714afd54afab1fa2a7f52bea4fe811fd4afee976dbede7e8de7da9fb55f52bec97e8117d4afad9fa315f52beadfdb6fad9f5dbeaafc21f841f4fbec6fd4afaabf4f7ead7d3efa97f573edd7d4afaabf4f7ead7d3efa97f573edd7d76fae1f4fbeb87d4afac3f5dbeb87d4afaabf5dbeab7d55f83ff52bfb527eb8fd4afed55fabdf52bfb527eb8fd4afed55fabdfb91ce2b9fe27bfe27bf56bfc5abead7c1efa7bf56bf0cfc1dff16afa91fe2b9f073e9efd3dfa7bf5d3fc54fe9efd6aff226fa91fe37bf6f7e9efdb9ff196fa7bf647fc647ed3fdbcfb1bf607eae7d81fa7bf6ebec6fd81faadf637e0dfd48faeff4f7ead7d48faeff4f7ead7dabc62a57e358d53dfc79555bf1daadf06bf555bf1e7c19fc775dc6ea57c18fd6354f7f1dd548fc7554f3f1d577105fed57da9fb55f6f7f156ff569ff1623f562bf156ff556fed4fc16faedf057ea57d8dfd556fa95f5c3f555bea57d70fd556faedf587f5523eab7d77fd548fa7bf56bf54f3e9efd5afd548faadf5dff555be9e7d77fd76a47d5afd769e7d77fd556fa79f5dff24b9c573fc4f7fc4f7ead7f8b57d5af829f4f7ead7e19f827fe2d5f523fc573e097d3dff13dfae9fe2f1f4f7eb57f9157d48f823f6f7ede7d3dfb73fe311f4f7ec8ff8c8fda7f821f4f7ead7d5cfb03f4f7ead7d5cfb03f55be07fd8dfaadf57be9efd5afa91f5dfeab7d5efb57a4fc0efa79fbef7bbeeec57d6cfab7f56ffbbed6cfb8ff02beb0ff6a4ff6b0ff6ab7f6ab7d45fb63f517ec9fd53fb2df623ebc7da8f807f6a3e9dfced7e9fa73f4e739d29401df31c0df9fac837e9b1b29b1fbd39fa949b2939d293180bf813f3a0eb6653bfe545fe545fe545faa7f65bec47d78f805f503e77a7b6593e9b25294c92c4a2e64f5369019f4f59c4d9299258945b8c3312b376403fe4832dda4effa54ffa773ea2fd93faa7f65bfa5e3f76d3e70652c6312c285f9731695aae3fe3802ff896142fcb98b4ad392a3f92a3f59ff2573ea8feca8fd52fa89f52bf850bea17e789a91fc27bf9eabb5c3e9dfd45fb63f517ec9fd70faa7f5c3ec47d70fad3f007ea07d4a50fea1fd42fa85f50bea1fd4cff13cf815fd285f027ea17d43fa99f023ea3fc07facff50fea97c06fa97f563e9e7d42fa91f017eb8fd3bfa8bf6c7ea2fd93fae3f54feb4fd78f801f503e94af7527f74f3f7ddf6af7eeaa7d5ef809fdabdf6a3e01feeaa7d49f805f4f3f7def6b57eea9ff6aa7eeda7d8afad9f56feadff6c8feea2ff6c2feec2fc01f801f587fb57bea4fd81fed5efa93f607eab7d5afa79f56bfb5dfeab7d5afadf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 48 0x293f373e9e7efbdeefbbb15f5b3eadfd5bfeee6c7f6b67cd6f99bf587fb527fb527eab7d3cfed56fed5efabdf4efea6fd4efb7ff63bebe7d68fadbf6a3e9dfd5efa8df42d304c1098210846109b7f0986b7fc4812026098c109842104c10884209cd5f999f088230a0dcfa0d9fa0aafa094f8fdf1afe327c57fa045f9bee000000380e000826dfc0700007380e039fa000406000e0380e00042039a9f32fe00a0006c3e0484c1304062d3e62a7e624fe61f7e636be31fc56f887f037e7df1ac6318cb5b906cfd19374dde98c6ead685d8dde98cb5a106ef4d3f995f338c8c9942fbdaf6efede3f4bb5d4efdd3ffdd7ef8f9f687ef0fd97f885f517f9503e806d6b5cd6d5b9177e5765ad49fcd3cfadab7593dfad76e350d5bd197e56a97e6637e6e43f5350bef7bf4de3ad64f3e9dfd3cfa7ff56fea7fc7bfc4ff4f3ef0ff6a2ff4a07d10739fa73f4e93a0e739ce9398cc3a0e9398c697cc2fb326c7f24e7f26bfd4bf925f1ebe357c61f8a9f28708421e8721c8cdcd7fbae8b210f439ce465d9459e8739d6e2119b1a3f307f072167fbb5050bf17bb51e3ad6da9dfda7ff56fea7fc79f8d3f183e29ff6a2feea07d03c2288521624595c4314d5f9485691c5411052288a9928a42a0521a5f2b5a529625695c58aed535be547c9bf923f213f51e3f517bf5343f5103e72b57e001a9f0000d87c006000d87c00484000000000009000000012000401084b3f84d3f84a7f8490f8477f845df84cff87ff02fe67600211046434be00046210c80900809040c1818121823108800848408c81494b2f949af94d1fa83f23fe51dbe5173e533be50fbe6775b39cdb350bede562687e196da667fe6d9a85f6ea0d865b6513ed513eb3fdaac7fc677fd9513ea97e6a47e6a17d42fc270d28ff8279f9a7bf828ff51ff5dcf8b0fd83f94df5ffe477d9dfac3f583eb0fc47f87bf5a7eb87d40facfb5cd6d5c56d333ed5bcc9fbd735c0c5fbd6617ded8b789e7ccdf94bf267e46fc83fa79f1d7e607cbafa79f0f3e59f80e001c0000000104ccf80e732fe0381b0f81813018039c003800647c20980000189f08420084c58fcc657cc527cc467cc3a7cbff973f0ebe04fcea7030000000000083327e038180900e1680e00191f04800648200000008c20091a587da63fda51fc8bf905f68e7f697df0e7e047ccef030000000000041580e0602403824038013048000098900000085220842c695ff698df6945f8103f68e5f6971f7871f2ffc120000000145317e0381800189f000000801201c3352c18002580a8200a944f95df287e4c7d44f987f513e457d44f8e3f513e5efc36f80df38b0856160421088220a56617c270b02108443105215cb41392415842250969105840b1e56fde4bfde60ffc44fde387cbcf96ff786bf34bad9ce6d9a85f6f2b1303f051fede4cbffcdb350bed2fbf06c147fb5c5fa89f6a89f59fea27cbdff8bcff94bfa89f78ff09c148fa79f553f04f3f54f7f52eff34f7eb0fd83f941f5ffe447d9dfac3f583e19fd69faa2a1fd43fa85f50bea17d43fa7bfe175f51ffc50be5cfd42fa87f533e5c7d47fb9ff59fea1fd52f96ff52fef77d3dfa85f4f3eba7d54f96df4f7eb8fd9bf93ff5ffe43fd9dfae3f59be197d78f96bf503e9ff169f365ae3fd7a45d7a45cd9367263656b42d6cfa2e63196b421062cfe58fcce320cf6bcce7159fba9dfbaddfba9df63bed5fd8ffb35f4efe9dff2a07cf45e57a9ae1f5e5aa47d797a79f5e56b5b3f34f3eb6addad3d6d4356f465eb995ff9b90f9bdef6b9d74f3e9dfd3cfb0df56febcfd8efb57f4f3ecd7f69dff4a07cfec651a421e8739c8cb910587e8cc548fa34e4f3e8bbd0e73afa720b2f95bf8390a3fdc88bdcf75dd7db0dfda9df8e3ebcfd8efb57f63fecd7f69dfeea07cf4d13e59fd44fcd44fa97f9a91f513fa9ebd3f4df1fcdf1fb4df9b4ff7c7fa7c7ec97da0f965f683f3513ea5fd4bff944ff944ff961fa89f5c3fe587ea27d4bff93cfaedf4f3fe4f3ea27f4bb7d76fc31f4efec37d4efaf3f817eb2fe05fb1ff817ec1fd3bfa77f5c3ea07da8d2fe58fd4bfa8ff563e587d49f95ff527ea3fda6fa8ff64be577d6cf95bf5b3ea3fd55fa97f527ea5fd61fac3f587ea5fd55faabf2afe9dfd86fa9df5e7f0bfd65fb07f66fe9dfd3bfae3f503e99a93f2b3e9e7efbdeefbbb15f5b3eadfd5bfab7fbeef0c7cabfac3f557ea4ff6a4fd56fa79f55be9e7d3bfb0df53bebcfd8efb57f63fecd7da8f807f6a3e9dfcfc45d16421e88a1d7465164155f7a79f45ddb771c9efd167a1ce7232e527e8c951f297f0721d7428ff8be24f7dfa75dd7da77f673eabfd8bfaf9f5a3eb6ff618fcfeee9ba6318cb5b90557d06e98a9f9bad80beb50fe84f7eb50fe8ce4c65ad08464d929fe527cce320dd7b5e67aed75bbf74fff74ffec4fe1efafbf5f7e9ffd45fe540fa109ea543fa5294b12c4d9694f52a1fd2b3fd3d9285f4f5f6523e94b18c4f56bccca2fa5897e9324bdafb32da61bfa4fffc7d3eaefdacfa79f65ffc577fa503e7ce70cc21084260b42b0ad452a3e298641384a7f8544f84e13289f52fe169d42f856a27f415cf42547e198421305a15856228944f86413184114c381403314e0ddfc383285f13d4f14dfa0e17614c38f277f67bebf7fcc4ffccc7fc537c2ffa8bf5fdba651fe6318cb6d1e52fd0a3fcca1fcdd3149f3297f3756ac7da51fd0a4fda517cc65943f43d0a5fcca1fe06428ff3285f8420ddfcca17e04efd6a67d49fa77f67bebf7d49fb13f283e4ffc2efa8bf4f36b5adab6ae2e27befcaecb5b56d50feb50fef5aeca1fdab6adee7e5769b77f5c26fd2d42fbdafd3789e7d3bfa79f4fff257e44fb13f687e9e7d98f85bf517fa663e832d6b5cd6d5b9177e576d2a9f5ae6b6add65d976b350d5bd197e579993bf9b90fd4d42fbdefd3789e7d3bfa79f4ffeda7e23fb13f687e9e7d97fed53fe9b4f9f3b594cfd93dfdb76533f6e7396273fab937f267ea97f96da93f4f7ea67c96fa7bf523fc5dfea6fd4dfac5f577ed67d4dfadbf56be9ffd46fa8df399364a87f4a52962589ed89cfad2954be9ec942fa543fb93cfa7a94b18cb596826be4bfd2c4f5c9926326dd9a61bfc4fffc58beaefdacfafbf5f7fc74ff7503e7e39ce73f4ea17cea1fcea1fd51fe09bf9a6739fa750be750fe750fe926be699fbd547e7f1d2a97ceb3ffcecfceb3fd2a67d51fa99ff279f513fa513ea27da6fb0df4ffeb17dc6fabbf71bebefdc6fafff4ffed8fd40fa81f575def7aa1fd42fab9f533e4cff2a3ffbd50fe4c7ec4bff2a3fd5cff549ff552faa5f767ea5fc95fab1f617ec37d3ffac5f647eaefd7ffafff4ffed8fd40fa81f3f3ef83e0fac496fd1f4cbd43fc1f07d2347d32fd79d9fbd3effa8fa279f7f6908285f533f485147fc38aafd86fa7ff58beaefdacfaabf5f7e9ffdb1fa79f503e9e7d7ffa16d6ce736cdaa47e8f865b6523eb57e0d9b66dbd1f0cb6ea27c95fb66a27e9e8291f513fd9ce93828ff9a85f8f38b0fd86fa7ff58beaefdacfae1f5f7eb87ddcfa79f503ea47d3ffa39842149fa2cf4295f43949fa328b2094fbd0ea390eba147fbd3cfa149fbb69f7d5cfbb8852ff624be48fc8dff9c87293f4297f52bef52be437deac7dd7527eaa7dd756fea77d9cfa9bf88bebe7dcbfadbf56fe167d516e9ba6364c65adc8253e831893f9bad80beb50fe8e2d43fa33931b2b5a16a4fd1936490f919f338c833daf3397753bf75fbf74ffeeafd90fae5f883ebdfd45fe540fa1094a6c950fe94b12c4f6c497d694f52a1fd2963189ead0954be9ec942fa543fbada23fe44fd2c4f5c99254afc9d665b4bcff4b17f4a7fdfefabff653ecaff8a2fd6cfa81f441084e198421306615856a0fd448fc530e0270921f084260cc2b0ac4114c380a89f09c26513ea5fc2a27ceb3fc2b513fa0ad44fab1f12a3f507e47fc2630822513e1c0bc1513e2513fe6efe1c1967f89ea0fde2513ef563e1547ebb283fa8551fb41f53becf7d3ffb41f583ed07dcdfb41f23be157d45fbb2c6374ca3fcc65cd3efc08dfa147f9942f9ba6233e632c8bfa20851fe650be652fe6ead58fa89f22be8573fe227e9f7cc852fe650bfef79bbf9967fa7df4f3eb54beb67d4efb3df4ffeb67d60f911f21fe14fd45faa1b5ad6d5b56a57e8437df95d96b6adab7adf9590bf6adaa1fd6a1fde9f7d7650fea27dbbfad4afa89f7ab1f5a85f7b5fa6dd8afa77f713e9ffd8afa9ff783ed0fd8afb9bf0a3ea2fd92fb31f4b96b299fb27bfb6eca67edce72dab909f20fea97f96da93f4f7ea67c80fa7bfd2a9fe2eff6ffeabfd62faaff57feabfd95fab5f53fef57d46f9c2fd3a87f39ce739d89b2d2759fe7e9d42f9fab4f3e7e9d4cf9ce76287fe2f8b3903f3b12e4a52f92f2c51febcfd47fa9ff51fefa7dd4fabff533ecaff8fe7d49fa81f421ce739fa750be750fe750fea8ff0427cd339cfd3a85f3a87f3a87f49cd33f7a93f8e954be759ffe767e759fe9533ea8fd4cff93cfa89fd289f513ed37d79fafdf58bee37d5ffb8df653ee37d9dfa9ff64feec7d40faa6ef7bd50fea17d5cfa99f20ff951ffdea87f20bf6207f951feae7faa4ffaa97d52fbb3f52feac7d58fb0bf5e7ebf7d62fb23f57fecefd9dfa9ff64feec7d40f9f9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 96 := (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 96
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 17 0x19ca97fceb3bca8ff17bfacdef7cab1f52fea4fd49fdf22d7c58f8a9f523f751ffbd2bdf17fe237c3ff873f0cfe177c27f845f06feaf7c13f9c2fd3f4e7e9ce73a52830bdf38bbf3f5906fd36365363f7a73f5293254bf9ce9498c2bfc53f9d075b32267f22e7f222ff21c7c2df84df087e0d7c11f809f3d13d4d9294a64962506ca7a9b493dfa7ace27a94a97f9692c4a2d66198959bb2147f24196bd097fd0b7fd089f527e197c2cf84bfd033fb821f3838c6c9ac632cc8320ddc8b5f374d63196642106eb548f9baee1acb32108cd856f89ff6a0ca1fdcbb895fb87dfb8b3f5b3e1bfc2bf849f07fe0bfee077cf1ca58c625850bf2e62d2b5622c7f02bff12c285f9731695a72547f2547eb3fe4ae7d51fd951faa5f513e2b7f0a17d42fcf13523f84f7f3d574b87c49f887f0f7e1b7c31fae1f0abeb87c1dfae1f157e06fc02fa94a1fd43fa85f50bea17d43fa99fe279fd0a9f50be29fd42fa87f533e297d47f8a3f59fea1fd52f8a1f52fe27fd3cfa85f523ea47d71f891f10be1e7c35f861f5c7e14fc4ef89bf033e00fd29617e267d71faa9f5dfebbfd5ef897f57beaa7e34fc67f84ff09fe03f895f80feaa7c49f891f85bed47e16fabdf617f027e37fc09f5c7ed47da8f88ff4efec37d4efaf3f63bed5fd8ffb35f4efe9dfdd1fa81f5279593f9553f9ca8ffceb5bb88dfbaa9fcac9fcac9fc88bf51feb8ff2aa7f4bbff4ba7eeaf7f4227d47fe75abdeec2ff2b27c43f885f52ffb52ff7553f95ebe9e7d48fa79f107ea3fd74fa79f103fa5abeaf7d3bfb3df5fbec4fda1fb31f65fe05fd45fb16b27d64faf5f593eba7d74fab5f5abe1ffd54faa9f5ebeb27d74fae9f5abe1f7d54faa9f0f7e1e7d99fab5f667eaf7d85fb75f607e1dfd81f875f5dfee8fd86fa7ff58beaefdacfafbf5f7e9ffdb1fa81f503ea4f39cac9fcaa9f51ff9d2b1f56fea4fc39fdd54fe57afe564fe438fa8ffce958fdd49fdd54fe57afa8ff5c7f9617fa5dfec97db9fdd5afad9f0dfe1b7c35fb4df56fed37eec2ff2ccfd8afb4ff62be1a7d47fb73f56feaf7f4c8fe03fa9df67be9ffe28fb43f737ecbfc0afa8bf6cd64fac9f5ebeb27d74fae9f56beb57c33faa9f553ebd7d64fae9f5d3eb57c32faa9f553e18fc30fb33f56beccfd5efb0bf6ebec0fc2ffb03f5dfebbfdd1faf3f5fbeb17dd4fabff653ecafd4ffb27f763ea07d49d1fea3fd4bfa97f52febd7d47fac9f563ea47d55fa79f0bbea4fd54fa8ff593ea5fc2dfa97f5ebea3fd64fab1f523ea4fc2cfa93f553ea3fd64fb4df667ea3fd99fb25f69feb67c2bfa93f617ed37d99fae1f5c7e157c29fa97f607eaafd5afa97f6ebeb0fd70fa93f5c7eb87d5afae3f0a3ea4fd71faabf57bf0bfd8efb13f577f147dd4f839f053e04fd53fc64b27d64faf5f5ebeba7d74fab5f5abe13fd54fac9f5ebe137d74fae9f5abe12fd54fac9f6e7edcfd91f849f617eccfdbafb03f57bec0fc23faeff56bee8fdabfb43f6b3ed0fd5ffac1f59be047d96fb13f503ea4f5a563eac7d48fe948fae9fd2d5f55bfb08be9e7d54fe96afab1f087ea47f4a47d74fe954fa79fd279f553fa083ed3fd92fb4ff6e7fa617ec57c1ffa79f617ec97c1efae1f077eac7d81faadf5c3e9e7d77fae1f607e9e7d5efa91f56be9e7d77fa91f56bf027d8ffb31f5f7ee6fd94f839f583e03fd88fbbbb27d64faf5f5ebeba7d64fab5f5abe0dfd54fad5f5ebe0d7d74fac9f5abe0cfd54f831f6e7eccfd91f82ff617e0b7d5afb03f57be0afd81fabdf56bee8fd9afb2ff5f7ecbfd95f829f59be037d78fb31f503ea4ef7527f74f3f7ddf6af7eeaa7d5ef827fdabdf6a3e097eeaa7d49f823f4f3f7def6b57ee087f6aa7ee07fd8afad9f56feadff6c8fee077f6c2feec2fc0df819f587fb57bea4fd81fed5efa93f607eab7d5afa79f56bfb5dfeab7d5afb51f4efe05fd3ff815f53fe04fc08f80ff01bedd6c9f593ebd7d7afae9f593eb57d6afabdf017eaa7d7af809f5d3eb27d6afad5f553e01fdb9fb33f647ec8fd85fb0bf00be00fd81fabdf607ebbfd5afba3f4efea2fdb1fa8bf64fea9fd96fb11f5e3e007d40fa93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 17 := (wideChunkSafe sound2 g1_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 17
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x2c9f593ebd7d7afae9f593eb57d6afabdf553e087d7af81ff5d3eb27d6afad5f553e077db9fb33f647ec8fd85f81bf033e05fd81fabdf607ebbfd5afba3f02be04fc08f80ff01be02fc04f807f00be00fc00fa93 = true := by decide +kernel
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
end BudgetB10U3
open SixInputPrefix MorningSuffix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checkedFloor (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (sampleTarget i)
  obtain ⟨b,u,hbu,run⟩ := initial fan rep
  have binary : 10 ≤ b := by
    by_contra! small
    have chk : Matrix.binateClique (rootState 9 u).words [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] (rootState 9 u).bin = true := by
      change Matrix.binateClique roots [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] 9 = true
      decide +kernel
    exact Matrix.binateClique_sound chk ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  have drop := checked_chain_bound (r := 0) (xs := [32,48,49,57,61,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [32,48,49,57,61,63] := by decide
  have inv : 2 ≤ u := by
    by_contra! small
    have choices : u = 0 ∨ u = 1 := by omega
    rcases choices with h|h <;> subst u <;> norm_num at drop <;> omega
  by_contra! low
  have possibilities : u = 2 ∨ u = 3 := by omega
  rcases possibilities with h0 | h1
  · apply BudgetB11U2.sound0 0 (rootState 11 2) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
  · apply BudgetB10U3.sound0 0 (rootState 10 3) (by decide +kernel)
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [16, 18]⟩], 19⟩
end PEqualNP.Outside.V_meta_128108__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_128108__k14 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_128108__k14.witness, by simp [PEqualNP.Outside.V_meta_128108__k14.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_128108__k14.checkedFloor
