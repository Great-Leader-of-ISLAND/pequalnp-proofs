import PEqualNP.Defs
/- Structural framework from L3G5, merged upstream PR 142882. -/
namespace PEqualNP.Outside.V_meta_129472__k13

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
def target : Nat := 2517080075593086192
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
def shortCode (s : Nat) : Nat := if s % 16 = 15 then (s >>> 4) % 1024 else 425 + s % 16
def shortTail (s : Nat) : Nat := if s % 16 = 15 then s >>> 14 else s >>> 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 425 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-425]?.getD 0) && wideEdges book next width ts tail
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
def book : Codebook := ⟨[],#[0xb,0x7,0x13,0x43,0x83,0x103,0xf,0x203,0x23,0x1b,0x143,0x3492088,0x1f75c30,0x283,0xf35c30,0x10b,0x4b,0xb28010,0x2b,0x17,0x1c30828,0xf31c50,0x935c10,0xb28288,0x1f75c10,0x53,0x1e38f14,0xf35c50,0x8b,0xf35c10,0x403,0x19,0x20b,0x3edb410,0x2f,0x3acb084,0x93,0x107,0xf34984,0x113,0x213,0x243,0xa3,0xf14184,0x123,0x33,0x5b,0x31,0x87,0x47,0x27,0x4f,0x99,0x15,0x10f,0x3492084,0x29,0x207,0x49,0x153,0x91,0x11b,0x25,0x2f9f410,0x8f,0x14b,0x1edb490,0x1f75c50,0x2babac8,0x3edb490,0xb29ac8,0x3ed9c10,0xab,0x131,0x223,0x1c53490,0x85,0x95,0x125,0xb14184,0x129,0x21b,0x51,0x9b,0x117,0x12b,0x1a28b84,0xf17490,0x1d,0xb3,0x1975c10,0x2f97490,0xf97490,0x1a28b14,0x57,0xd1,0x1e38f34,0x1edb410,0x2f97410,0x28b,0xaf,0x249,0xb29a50,0x1b75c30,0x1c30888,0x1f55c30,0x147,0x183,0x24b,0x251,0x115c10,0xf15c50,0x1c32088,0x1ed9c10,0x1ed9c30,0x39,0x61,0x119,0x229,0x2a3,0xb35c30,0xb35c50,0xf35c14,0x1acb084,0x59,0x63,0x69,0xb28184,0xf34928,0x1b75c10,0x1e75c30,0x1f55c10,0x35,0x45,0xc5,0xb35c10,0x2fdb410,0x3aaab84,0x3adb410,0x1f,0x89,0x127,0x12f,0x1a1,0x225,0x22b,0x253,0x293,0xb28810,0xf15c10,0x3acb410,0x3b,0x71,0x79,0x115,0x14f,0x191,0x231,0x245,0xb34984,0xf75c10,0xf75c30,0xf75c50,0x1c10028,0x1e75c10,0x2f35c10,0xb1,0xb9,0xcf,0x121,0x133,0x139,0x928010,0x9a6888,0xb28210,0xf15c30,0x1c32084,0x1e75c50,0x1ecb084,0x1f57410,0x2f9cf14,0x3aaa884,0x3ad9c10,0x55,0x75,0x9f,0xa7,0xbb,0xc7,0xc9,0xcb,0x105,0x111,0x11d,0x135,0x157,0x15b,0x185,0x928288,0xb15c50,0xb18288,0xb28188,0xf17450,0xf35c18,0xf9f410,0xfdb410,0x1155c10,0x1b55c30,0x1c10088,0x1e38f1c,0x1ec9c30,0x1ecb490,0x1f55c50,0x1f75c18,0x2b8f084,0x2b9f410,0x2bdb410,0x2f95c10,0x2f9dc10,0x2fd9c10,0x38cb084,0x3aa8f14,0x3aaa888,0x3acb010,0x3eb8f14,0x3f75c10,0x3ff7cb0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0x555500555555,0x555500ff55ff,0x555555555555,0x55555500555555,0x55ffff0055ffff,0xcc55dd00ff55ff,0xff55ff00ff55ff,0xffffff00ffffff,0x1111000011110000,0x1111111100000000,0x1111111111001100,0x1111111111111111,0x1111111111331133,0x1111111111551155,0x1111111111ff11ff,0x111111111f1f1f1f,0x1111111133333333,0x1111111155555555,0x1111333311113333,0x1111555511115555,0x1111ffff1111ffff,0x1155115511551155,0x11ff11ff11ff11ff,0x1313131313131313,0x2222222222222222,0x22aa22aa22aa22aa,0x22ee22ee22ee22ee,0x3030303030f030f0,0x30f030f030f030f0,0x3232323232323232,0x3333000033330000,0x3333222233332222,0x3333333300000000,0x3333333322222222,0x3333333330303030,0x3333333333003300,0x3333333333333333,0x3333333333ff33ff,0x333333333f3f3f3f,0x3333333377777777,0x3333337733333377,0x333333ff333333ff,0x3333777733007700,0x3333777733337777,0x3333ffff3333ffff,0x333f333f333f333f,0x3377337733773377,0x33ff22aa33ff22aa,0x33ff33ff00000000,0x33ff33ff33ff33ff,0x33ff77ff33ff77ff,0x8800880088008800,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaa22aa22aa00aa00,0xaa22aa22aa22aa22,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xaaaaaaaaaa00aa00,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbbbbbbbb,0xbbffbbffaaaaaaaa,0xcc008800cc008800,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000,0xcccc888800000000,0xcccc8888cccc8888,0xcccccc00cccccc00,0xcccccc88cccccc88,0xcccccccc00000000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xcccccccccc00cc00,0xcccccccccc88cc88,0xccccccccccc0ccc0,0xdd11dd11dd11dd11,0xecececececececec,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeecccceeeecccc,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeee00ee00,0xeeeeeeeeeeaaeeaa,0xeeeeeeeeeecceecc,0xeeeeeeeeeeeeeeee,0xf0f0f0f000000000,0xfafafafaaaaaaaaa,0xfafafafaf0f0f0f0,0xfafafafafafafafa,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfefefefef0f0f0f0,0xff000000ff000000,0xff00aa00ff00aa00,0xff00ff0000000000,0xff11ff11ff00ff00,0xff11ff11ff11ff11,0xff22ff22ff22ff22,0xff33aa22ff00aa00,0xff33aa22ff33aa22,0xff33ff33ff00ff00,0xff33ff33ff33ff33,0xffa0ffa0ffa0ffa0,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffccffcc00000000,0xffccffccff00ff00,0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff0aaa0fff0aaa0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ff000000,0xffff8888ffff8888,0xffffaa00ffffaa00,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaaff00aa00,0xffffaaaaffaaaaaa,0xffffaaaaffffaa00,0xffffaaaaffffaaaa,0xfffffafaf0f0f0f0,0xffffff00ff00ff00,0xffffff00ffffff00,0xffffffaaff00ff00,0xffffffaaffffffaa,0xffffffff11111111,0xffffffff33333333,0xffffffffaa00aa00,0xffffffffaaaaaaaa,0xffffffffcc00cc00,0xffffffffcccccccc,0xffffffffee00ee00,0xffffffffeeeeeeee,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffaaffaa,0xfffffffffff0fff0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xfe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 26 16 #[0x8cfe44fe3afe89fe89be7ffe41fe7bfe37fe78fe65fe36fe61fe35fe5dfe25fd,0x80fe69fe98fe5efe97fe49fe94fe3bfe92fe67fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 169 24 #[0x8925fd8925bd001ffd7f25fd4125fd3725fd7825fd7025fd6525f53625fd6125fd3525fd5d25fd5d25f52519fd3e25fd,0x5d35f65d0cfd000cfd8025fd6925fd9825fd5e25fd9725fd4925fd9425fd3b25fd9225fd2521fd9025fd8c25fd3a25fd,0x5d49fe945dfe925dfe8c5dfe0053fe895dfa895dbe895dba7f5dfe5d51fe007cfe5d41fe5d41f65d37fa785dfe5d35fa,0x9835fe9435fe8935be8235be0082be7f35fe7835fe0034fe805dfe695dfe985dfe5e5dfe975dfe5d56fe0056fe965dfe,0x4137fe0075fe0099fe0072fe8978be7842fe0042fe7841fe7841de8965be7f65ee4136fe0071fe0050fe6141fe8035fe,0x8941fe8941be6241ee0062ee5241fe0052fe4132fd0032fd0079fe897bbe7b41f69837fe4937fe9437fe0091fe0083be,0x897fbe0043fe8041fe9841fe9841de5e41fe9741fe4941f69441fe9341fe0093fe93417e00937e413bfe9241fe413afe,0x46fe8967be8c89be8944be8984be8969be9889be895ebe9789be8949be9489be9289be8968be8e89be8946be009afe,0x58fe924afe97927e9249fe8067be0073fe0008fd0047fe0054fe0054fa002dfd0074fe0055fe8980be9889fe8949fe,0x983cfe983cfa9869de007efe005ffe004bfe98977e007afe6349ee0063ee5749fe0057fe98947e983b7e0077fe0060ee,0x8bfe0085fe0076fe9881be0081be984cfe984cf6004cfe004cf6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 369 32 #[0x895d25f1895d25b5895d25b17f5d25f55d5125f55d3725f1785d25f5705d25f5982519fd002119fd892519b9007019fd006c25fd006c25dd005d25f55d3e25f1,0x5d4925f5945d25f5895d25b95d4125f55d3525f1805d25f5695d25f5985d25f55e5d25f5975d25f55d5625f5965d25f5925d25f55d2521f5905d25f58c5d25f5,0x9125fd008325bd009925fd897825bd784125dd987025dd897025bd003925f9787025dd896525b57f6525e5007125fd005025f500001efd008225bd985d25fd,0x948925bd928925bd892521bd908925bd896825bd8e8925bd008920bd00891fbd897f25bd984125dd009325fd0093257d894125bd006225ed005225fd983725fd,0x9792257d9825217d006f25fd006f25dd003d25fd007425fd005525f5898025bd988925fd8c8925bd898425bd896925bd988925bd895e25bd978925bd894925bd,0x983c25fd983c25f9009824fd000024fd007e25fd005f25fd000023fd9897257d006325ed9894257d983b257d007725fd006025ed005825f5009222fd000022fd,0x8f0cfd008c0cfd00890cf900890cbd00890cb9000009fd007f0cfd00410cfd00780cfd006b0cfd008b25fd008525fd988125bd008125bd984c25f5004c25f5,0x825dba985d0cfd00560cfd00960cfd895d0cb900510cfd5d410cf500800cfd00690cfd00980cfd005e0cfd00970cfd00490cfd00940cfd00920cfd000c0afd,0x965d41f6935d41f6935d4176925d41f6895d41b6895d41b2625d41e65d4132f5005d32f5985d37fa00835dba5d4137f200995dfe89785dba005d42f6785d41d6,0x895d51ba005d41f6005d17fd985d41de945d41f600935dfe00935d7e895d41ba00625dee005d32fd805d41f6985d41f6985d41d65e5d41f6975d41f65d5641f6,0x89695dba98895dba895e5dba97895dba895d56ba96895dba895d49ba94895dba89685dba8e895dba008954ba897f5dba005d43f6985d51de005651fe00955dfe,0x59fe005d4bf698975d7e985d567e00665dee00635dee98945d7e005d47f6000015fd89805dba98895dfa8c895dba98895dbe008956be92895dba89845dba,0x897f65ae003632fd007141de005041f6000018fd006132fd008b5dfe00855dfa98815dbe00815dbe00985afe00005afe985d4cf6005d4cf6985d3cfa007e5dfe,0x984137de003732fd00004df6000005fd009989be007841de00782ffd008942be00002ffd007832fd009941de9378415e8978419e786241ce784132dd007832dd,0x9832dd005e32fd009732fd009432fd003b32fd009232fd003231fd0032317d003a32fd008932fd008932bd00321ded00321afd008979be897b41b6004c37f6,0x896241ae008962ae985241de895241ba004116fd008952ba000016fd984132dd009332fd0093327d894132bd006232ed00411ded005232fd008032fd009832fd,0x988941de898441be988941be9889419e895e41be978941be894941b6948941be938941be009389be9389413e0093893e928941be8968419e008940be986241ce,0x98413cda007e41de9897415e005741f69894415e009841de00004cf69893415e00934c7698413b5e007741de006041ee005841f6007441de005541f6898041be,0x8948be988946be008945be00892cbd00004ef6009a89be00007dbe008943be00002efd008b41de008541fe008141be9881419e0081419e984c41d698413cde,0x98893cba9889843e9889699e00897ebe00894bbe9897893e8984493e00897abe896349ae008963ae895749ba008957ba9894893e008468be9889689e008907bd,0x2afd000014fd005414f9000013fd008b89be00894cf600002cfd008947be008d89be008a89ae009886be000086be98894cbe98894cb600894cbe00894cb6,0x985cfe004c3cf298883cba985c3cfa000027fd006357ee004912fd000012fd0098606e0098587e000011fd009228fd008567be008073be000004fd008008bd,0x9887be000087be00814cbe00985bfe009826fd00814cb6985b4cf6984c26f5000064ee00005bfe000026fd00644ce6005b4cf6004c26f5004c3cf6009888be,0x3fd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 425 40 #[0x895d5125b1985d3725f100835d25b100995d25f589785d25b198705d25d589705d25b1009821197d00006f19fd00006f19dd98892519b900892119b900987019dd00897019b900985d25f500895d25b1,0x92895d25b189845d25b189695d25b198895d25b1895e5d25b197895d25b1895d5625b196895d25b1895d2521b190895d25b189685d25b18e895d25b1897f5d25b1985d5125d500565125f500955d25f5,0x985d3c25f100985d24f500005d24f5007e5d25f598975d2575985d56257500665d25e500005d22f5985d252175006f5d25f5006f5d25d5005d3d25f189805d25b198895d25f18c895d25b198895d25b5,0x98945d257598895d25b9895d4925b194895d25b1985d4125d500935d25f500935d2575895d4125b100625d25e500825d25b1008b5d25f500855d25f198815d25b500815d25b500985a25f500005a25f5,0x896f259d00846825bd988968259d00988920bd00006820bd00007d25bd988941259d00938925bd009389253d00896225ad00895225b900998925bd988970259d00006e25bd897f6525a500635d25e5,0x8a8925ad00988625bd00008625bd98894c25b500894c25b598893c25b900988924bd00008924bd988984253d00897e25bd989789253d00896325ad989489253d00008922bd988925213d00896f25bd,0x8725bd00814c25b500985b25f500006425e500005b25f500988825bd00985c25f598883c25b9985c3c25f100004c24f5000098237d009860256d0098582575006f3825d9008b8925bd008d8925bd,0x8f890cb90089680cb9008e890cb900008909b900897f0cb90098410cdd0000930cfd0000930c7d0089410cb90000620ced0000004ffd0000990cfd0089780cb900986b0cdd00896b0cb900988725bd,0x6a0cfd00006a0cdd00988f0c7d0089800cb90098890cf9008c890cb90098890cbd0092890cb90089840cb90089690cb90098890cb900895e0cb90097890cb90089490cb90094890cb900890c0ab9,0x56410cf5895d410cb100005d4ff500008b0cfd0000850cf90098810cbd0000810cbd00984c0cf500004c0cf500983c0cf90000980bfd0000000bfd00007e0cfd0098970c7d0000630ced0098940c7d,0x5d1bf5985d4137d2005d3732f10099895dba00005d2ff500995d41d600785d32d50098560c7d0000660ced98895d0cb90089560cb90096890cb90098510cdd0000950cfd0089510cb9985d410cd5,0x625d32e5005d411de50000411bf500805d32f500985d32f500985d32d5005e5d32f500975d32f5005d5632f500965d32f500925d32f5005d3231f5005d32317500895d32b500895d32b1005d321de5,0x98975d4156985d56415600665d41e600985d41d698935d415698895d419692895d41b298895d4192895e5d41b297895d41b2895d5641b296895d41b298625d41c6985d4132d500935d32f500935d3275,0x98895d419a0093895dba0093895d3a0089625daa00985d32dd00945d32f500895d32b90000001bfd008b5d41d600855d41f200815d41b698815d419600815d419600985a41d6985d413cd2007e5d41d6,0x89635daa9894895d3a0084685dba9889685d9a00895d07b900008914b900007d5dba00005d2ef5009856515e98895d519a00895651ba0095895dba00005d32f500985d17dd00005617fd00895d17b9,0x5d2af5008b895dba008d895dba008a895daa0098865dba0000865dba0098895aba0000895aba98895d4cb200895d4cb29889845d3a00897e5dba00008959ba9897895d3a98895d563a0089665daa,0x8978329d0078321dcd00007132dd00005032f50098875dba0000875dba0000815abe0000980ffd0000000ffd00815d4cb600985d26f500005d26f50098885dba00000010fd00005d27f50098665d6e,0x98321dcd0000311d6d0089321dad0098321add0000311a7d0089321ab900983732dd0000894db600007832dd0000892fbd009989419e009378325d00786232cd0078411dcd00009932dd007832315d,0x3f32317d00007432dd00005532f500898032bd00988932dd00898432bd00988932bd009889329d00895e32bd00978932bd00948932bd00928932bd00893231bd008932313d008968329d00008930bd,0x8132bd009881329d000081329d00984c32d500983c32dd00983c32d900007e32dd009897325d009894325d00983b325d00007732dd00006032ed00005832f500009832dd00003f32fd009832315d,0x984116dd00894116b900008916b9008141329d009893325d988941329d00938932bd009389323d00986232cd00896232ad0098411dcd0089411dad00985232dd00895232b900008b32dd00008532fd,0x86419e98894c41969889413c9a00897e419e989789411e009889419e0000894cb6989389411e0093894c36008468419e008941079d00008933bd008162418e988962418e008152419e988952419a,0x8741be009887419e000087419e00814c419600985b41d6009888419e00985c41d69888413c9a985c413cd2009381411e009860414e0098584156008b89419e008d89419e00008641be009886419e,0x894c3cb20098895cba0089844c3600008927bd00896357aa00894912b900008912b90089684c96009884681e00008407bd009889079d00008929bd0098892cbd0000894eb60000892ebd00004103fd,0x5409b90000892abd00009802bd00000002bd0000864cbe0098895bba00988926bd0000864cb698895b4cb298894c26b500008964ae0000895bba00008926bd0089644ca600895b4cb200894c26b5,0x814c26b500985b26f50000000efd00004c0ef500006426e500004c1ce500005b26f50000884cb60000980dfd00884c3cb20098885cba00983c0df900006312ed000098117d00006703bd00008004bd,0x9801bd00000001bd0000874cbe0000815bbe0000980efd00008126bd0000874cb600815b4cb600984c0ef5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 251 48 #[0x84685d25b19889685d259100007d5d25b100985651255598895d5125910089565125b10095895d25b10099895d25b19889705d259100006e5d25b10098892119390000896f19b90000896f19990098897019990000006e19b90098895d25b1,0x8a895d25a10098865d25b10000865d25b10098895a25b10000895a25b10098895d24b10000895d24b19889845d253100897e5d25b19897895d253198895d5625310089665d25a10000895d22b198895d25213100896f5d25b100896f5d2591,0x6f6d259d00009868209d0089635d25a19894895d253198895d4125910093895d25b10093895d25310089625d25a10098875d25b10000875d25b10000815a25b50098885d25b10000005a24f50098665d2565008b895d25b1008d895d25b1,0x89620ca9000000984fdd000000894fb9000099890cb90098896b0c990000874c25b50000815b25b50098885c25b10000005b24f50000864c25b50098895b25b10000896425a50000895b25b10098895c25b10000894c24b50000006d25bd,0x894c0cb1000098890bb9000000890bb9009889840c390000897e0cb9009897890c39000089630ca9009894890c390000896a0cb90000896a0c9900988f890c39000084680cb9009889680c99009889410c99000093890cb9000093890c39,0x66410ce598895d410c91008956410cb10000985d4fd50000895d4fb1000098870cb9000000870cb90000814c0cb5000098880cb90000004c0bf500008b890cb900008d890cb900008a890ca9000098860cb9000000860cb90098894c0cb1,0x895e5d32b10097895d32b100895d5632b10096895d32b100985d321dc500005d311d650000985d1bd50000895d1bb100985d3732d10000995d32d5000098660c6d009889560c39000089660ca9009889510c99000095890cb9009856410c55,0x815d32b50098815d32950000815d32950000985a32d500985d3c32d100007e5d32d50098975d325500985d5632550000665d32e50000985d32d500005d3f32f100985d323155005d3f3231710098895d32950092895d32b10098895d3291,0x815a41960098665d41460093815d41160000865d419200897e5d41929897895d411298895d5641120089665d41a20081625d418600815d4132950098935d32550098625d32c500985d411dc5000098411bd500008b5d32d50000855d32f1,0x98890fb9000000890fb90000865d4cb20098895d26b10000895d26b10000008910b9009889665d2a0000845d07b90098895d079900009856175d0098895d17990000895617b90098895d3299000000981bdd000000891bb90000875d4192,0x9889329d00988932311d00008468329d009889321d8d000089311d2d009889321a99000089311a3900009989329d0000985d01b90000005d01b9000000810fbd0000875d4cb20000815d26b50000985d02b90000005d02b9000000865aba,0x985b32d500009888329d0000985c32d50098883c329900985c3c32d100009860324d00009858325500008b89329d00008d89329d0000008632bd00009886329d00000086329d0098894c32950098893c32990000897e329d00989789321d,0x8752419a00008141169d00988941169900008741329d00009381321d00008641329d00989389321d00008162328d00988962328d009889411d8d00008152329d0098895232990000008732bd00009887329d00000087329d0000814c3295,0x9884071d000000892bbd0000004101bd00009841019d00000041019d0000874c41960000815b419600009387411e0000004102bd00009841029d00000041029d0000864c419600009386411e00008441079d00008762418e00008662418e,0x98890eb90000008626bd0000004c02b50000865b4cb20098894c0eb10000864c26b50098895b26b1000000890eb90000894c0eb10000896426a50000894c1ca50000895b26b1000098890db90000896312a9000084684c160000894c0795,0x4c01bd000000875bba000000810ebd0000008726bd0000004c01b50000875b4cb20000814c0eb50000874c26b50000815b26b5000098880db90000004c02bd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 74 48 #[0x98895d4f910000874c0cb10000864c0cb10000894c0bb1000098894f990000875b25b10000895b24b10000002506bc00006f25069c0000865a25b10000895a24b19889665d252100006d5d25b1006f6d5d25910000006d19b900006f6d1999,0x93815d32150081625d3285000081411b950000875d32910000815a32950098665d32450000865d329100897e5d32919897895d321198895d5632110089665d32a10098895d1b91009889660c29009866410c45988956410c11008966410ca1,0x874c32950000815b32950000003202bc00009832029c0000864c329500008632311d00005d4c01b10000875d26b10000005a02b9000000860fb900005d4c02b10000865d26b1000098891b9900005d41019100005d4102919889665d4102,0x9341011d00004c41029500009341021d00006241018d00006241028d00005241019900008741169900004132019c00009387321d00004132029c00009386321d00008762328d00008662328d0000875232990000003201bc00009832019c,0x5b01b9000000870eb900005b4c01b10000874c0eb10000875b26b100005b4c02b10000864c0eb10000865b26b10000844c071500004c410195]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 13 48 #[0x9332011c00009332021c00006232018c00006232028c00005232019800004c32019400004c3202949889665d3201988966410c0100005d2506b0006f5d2506900000001906b800006f190698]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ i t, at8 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 8 0xec780d001c005001001001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_8 : wideChunk book at7 at8 0 8 5 0xec780dec780dec780dec780d001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 13 := (appendSafe (wideChunkSafe sound8 g7_0) (wideChunkSafe sound8 g7_8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 13
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0xbc00f02800200302023f00d00bc07fc02f804 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 8 0x4402800800800800800800fe00f814 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_16 : wideChunk book at6 at7 0 16 8 0x88980d80be03ef900b80188013c0b440278149e01e7807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_24 : wideChunk book at6 at7 0 24 8 0x391e03791eef781bef7bbde207e2002ef781f80180be604e2002ef781f801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_32 : wideChunk book at6 at7 0 32 8 0xec780def780d001001801ec7bb1f0ef829ec7bb1f0ef829f389edff809e02f83d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_40 : wideChunk book at6 at7 0 40 8 0x2723c07f03d723c07f63c06ef763c0ac2037814001001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_48 : wideChunk book at6 at7 0 48 8 0xe47819e06efc09f877c12723c0bf037c8f02bc0dce47813e07a04780fec780dfeec7815 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_56 : wideChunk book at6 at7 0 56 8 0x3b1e06781bde01fb1e05f81bec7815e06fb1e04f81b8f0100039e057c3be047832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_64 : wideChunk book at6 at7 0 64 8 0x763c06f7bc06800800800800c44003bb1e03f81b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_72 : wideChunk book at6 at7 0 72 2 0xec780def780d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 74 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8)) (appendSafe (wideChunkSafe sound7 g6_16) (wideChunkSafe sound7 g6_24))) (appendSafe (appendSafe (wideChunkSafe sound7 g6_32) (wideChunkSafe sound7 g6_40)) (appendSafe (wideChunkSafe sound7 g6_48) (wideChunkSafe sound7 g6_56)))) (appendSafe (wideChunkSafe sound7 g6_64) (wideChunkSafe sound7 g6_72)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 74
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x610406c1888802e003f8763c0bc001e4ec7c44440388840190a22200bc2400c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0xe003431017111004210101d000b400b2003c2400c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x880111022805310013c0c4009e70631031100ea31110056007f1801d060178c5c4402e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x2090911101fdf002e0c6020620126f017c0ae282889007a005f025118188880439a00a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 8 0x84801906301111009282203612006405f1102f88809e2072200440c00c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : wideChunk book at5 at6 0 40 8 0x2c002f003c07f065040407c08c41440208201c006003882888806e20a22122023 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_48 : wideChunk book at5 at6 0 48 8 0x813e204e44030f1f82384027c0b444444500ee82889006a120064480409f40476001f803e047832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_56 : wideChunk book at5 at6 0 56 8 0x111011111011c405f814bf08440440448069090ef781a880477bc0f488040af404702bc409c2400c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_64 : wideChunk book at5 at6 0 64 8 0xef7a4581988783e02e2201744423e05b80015a006805f811800e22022201b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_72 : wideChunk book at5 at6 0 72 8 0x8100888807e00cf77bc1044403bde171100cb4401509603222219f035110091100822007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_80 : wideChunk book at5 at6 0 80 8 0x84877bc0d40cf2102f080ef781a84077bc0d4202042203fbf0ef781a888077bc2e220196f819eef7824 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_88 : wideChunk book at5 at6 0 88 8 0x25e008781b8fd05e07f8258fa0021e07ffc047f8a420a0a23b5e88811a00ef877bc1244403bde171100ca07790817 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_96 : wideChunk book at5 at6 0 96 8 0x45c8f0271723c09e609f825e209b3047c13f045009f9c1c0021f0110112277bc0a40071023e097822 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_104 : wideChunk book at5 at6 0 104 8 0x18f0131805fc0bdbd015f03778fc07c77bc08c03e0086008a0a780fa78a420a0c0a031 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_112 : wideChunk book at5 at6 0 112 8 0x6bc15f80371723c09c00f63d000ae201ae478813e478c015e478833e2e478a0202fe0b7bb1e8ef7829eef7899 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_120 : wideChunk book at5 at6 0 120 8 0x2e478813df88b91e07e22c0220e780c99eec784bdf88b91e07e2e478138831e04e2280bf81b82de0d781d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_128 : wideChunk book at5 at6 0 128 8 0x1723df8f7b7e03fb07be06f0b3ff2763c1ef2077c5d8f09bff10723c0ffbc1c8f77bc14c0ef7814ef83bdeef7882d8b91e04e0807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_136 : wideChunk book at5 at6 0 136 8 0x2e7fbdbedd7d837ee1f84b83e7bf6fbdbaf04bc1af70fc2f5c8f7afdeff6ebec1ff7ffc2cc5c8f723c272f0087c1bff0b763c19f0f7703dc4fe6ffec18f08311e71bdc4f71be19f05fc29c20fe713dbff047dcff05bc2cc1f007b89fcdff821e0af854 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_144 : wideChunk book at5 at6 0 144 8 0x100c05c4004c402c00c51023f037008fc09c7e290828229080da2e47b91e0e078045e10bf85bb1e0e787b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_152 : wideChunk book at5 at6 0 152 8 0x26f4877bc106088090807ae7f84bfcdff81be12784b93d200944462111010c0105005a020fe713f9bff04fc04f0a58006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_160 : wideChunk book at5 at6 0 160 8 0x1029f4763c11e84ec78045e260ca5807ba9e14ff37fe077851e12e14788139fc25f4763c15684ec78043e260cb91ee7f84ffcdff84de037857 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_168 : wideChunk book at5 at6 0 168 8 0x12723c09d5e8ec7a020888098ef781180100f8198e47811802003ee4780f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_176 : wideChunk book at5 at6 0 176 8 0x42e4781489c8f80b7c1357e24e47859e0ba215788808833e200106bf12723c1049c8f02709031e0622880bf81b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_184 : wideChunk book at5 at6 0 184 8 0x2ef1723c0e49c8f0271723c09c9c8f0271723c09d090000ad080008c2e47814 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_192 : wideChunk book at5 at6 0 192 8 0x33f2723c0e4ef7810cbc40741c8f0271391f018f82685fe4e47861e0be200220e788002f8101485fe0417780041 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_200 : wideChunk book at5 at6 0 200 8 0xb81e1d7c2fe1cfd865e12f9f001c003bf9069e4ec79065e01c7852dfc81ff00049afb8de19f93b1e4201b7852d7c49c8f0410069e000f781032 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_208 : wideChunk book at5 at6 0 208 8 0x89d8f00b7c137de4ec7859e0aa20f7c3bf02087c04436f0a573fc3ef6ffec2bf733c25f23e05f0f7dbffb0d7e24f0af1110012e47bf1e1e7c2ff61a7b99e15f91f38f877edffd867ee67857 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_216 : wideChunk book at5 at6 0 216 8 0x112083e40504460d391f00462763c031f04d03dd8f0c3c13c41ff879e04117875e221c785ce47ba9e207c2ff617fb99e15ee47ba9ef6fb75f6177b87e16791f02f87ff0bfd86ff127857 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_224 : wideChunk book at5 at6 0 224 8 0xd110111101144444441010c4480205b14144444045090ef781a80092753c841f26ffd24cf2733c2dc420f9111412030 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_232 : wideChunk book at5 at6 0 232 8 0x1090ef781ad9049f006e122810fbc8844f1108573fc44fe6ffc43f10bc25c3f033ddef04f2b01210bde3f0630bd009f03ba2024201a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_240 : wideChunk book at5 at6 0 240 8 0x164147c01a88a0840f2211fc441f723dd4f11ff9bff11bc45f0af11bec40bcac04845f78fc18c45f1027090ef781a907de4412f982d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_248 : wideChunk book at5 at6 0 248 3 0x420791053e24f834e47ba9e24ff37fe247815e15e47d80f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 251 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_32) (wideChunkSafe sound6 g5_40)) (appendSafe (wideChunkSafe sound6 g5_48) (wideChunkSafe sound6 g5_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_64) (wideChunkSafe sound6 g5_72)) (appendSafe (wideChunkSafe sound6 g5_80) (wideChunkSafe sound6 g5_88))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_96) (wideChunkSafe sound6 g5_104)) (appendSafe (wideChunkSafe sound6 g5_112) (wideChunkSafe sound6 g5_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_128) (wideChunkSafe sound6 g5_136)) (appendSafe (wideChunkSafe sound6 g5_144) (wideChunkSafe sound6 g5_152))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_160) (wideChunkSafe sound6 g5_168)) (appendSafe (wideChunkSafe sound6 g5_176) (wideChunkSafe sound6 g5_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_192) (wideChunkSafe sound6 g5_200)) (appendSafe (wideChunkSafe sound6 g5_208) (wideChunkSafe sound6 g5_216))) (appendSafe (appendSafe (wideChunkSafe sound6 g5_224) (wideChunkSafe sound6 g5_232)) (appendSafe (wideChunkSafe sound6 g5_240) (wideChunkSafe sound6 g5_248))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 251
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0x1809e26630ef98083ac05220c03f0136877ccc4d8c04cccc3b6b0686f1f80bf6017801e14af9841c1c59809e601f9999c41999873cc4002f104108017c2803eaaa6aaa6b0aaaa19351331003c414441801e707070aa706ecfc1ba7f06ab06e9fa99999ba7ee9f8c4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x17e0579813ea26aa0a0a4ecf9aaaa9ba7ea223531723c0e441b91e707070aa70706e9fc1aac1ba7ea66666e9fba7e2db5131023c4124011f0aa2a6a2aecfc29ba7ea2aaaaa1eb31101fc4104200ff0a037aa8a9aaabb3e70a6aa1caf800013 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x25e690206706608f9821e66666701b620d0e20dbdf8811888809dfe0779c2aa8aaac03eaaaa7070a6e9fc2a88a843515767e14dd3f555155550c1090a06faa8aac29ba7eaa6aaaa1a211033c0bf04d9e20578888a8832a266204f821 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x883023ce04dd3f88304fe2204c622203d44031f07007f8c1841e6500ff9c1c444080aa70266707070660efdf00efa1a039ea0dfc035e60cfa031eaa0b782be09781de2e47817ee4780fef1fbc7e4560d0e04cc17f333333309510a826defc41ba7f100b7c1c190c44444086c15f4834138302bcd4c4ccc14f33380f110b0710609fc418c44404e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x2097800179823e22660260bf146141083043ec4cc40cccc2e62906662c40660ca0dc8f183087cca1cdf38388880cd108b0e478826845874fd4d45614dd3f555155550d9a89811e62a2f1f83a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x35131093c412611f898835e20ba22c223060cf88b09998899899867982fe2266209f3111505bc4416411057c0cf08bc1ae117a089b1a08c1829e226622666661da2230609f899989899847 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0xa88aa851ea20aa22b0aaaa15e2222222102222227022226ecf888819bb3ee9f89b98899843e209e204e21d3f313688318880a52f899884fe20b31461118309bc4984ccc44cccc324bea11f8839e220da2222aa0df88aa88a8b2a98aa863 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x51010b3c410eab068167b8de15fb8def1f85cc604e0cd4cccc2df333880a910b0707106167c1c40c44405a80802bf763c15444542af03f5511550a7c455445555427d7e6157a853ee37a2a9aaa802938bea6aa147aaaaaa8ac = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0xa2e3782a8a828a808902aa853eab3afa881a318782aa8a82aaaaa8a82aa851eab407a889a2e378a9a8a8aaaa8880aa9ba7ea6e9fa885d44c2c008f78fc1b662424b603f805e0ea88901c199c28828099199980de6600f9883888888bb3e222220a10e22230616f889988c1999853 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x311200bfce0e2c4cc04c8cccc10f3300fcc44410312b003fde8f0774104842ef5503bde8f093a998105de0e47bc7e112ef25500541303717c494601f01520e51203133051301120333037cce27f30eb112a857e141f832a24022e378055ef1f845 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0x10114494018f7a3c1dea261600bfc6be0db313155867c04816f78fc286226edf90b8de06260a260626066616f99c4fe626a88128059ef1f833c4c804c2cc0e3ef1203304fc04cdd3f210115204bc405f05b87a89985890023e02784a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0xa23041031010300a3011100ffc4439f01ff6f133012b007bde3f08d88901899985958981b8de22406660ef99c4fe62636f50c7c04ac0435f78fc284115767c85c6f05315051501150d3c80d5433f01557a3d45cea2602560197bc7e0fb0c7c4c4ac01af78fc226224062616562606e378890199833e0266e9f9898 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x6a2621c78824808831013088863e020122020c220c0261bf88abcfe2aea200022a22a0b6000222a020108f880830080aaaa86fa200002200a0ae2020206020202200266661575130b0087e31f06da899858041ef4783a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0x62240626165626071f7889019984de6713f98908831014888875e020122020c220c0261cf88bcbef3f8ade7d44c37f10d7c41d444444449bcf111161110d3c84584448044985544ec4455433f1135115315509fa89980958049ef1f842d44cc432f11059a8980958071ef1f83e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x85eaef79883ea207aaa9aa02838be4aa6aa1ffaaaa87be2deaaa1ff80aaa80aa80aaaaaa85ffbc44855855543df2156f3c5495445544d4c5544d6a6221e7d882880f3e15540d555f6f8035557dbc15543d66421dfd820840efe15e0f555035557dbe0d614d543d61d78998095804fef1f84c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 8 0x110687071022f9c41c05c405689e21f9c2aaaa82aaab8bea70a716fc1c2a88d8435557dbe00db9f555505550c101000001c00201011901c4dedcf86e8485783d554155f6f8355355550d11128885e41f7832a4020220f825aa02aa20780aa8080aaaaaa85d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_128 : wideChunk book at4 at5 0 128 8 0x2204cf838113e00c54f32814fce0e1def8811554e0c14e0e0e0cc1dd2f8147d0d050f513fe04ef3137d04cf5512bc48f117c43f77bc1def10bec3bf8bbe2ef2370667060625fd99999984a885483983e00dd3f8812be0e0ca02e2220437066704a6a666624f9999bb7e18a2160e0e048f88388077be202e706647166623f988de466666716f870 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_136 : wideChunk book at4 at5 0 136 8 0x1311fd4cc6cc0419e026c90623780d99880911999864cc045f847c415443bdf0062af99439be7070ef7c40708845877bc1def06908b0e9fa9aaabedf006dcfaaaa82aa87ad4c3cf3050b00611061e79c41c01c4404405c405e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_144 : wideChunk book at4 at5 0 144 8 0x1405544ff0155015012255550bba9888aff620a315bcc44efb105d809b4189be036566026c024466661c2625fa980d882bccc44af867c40196030624f80a98098091199985ca202247a8825 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_152 : wideChunk book at4 at5 0 152 8 0x30780bbea42ff833bde2efdab8df05f82a9aa82a838bea4e2faaaaaaaa8b7e2dee782aaa8b7e0a0aae2faaaaa8006b9a9808abf620ae202221d3f3820830b8809d63ccc445afb1063809b418b3e036566026c024466661c2c7a8ade22287d883b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_160 : wideChunk book at4 at5 0 160 8 0x3197d0cc12460c63f2117fcc04c8488cccc446b0a68327c17e3178bdee37bc7e1ab193d0d20e0c0d45df333318fc0ce20cc40442c1c41c44405c404088118bec41153011187c10e2f3187dc6f535502528535557dbcd555442c44307be1e2f78b9eec7850 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_168 : wideChunk book at4 at5 0 168 8 0x1a7c555468f515155315350ab723f1cff6fbdbaf783c67f827c33e7f11155777c444c1554d42ac22391fcea7b89fcdff879e047868aabbbe266aa6a0cee47c25eea7c31edd7d8cdee1f867cde222aaeef888982aa9a855883278c1e232f8839 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_176 : wideChunk book at4 at5 0 176 8 0x3c78dbea3bf82bbcbe36781dcde26238f825e9e0ec78ede603af84188c5be22222003a7800d5e0040239f879e5e2a38f889888aaabbbe60aaaaa6ae9fa889e47a2b91e3878dfe3778dbe367bb1f16fa2bb3eaaaaab0e7aabb3eaaaecfaba7ee2faaabedeaa347bede53f5f8180d5e0aafb7802a9912a9aa86f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_184 : wideChunk book at4 at5 0 184 8 0x109e02aaaaeefa82aaaaaaaaabedeaa1e20fc0d4955f6f02558225550b505ea0aaaafb7aaaa8aaabedeaaaa4ac1f22e47903ea407833ffeaa62e478cfe0dff788fbe23e788f7e337a80f3e23c7b28e9ee478e5e3878d7e34fb7beec78ef8dfe3d781d898f3e377825 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_192 : wideChunk book at4 at5 0 192 8 0x117ee07b89fcdffb8df637f85a8c115ee37c01ee27f38df637786589f4223e00f713f9bff177dc6f1b7c3b604f703dc4fe6ffec6cf09f0fe2e47c21f247c1ff01fd909f03787686f20217dc1f763c84f20fc82f1763c3d76f01217c5c1f723c20c2f82b83e2aaaeefa8aaaaaaaaaa870 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_200 : wideChunk book at4 at5 0 200 8 0x8af86fe1af6fbe1af867c79f70fc3744f91df8df7b75e307b9fe3c7b87e1ca3bc88f7d3dbefc6ebc5ff1dfdc3f0e5723f1cff6fbdbafb1dbdc3f0bb1be2e47c37ef5fbdfedd7d90befff876e478739fee27b7ff6397be1e17f91e3027ba9ee27f37ff638f85fe478919e2e478a115e44fb91e8e47bb1fcec7b9feec7b89ee37b7fe2f7dbb1e387909 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_208 : wideChunk book at4 at5 0 208 8 0x8391ee07e37dedd7d903ee1f86182e07b87edf7e375f6407855b91e0e07bdbf8dd7d8ffee1f8618ff01723f1cff7b7dbafb1fbdc3f0e106237c4090f21fc09c0f27b7c9baf2b21bc7df270fc55c7f8b91f8e7fb7dedd7d8f9ee1f86cb91f8e7fb7dedd7d8f7f04f85d8117ee07b7df8dd7d8f5ee1f861 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_216 : wideChunk book at4 at5 0 216 8 0x8a739fee27b7fe217857e49f8619027b8dee27f37fe20f855e16e20a240bf02fab89ebcadffa881ea14f87f8828889187bf1eb117ac43eadffa87fea1478918882a927e497883580a9b91e07e4fd5c8f3171bd15554d445545d9f30553574fd55491f5517525e022aaa48f80ab0a8aa808a80aa81a992b092 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_224 : wideChunk book at4 at5 0 224 8 0x1008e37dedd7b9fe4b7819ee1f866e47f39fee27b7fe31792be05f8659007c47fcdffb8de4a7815e16e2409ee7fb89fcdff8c3e04f85fede222aaeef888aa982aa9a85d892de4af802596f0253c0004174af929e68a0a6a2a2a2606aaaa6ae9f87c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_232 : wideChunk book at4 at5 0 232 8 0x11030906ea79b89ebc6dff9893e616f87a829d02fb89fcdff891e167859e05c0f71bf898f6ffc44f03fc314134e73fdc4f25fdbff10fc0ef0cf31e4bf9c2aa82aaaaaaaab8beaa666666ae9f896808000180e189b9f900502023203374fc41421c51e6e27af1b7fe6f07981be1aa2aaeef88a9882a9a843 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_240 : wideChunk book at4 at5 0 240 8 0x277d1c8fe73fdc4fe6ffc50f273c365046111c6f753d5c4f5e56ffd44ff526fc42e2689ce27b9ffcdff899e0c78608422fdc0f713fb9bff12fc17f0c91111111880803c1c4f0e06ebc09af36f7c43c40915fce37b89fce37895e0b7868c089f267f9c4fe6ffc64f73fc15f0e104cf9c40c111e3070079b89fdc6dff98c7e60a789e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_248 : wideChunk book at4 at5 0 248 8 0x222aaeef8a98aa9a83f84723dc0fe713f9bff157c21f0c9028e47b81fce27f37fe2a7841e1a2090924381f0dffc389ebd029fc03fe1e683c9df723f9cff28bf9bff14bc1ef0ed06300e478919e6e079943fdc6dff98a3e60ef896a0f4723f9cff88ff9bff27fc1cf0d98a0a22438df007ac47ebcadffa93dea0df88a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_256 : wideChunk book at4 at5 0 256 8 0x100aa93de02aa02024406a0aa182527883a9ef6fe375e2c7947ee1f86fa3f51531273c41944445549bf115311555350a7088e47f39fee27f37fe2bf849e1a222220810226bc048804c820480c043a4460e25f1351033307f8933e2477cf9edf7e375e32f845ee1f87e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_264 : wideChunk book at4 at5 0 264 8 0x151e222622260aaaeef901aba7e1a202090500222522307d1151110000295003083115111000029500308308527b91fce7f94ffcdff8b5e13f87283180723c490f3703cca6fee36ffcc59f309bc4b5048ff1173fdedfc6ebca5f097dc3f0ef4beaa624ffd8832 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_272 : wideChunk book at4 at5 0 272 8 0x222a222004a0060d640a6026040aaeef901aba7e418791f2c7ba9f0c7c2ff6547b99e1960a020044a00a0c600a0000404a04a0e6801290801fb080800091151e43378005188888010048800003d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_280 : wideChunk book at4 at5 0 280 8 0x104901114101414483e45678d7e441c2afe0080000248a41f20001abc888090822046567a98157e4a6400a644aafb7c11aba7f021a9155e03b7827a9f010600501001000104020b955ea6054fa29a8281929aba7eaaaaaeef886843c3e33f802984ea79389e5c4dffab7be4e67865 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_288 : wideChunk book at4 at5 0 288 8 0x8b1f2201bfcc17555302c3c886ef80772532723e011d47a98110e3f00cabbc44aff3763c0c1e404444400aef002afc4462df000002a7c442d6f88882aa80888802828bb3e40a41ca902a1981019c39e4066e9f905f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_296 : wideChunk book at4 at5 0 296 8 0x2411cfc85012445404440009400c1ec451404440009400c20cf0f971ea404e47c0408810391e07e8915be5bfa901391f0126dbd54c89c8f78fc1e5af8969e259f8965e547a82961e2aa4577b8dea567927e3978e1e405578e8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_304 : wideChunk book at4 at5 0 304 8 0x1050295250005311110a901175f0a045cf90105e80b0a888800012801845baf10016f3c4540444400009d3f15003210973e202de78a88880001280185eb0808000008101495fe43b78006580851d7c0881541244044445779014483e003a791102c1084 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_312 : wideChunk book at4 at5 0 312 8 0x100102911030fc044004440000a447ff003211b000303c405800004080a4c2f21fbc003dc445858444240444444c1f001111090111f7c9a41e3f15f81e00004c020405259f8117fe001b245059797de3df97be116c2020002040525e79177e0017605220c58f888000148f5e00176c02c0202000020a0512f8161e0043cf80087 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_320 : wideChunk book at4 at5 0 320 8 0x64780000010001014818fe0442781074c7f5216f3c1554155555555d6f55777d555681f2141200004000040637907e201531bd4c95cdf5322258557dbcd49c5f55717c4662f801189e3b7834c4f50161555155555505717c555ddf5574fd544b40a405844000b8f02207c002cca00024407c02c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_328 : wideChunk book at4 at5 0 328 8 0x33bc84cdf004d9bea40ae2faa822aaa902b8beaaaae9f882a0400e2f800281373e000aa404040aae9f88980197e05222066780880191e0522437814898be51778adcbf000000260005029327c885f000e195e464fb8de63f98deec79189f427876aff52327c5c6f02723de3f0b193eae378b79eaa0a2aaaa4ae6f82abbbe40ab3b790a6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_336 : wideChunk book at4 at5 0 336 8 0x42817c9c4f2e26ffd6ca24f0b7703dc6f34bdbffb2b7dccf0b3a5e44ae6f82a92aa92b9be4a4e2fc02938bf00427290b79e086686a246eb7819c39e6666e9f908b8889a3e43f83f1e0f6f8407e160647cbff037895d0f723e21f923e22f6ffecc7f733c3967f8381ef6fb75e677d98bee1f868b91fce7fb89edff99bf662785d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_344 : wideChunk book at4 at5 0 344 8 0x34fc00d0f10233c49c0f2357c9bff2b32bcb4f2733c546a7b91fce7fb89edffd967ee67868e47f39ff11fb7ff6597b99e16e2fdc0f713f9bffb2c7dccf0b508afe71bdc4f71be19f2c3e5bf0d3c8fe73fdc4f6ffecaff733c2dc2753c9c4f2e26ffd5bdf2733c32e9fb91fd02fb89edffd993f127868 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_352 : wideChunk book at4 at5 0 352 8 0x1723f1cff6fbdbafb2efe09f0bb1363c48df07afc1eff06ebc2c0cbf86bdfff123111414086fc1eff06ebc211f02ebd5c3f10b1141086fc1eff06ebc211f02e7d5fff0fbc8f703f9c4f6ffecb8f733c2df23dc0fe713dbffb2dfdccf0b7c8f1703cd7fe6ffecb6f733c2fea78391fce7f9adedffd96bee6786c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_360 : wideChunk book at4 at5 0 360 8 0x1c8f1703cddfe6ffecc3f733c2fed7b91fce7f9b9edffd985ee67868d8f347c4090f33fc9c0f236fca17f2b333cc1f2733c55444440daf11367c1d4f07b7c1baf0b0303df0f70fc52ecf8b91f8e7fb7dedd7d97fee1f86ce47f39fee27b7ff65f7b99e16ee47e39fedf7b75f65efb87e17791fce7fb89edffd979ee6785b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_368 : wideChunk book at4 at5 0 368 8 0x870f8080197139fe46ff937fe8def9399e21e237fca020088888a008d2f028263c43c4444a7079114111bfe4504444504bfa87c9028980980902abbbe406ae9f9069d4cdef020723de3f08109d4f2713cb89bff56f7c9ccf0cb2171bc14c044c04894155ddf203574fc841c4a4e1f810828 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_376 : wideChunk book at4 at5 0 376 8 0x21401e511f97137feadef9399e196111c8fe73fe23fe6ffce3f0cbc3470f80019389e4ea797137fe93cf9399e1fb122101305501323033897c80cdd3f20f511180753c1c4f0e06ffc0e2f36f7c39d044040404047179803b7e15a26f00000282000003826e7c0015f6f02023203374fc5670f8000213a9e4e2791c1e4dffac99e4e6788c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_384 : wideChunk book at4 at5 0 384 8 0x3b3d1c8fe73fdc4fe6ffcebf3a7c36757a863e25602474fbc7e14a13f1e51179443e4dffa869e4e6786fd051121c6f753d5c4f5e56ffd4e8f50cfc434112210551305130112575bc15549bf203574fd44ec27e3ca22f2887c9bff539bc9ccf0dfa20a2238deea7ab89ebcadffa9cfea727886822b642e3782a8a828a808a9cde4a72f82aa9c9eaaf47a8b9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_392 : wideChunk book at4 at5 0 392 8 0x10100000401000111482203b3edcfc385f222240a260260240aaeef901aba7e41a6223c3cedf22870bc8a1cdf22228235bc8a2f11135111385f050504446bf9abe505050505048850fc244379ede78c6d4f00277e1cff3c3f9bff0dbceef733c3f422391fce7fb89fcdff9dfe1af868eef515312b02273de3f0990001a9e0767939fe476f97137fe757b7be4e6789a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_400 : wideChunk book at4 at5 0 400 8 0x35331138fec4164273fc9c4f2e26ffd5bdf2733c32c22391fce7fb89fcdff9e3e1c7868d4c44f1fb1051080811c5e0244022024062217280423e0002a2200e6210212800411106d0911114010918883a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_408 : wideChunk book at4 at5 0 408 8 0x220c405222279f808058808308830148bebe797bcbef3f8b7f2f5150dfc4e9f1079553a3c054c0404880d55429d015539fc0554054048955542ec44444449bcf1111611139bc845844480449a5544ec90100000111cbe40010040aa0cc501da2222aa72788aa88aaaaa85384e7f9389e5c4dffab7be4e67865 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_416 : wideChunk book at4 at5 0 416 8 0x1111385f050504446ef9b7e5050505050488537c24379ede78c2daf00293cf9f753cfafe6ffc3af3dfdccf1113e7c4d9f1753dedfc6ebcf8f0e7dc3f0fbf1ea662277fd883680881010889efe020162022220522faf947e006f3f8a980daf03d7c9d4f23dbcb89bff3cfdbdf2733c494f5f1367dd4f7b7f1baf3d3cf2f70fc3cfa7a8ade2275fd883c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_424 : wideChunk book at4 at5 0 424 1 0x1111f5e7b7914385e450e6f91111411b9e453f8889e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 425 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_128) (wideChunkSafe sound5 g4_136)) (appendSafe (wideChunkSafe sound5 g4_144) (wideChunkSafe sound5 g4_152))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_160) (wideChunkSafe sound5 g4_168)) (appendSafe (wideChunkSafe sound5 g4_176) (wideChunkSafe sound5 g4_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_192) (wideChunkSafe sound5 g4_200)) (appendSafe (wideChunkSafe sound5 g4_208) (wideChunkSafe sound5 g4_216))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_224) (wideChunkSafe sound5 g4_232)) (appendSafe (wideChunkSafe sound5 g4_240) (wideChunkSafe sound5 g4_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_256) (wideChunkSafe sound5 g4_264)) (appendSafe (wideChunkSafe sound5 g4_272) (wideChunkSafe sound5 g4_280))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_288) (wideChunkSafe sound5 g4_296)) (appendSafe (wideChunkSafe sound5 g4_304) (wideChunkSafe sound5 g4_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_320) (wideChunkSafe sound5 g4_328)) (appendSafe (wideChunkSafe sound5 g4_336) (wideChunkSafe sound5 g4_344))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_352) (wideChunkSafe sound5 g4_360)) (appendSafe (wideChunkSafe sound5 g4_368) (wideChunkSafe sound5 g4_376))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_384) (wideChunkSafe sound5 g4_392)) (appendSafe (wideChunkSafe sound5 g4_400) (wideChunkSafe sound5 g4_408))) (appendSafe (wideChunkSafe sound5 g4_416) (wideChunkSafe sound5 g4_424)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 425
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x11cd1150235f023c805f0b00fc1e7f007c843c7a01902499a009e86409368803fa00de409288840886688888e1792492373e3eb34017d0d1bdf3b4013cde8f4377434a3757d28dd5f477b3757d29c02f47a4a4a4a4a444aa003c9a6a01f809bd3a3bb805e02ec8eeee94e8e6ee02ece02eeee2ea202000022e020000dc788302371e004dcf8830000588302001373e20c2202eeee4170310148300000303b7e474520edf8005832501373e0c0c0c40520c949494943e734007d0d18d90d0d1d0d18d90dd5fa003d0d1dd8d929d29d191911112a929287e668ec7a1a1a1a1a3a1a1a1babe868ee694e94e888888954e5fa385edcf8e8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x88808fe1d3f308bce0e0e1e1ef738373be9e9f83757e1d5f3a7087cea1d5f3767ea1d5f3a8757cdde0dd5f733333757dd5f3199a041e868def9bb7e9460ffa1bba1a39de6edfa51a3bb9de6eafa53817e94e8ed7a3b5e949488954954f47a5162f7ba7e0ef839e0df835e0cf831e0bf82de0af829f4eafd37beeafd4a1eeafd027e07fbabf505f813f55554f47b7be5cf51137a7117704fc5d84d9d29dd29dd045dc45ddddc544bc11f14043c8451ddc0ff2726777873bc451dddd29dd29ddc62e68077a1a31a1a1bba1a1a1babf406fa1a3b9b253a2222225525250d8c0cf1137117702fd1c5dcef13674a71773bc4c9dc45dddc5d6a057889bd3a083b813e8eeee77ba53a009b3bba083bbb8b8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x682ac28622680dfa059e22882228c28c8888888827b375146f7c4d90cd28cc2bf341136348118306bc44cc44d8cccccc6a40abd4d1914410cd019f047c51d104111029f444443441679b9a19a051e668c23060c78899889999882cd00cf4314a136340a3ccc5184d0460c1ff11331133331693fa02c918811a02fe8640888137a04be048888885264c888881278d6cd150cd1bdf430131118305bc44cc44cccc456a228e2ec26ce94ee94e8822ee10f88bb88bbbb89c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x10131043340f7c051d104111040f4444433441239b9a182373e26c6946681ff982309988c1879e2266226666303340fbd0d0d03df30f3d1c6f393bddd0d28d28dd5f4a3757d1dcdc38f3757d29dc6f444a4a4a4a4aa7a3ca877e0081d7b873ee0fa90023bb871eee40052eef0e87b8023b86feeeeee8e77bbbbbbbe5e47a2222222220622222222e77b9de1b7a188888b9de28e778888882239df48dc7d0ffccc51850460c23f40d7d20dd5f1461364830d3d0c44cc44cccc657711431134077c45110c5184d90d0c45111046e7e6197aa2863ee18789b05fe9406785de816fabb857e2157b0b84fe22117841e0e78825ec2077b95e05788bcbf1afbcbeec7994 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x11010010701006e7c0041809b9f100b0210017777143111176bc5dbf1176fc4504445daf767e65f176fc451daf1173bddbf98fc5dbf11107c451c5daf176bd1daf6e7c451daf176bd290cfc445844444484584445844441f211667a7c444985859844480449a5dc70c4040045c040001b8f10640026e7c418002c5004184405dddc62e0640200000060623a200006064026e7c0181890a411daf4a2994a41b7bbf0020290600000043a290600004026e7c1801900a419128199291c2f1d39a3c3e868fcf9bb7e86924f9b77eee86946edfa1d251b77e8eefcf9babe8e94f00fa3b5e8ed7a22385e8dcfa525506de954f47a51a28e0e688a01ffb83e1f78077ee0fbcbe2ec788d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x1b9f106046e7c009b9f1060011060202707c444c0404044404cccc69e68f0fa1a3f3e6edfa1a38de6ddfbba1a51bb7e874946ddfa3bbf3e6eafa3a53c87e8ed7a3b5e888e17a373e9495406fa55463e9468b73e00000dc788301373e20c0224022222780805880830880bebe067bcbef3f8fbc44f112037771704777b13757dd281dc6f77b1747078fbc4481ddc0bf777a3dc7f4001c04000240a4400005dc8419dc38ee7c01b9f0010600029100011062029101010fc0402c04005d8f02bc03f79fc7cea21f88901b885eeeeeee8eef6e94e8e26eafbba3a1e2e4eeee04fbb805ee3cb031014830000030311d1483000371e0c8144dc7830303101483252525250ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0xd44480dc4af77717077b1376fd1dd281dc6f747170117107c9dd0f077704fddde8f722120001200052200016004050d7880093e0200002fdf877e20cf87c5de38371e20c8005220c00000000c20c4004e0f88308891e0202022202faf875ef2fbcfe42771e0ce04e0f83000003031388fe520c000dc783381371e0c0c0c40520cef97b873ef057bbefe4c64fbda091ee23fb8deaeee8eee4e4e87bbc3a1eeee8ee237bbbbb871e8ee22fbbb8deeef47b92bdc783101455e0c000dc7803031388de520c0dc780371e0dc7b81371e0e778371e0ce04dc7833be5ee1bfbc67eefbf975e2e0f80008bb88be4000ee8ee002240e0dc7ba53a53833bb9deeeeef978e98e28842050f0fd901defaf83cbe0f3f87d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0xcdcd0d0cd1c6f14fccd1daf3036efcc4c2c4c04480ccc3cf337a3cc6d668227a19a509bb7e6829781b77e662264406261626022406660ff99c4fe63ca8fa00b7be662e17a1a1a1d82120a1e827fa2222222202fe66edfa2009e8883d734543346f7cd28ccc4ddbf3170bcc4c144c04480ccc16f337a3cc6a4ef137d0c4481dddc5dcef7712fc1ddec5dc1dc6f43746f7dcdd5f4374a7371bc4481ddc15f777a3dca2ea22408eef626edfba503b71eeee2e0e2e02240eee0a7bbbd1ee33b34133d0d0d0d1c6f36efdc4bf7434853cddbf4773474a76e3d11daf44470bd1b9f44aa943cdbbf76fd2a9e8f4743cba44444505050e379377e4e879112429e644e5050e179371f09050e179373e8946ddfbb7f0e17b9bf0e8794c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x606ae2660024f0fbc3e200224160117b95e22b5112073a74777b1376fd11dd281db8f77717071701120777087dde31f71d598afe628def89901b77e277989820c1e9062ff8a37be26edfa19238de06ddfd898089019983de66f47994eee2240868280e2808628e7789babe8648e1781c9de22408880efa23d1e83aef798bbea8a2e7b8b7e26edf8b5e942278b3e82c782b8de2bfbb8abe2229fdb90a3ee37809bedef8899e1624fd8c17e021fb8de2240faf87de107839ef2f80bef47b8de86741120434140415bec500448051daf1476bd1091c2f046e7d1101bf4499bd07a66ea68def89bb7e694669406ddf98abe68226edf99238de1062616260226edf991bade06660d799c4fe653a1a3b5f02e379a1a1a1b8a3a1222220a9e888881efa22519b77e88f47a0e7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0xdcf8082008000008301373e20226020202220c0052266662ee1216f3c0880580851f2022847c080a488888021df09fc09808f78fc870440401b9f00010143c040001b8f106046e3c009b9f1060000b106400291061001763c26f01fde7f277b9f06062029060717c000181bbf2313fca41dbf000b06418bc09b9f060606e7c80a41daf46f7d025f401bd1c1f2d304c00a0c4c0d20ec501085002111280d911024f426e7d12911c2f41b31010001170100006e3c4190009b9f10600b1401061101777718b8190080000018188dd3fa29000073bc19009b9f006062420476bd28a6529079e2240f0f989820c3e906eaf8a39de26edfa19238de06ddfd8980890199847e66e579910 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x6066e7dcbf20296f3dc1f060000060623153ca418001b8f064026e7c181b9f062026e7c1922ff4103d208f47dfcb4ee3c00018400418001c0a44453f0100b1010611017d7c3ff797de7f1b710911008b91011423e20440522204327903b8810c7eee45203122020022e020000dc788302373e004dcf88300588200830880bbbb8d7c9e000c0c40dcf94830000030321d1483000583201373e0c0dcf83201373e0c9494949446f1f800303119480000030321d100003032501373e00c0c80408ed7a514ca520f78300810089808008308098899065dcf8032014830000003118a5e520c00160804dcf83373f16780310148322051e0cc948e0f925 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x23882109140b5e357d93ebe17fbebe34fbcbef3fbcbef3f8bbdcf80000371e20c04dcf883000088310148888d1e020162020c2202faf8cfef2fbcfe44f73e0000033788302373e0000220c40522222cf80805880830880bebe17788bcbef3f913dcf830310148300000303118b1e520c0017360c804dcf83373ee0f8303101483245fe816f833252383e52e20200dcf8088ade020000dc78832001373e20c00162020c2203347859f34fbcfe416200200228020002020000dcf88301373e20c2200288882d72f80003101483000000311d148300058201373e0c00c40520c8940cc94943c773e00dcf8000830001373e200020ce0432f88088abe02010cf88083088300148bebe15fbcbee0f93b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x18e9e026eee39f80a3bbd99248bb3bd9910bb00913bbb8b2d472f0137a74771c7c051ddecdd29d1cdddd240489dddc5b440401b9f000006e3c4190009b9f1060011187c0402c404184405d8f0d7dcaf79fc84e6226400674800069420c64dcf81b77e8226641626022406661a799b95e63bb7788302373e004dcf883000088310148888e1e020162020c2202faf867ef2fbcfe42773e0c0c40520c00000c0c4637f94830005cd83201373e0cdcfb83e0c0c40520c917fa065e9047a383e5277780003b71e004337883000088310148888b9e020162020c220c02faf8dbe22f2fbcfe46703371ef4f9014b79ee0f8300000303138b7e520c000dc783381371e0c0c0cdc78d9e40520cf4e35f8333b95eefbf973 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x19a2a1a1a1991be866693063ff80d9808091199989ed4051ddecdd29c1245d911dc8af01770101227777149110467c3a7e645f9c1c1c3c87ee706eafd41b8bf0eaf9d3915e750eaf9d43abe6e2fd0f9f0eaf9bbc87f06e66666eafbabe63334227d0d0d28c88f471bcdbbf77434a34743cdbbf477b34a71cfd1c2f771bd1129291c2f46e7d2a9292a92a8b043fba7e43790be427907e417903e4078ffe3f78fbf4eafd4c3eeafd0f9eeafd0f7e3bfdbabf438fd55554ffedef96c8029060900006efc089c5f743c7cf00008029060022290644076be61d0f91e1a809bd3bb8f7e02ef66e94e0922ece8ee02e0244eeee2c3d7bda0f3ee3c78093ba3bb8efe024e4e87bb8448bba3b8ede02eee87bbbba3a1eeee3afbb927 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0xee02866843780ba00a1a1a182489b009122220959af3267d51498f725fcc96f4a1d3c95f4253c559dc92f243dc048df622fc89f217c06c7afb783c0472f601228d7df5f79fde7f331a00a3219a109e02849fda0080a2220248a31122220a6cdd4d229f34324a136324bcd0cc124620c83f01b3013303912233331b9a00a19a105e02e8e802888848f80c1222222373e882a33734334a3049136243ccd004da0c81f01b3010133333316d9a0e9e8668dcf992489b19a109b41911e036602026666662f21a49a101f00876880847fa11df008910888968888f078b3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x11111111081111113811115767c4440e49f8a3db8f92fdb8f92bdb8f6ebdb8f783e836f2331cdd114a8f72bca6f28fca0f707de5f763c45c2a3d510164d0cd0a5f214727fd105110a7f2144443362244441979b9a19a49989b41949e036602024466662133429bd0d0a5f3293d0d1c6f382fddd0d28dd5f4a34a3757d1dca1f3757dc9ef34a771bd29291129292a9e8f2bd47e8517b83e308eee50f80c3c3b81cba380bbda3a53bbb113bbb8d2a0f27feddc1f72bc9dddc9ef772772743ddde1d0f7777772277277dddf2f1e199809b241919e0284e7a41babe869064df82489b5980809119998d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x5e7ab977e5d7973e5c796fec5b7b96be5a7967eaee77bbbbbbbc3de597963eeeee77bbbb39dee56fb953ef4dc7bbbbb961eee57fb7bef4ef979c8d545c8f2bbf1cff6fbf1baf783c0ef827c43441b91e707070aa70706e9fc1aac2bbbf06666e37c51f4e27be5fd4dffd3c1f406f90caef15055777c041401c1f8a3ddbef7c76ebdde0f72b7de09f189a8a8959e2557e3a9edf7e375e3a7819ee1f88e82b3e15454d455d9f855777e05555ddf71bdc0f7713df9f9dbff71cfdc0bf1e955777c54c01c1f703ddbef7c76ebdedcabf770fc4fd578a82abbbe020a01167b81ef0c7bc25eedd7bdb953eee1f8c4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x189ef77b81edf7e375f65b7b87e1a333c40cbf1723deef7afdbefc6ebecc1f70fc4865f8aaaabbbea2aaaaaaf5fbe9eef7fbe3b75ef6e607bbffe30aabc044c9f7bbdd4f6fbf1bafb2d7e32f10595e0aa64f818002aabbbeaaaa6ae37b81eee27bf3b7fef6e597bb95e38391e8ae47991e63f98de62f989eae47bbbeaecfaaaaaac39eaaecfaaabb3eaaaaeefb8dee07be5ee27be5fce37b7fe4f7dbe5e58f9a3c3f155555777d455555562af7e3de0ff7843de03f7b72ffde06f1a185e0e60fb981ee0f8b83eaeeeeef97bbb83bbbbba1eeee5ffbb97deeee5efbbb9deeeeef9792a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x4544554dcf511551155558abdf8f783fde10f780fdc76f70dfde06f1b7b7e00e6d7a0b83ea200eeee6cfa38800b3b8b9deee8000ee8f4eee6c7bbb9deee8eef9791e8391e6bfa9adee07b7dee0fe375f65e7b87e23f57d545c8f2bbf1cff6fbf1bafb2efdc3f10da9e069f81a5e068f955e67f899dec65fab91e657991e61f866383ee7fbd9edf7b83edd7941f6617975ef87b87e5a263f9a1ee07b7df8dd7b83f65cfb87e1e733fcc6f707df4f6fbf1c1fb2e3dc3f0f59de62fa99befa7b7df8dd793fee0f96fee1f892 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0x39bce5f3393d44d5414140d555ddf371bdc0f7713df9dbff7287dce0f703fc7a6678a82abbbe020aaa00e0fb81eedf7be3b75ef6e71fbb87e30b8bce1f04510077383d1c41c59c5dd00011dde489d1e91ddf2f19501537fc31cff6fbdbaf1ebc3bf36fdc3f10b05723deef703dbefc6ebecdaf70fc39c54044def7bbdebf6fbf1baf1e7c3af70fc44c5544554ddf115511557afdf4f77bfdf1dbaf71e3dc39f77ffc64effab91e66f7a9bbeaaaa6a22a2ecfaa9aa9b9ee37b81eee27bf3b7fee3bfb871ee6cf918 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x1dbe7679c2aa8aaaaaaabb3e7070a70e7c38dee07bb89efce75fbb7fee3f7b82be41210d455d9f855777e154555c6f703df9dc4f7e76ffdc7df7053c66444444440444584e18444544440ccdd3f71bdc0f6e3dc4f6e3f9b8f6ffdb8f3abe9bdf22f090a74faa8aac2abbbf0a6aae37b81eee27bb8defcedffb8f7ee09f8deaaabbbe02aa2a00e0fb81eedf7be3b75ef6e747bb87e2be139fce6f333f1cff6fbdbaf28fce2f04bdc3f12dcfe272f888a88be9edf7e375ee0f9c3e08fb87e2728a989c9ef77b9fedf7e375e517821ee1f887 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 8 0x154e04d4e0e0e11c0f4713df91c6f46ffd086f4077c53fdfc1f5e8687cfa9f1f07bfa9edf07afaa9e5e78f9dde7678b91e737b91e6ff991fdce37b9fee27b89fdce37b7fe53790be1f7839e69a0d0e04ccf4f31fccccd1c0f4713fb91bff471bd084f406fc60442a099e7f10712fc41e5f0710430637c41b8de70079b89fdc6e379907e60d78fccf1f48331383397cd4c5f13333c3ccd200f4713fb91bff4297d1c6f4067c77442c1c4418c189e70279b81e6e27f71b7fe65279831e2bb83033853533333bfd1d4f4713df91bff420bd03df471bc5c442c1c1c1ddf070630e479c09e6e079b89fdc6dff9903e61e78c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_176 : wideChunk book at3 at4 0 176 8 0x100520c0012000dcf9138bee8794bade000100520c0044520c88520d0e17b79e0de790e83723c60cfef328737ce0e1c8f3703cdc4f371bfb8dbff3233cc23f1b9108aae478b91f15fb9ff2d7b89f15fb75e45f845e2921161d3f53515855777e154555c6f703df9dc4f7e76ffdc8af7087c6c6a0a6567828195fce7fb89fcdff913e107b95e25a0000000000ddf8119083a7e650079389e5c4dff938de8def9395e35620cacf381374fe20e2204c60c9f3813cdd4f3713fb8dbff3223cc1ff1c5107afc199dbe3067ef9941f9e7070e479b81e6e279b8dfdc6dff990fe60f78f6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_184 : wideChunk book at3 at4 0 184 8 0x8830008881e7e2200220c60264004fa7937de584dd79205e8def9387e38e630712f89989823a9e8df7bc53e92afa453e880fa387e2d73103cbc4cff17afe0af6fbf20af24bc2bf70fc4c413c7ce7f33bd00fc6fbf1baf2a3dcff0abdc3f137a01e8226c6603067878899be6026008fa7a37df988dd7a14fe814fa387e3b226230677f88a98898023a9e8df7be2375e848fa081e8e1f8bfa0227778abd7ef5fbdff8dd7921e1ffbffe22e02aaeef8aa880383ee07bb7def8edd7bdb9ffeee1f8ab = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_192 : wideChunk book at3 at4 0 192 8 0x213e283798a17e26a7e39fef6fe375e4d7867ee1f8a3c5184460d0af1261357c0d3f311004703d1edfcc46ebd099f40cbd1c3f1d109f5513e7c4d2f11c73fdbefc6ebd08f0c7dc3f13b1011553e3c455445458d499401c1f73fddbef7c76ebdd07f70c3ddc3f1cb06f51513dfc4ccfc73fdbefc6ebc98f417dc3f1331511553dbc455445401c1f753ddbef7c76ebdc97f7413ddc3f193a8a8a07e268fe39fedf7e375e4b785ff04f88e99e9e22a62687b81edf7e6375e49f859ee1f891 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_200 : wideChunk book at3 at4 0 200 8 0xe2f8100293f1e51179461e510f937fee20f9399e27e12026e3c85dbf0172026e3c8044488090df20022875bc1c8090cf2048229006f3c84444544444454c1c0f0863c212f06ebc2c10df770fc52c44544444454c1c0f06fbc301baf0b0433ddc3f13700a4180000008e8a418002c100a41818090a419290199252861c05bcf11007010173bc0444000000a8418080a45c010858cc454cfef135fdc0fc6fbf1baf273c35f70fc48c409c43a7e626d00626b79b81e6e1f9b7df986dd79937e61a78c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_208 : wideChunk book at3 at4 0 208 8 0xc040520c0000004e8b7948300003381373e0c0040520cee55f94cbd3ba1e3be02de78800038080008301500008303810148b80390a78b088888822be25578425e0ea78431e0dd7858223ef87b87e30e22a2222aa0fa783dfe10978375e1608a7bbffe2662be0a06000aaaeef9ac7dee07bc31ef2c7bc2fef6e87fbb95e3262222a222aa0fc784e1e13c784efe16089fbc0de27629e031678800380800013a1e00089f81225e2e052eeee2d623e000c04048878030000013a1fe400c000cc54dc78010121de0ee54f94cbd38ff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_216 : wideChunk book at3 at4 0 216 8 0x42f3f95de238e7fb7dedd7da33ef07be1e21a33e204102edf93b93bbf3f042220e80410f13793b95bee0edc7c023d421373f0ee8791388888888088888880231e2222422202ab2ea7cb7df392dd7b71edefb95ee1f8f990000000202906009090006e7c89d0f2975bc0024200a4180080a419109b9f06870bc1bcf249bbf00005463c0000115f2b3cb89d4f2713cb89bff113dbdf2733c69c44544445401c0f0863c212f06ebc2c117f770fc4ec0401c0400041809b9f01020106017007210f0298028102abbbe6a0ecfb8dee07bb89efcedffbdba2deee678ca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_224 : wideChunk book at3 at4 0 224 8 0x21202176fc055c8044488092ef20202875bc1c8092df2048229006f3c704b3d52bf1216f3c1ddf9f00070326e3c1db8f1773bdddddd5c9dd0f076e3c445cc09dd6f07787bc80ddd5f22b72af574a7d28f49fd26f76f7d25f7493d23f71bd22f71bd5c5f7487ddddddd20f76e3ddcef7776f7dcef7743fde9b8f7777770bd1df80bddb8f77367cb2f2c7ddc6f6f7de91af8c7ddd0f4a311123fe4e87941449feddfa3de5304524450e8efc3ade53044532e4877c385eeb7c3ade4ee587c3adeeb7c13d3babf0e60239ee808dfa903bba35e8e40edc78383ba1103a2fe8f4e40eeee4ee71fbbba1e3f6020082753c9c4f271bcb89bff36f7c9ccf11554a56f2713ca74f2e26ffddbdf2a17c3dc2024400500f89100aa8c3a9f0df7c64375eedefc3c1f0e578c4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_232 : wideChunk book at3 at4 0 232 8 0x27dec9ef80300279e0c9dfa75e088f9371f200009c783026fe49b7814a61ee0f800001257e947900010123fe0fdf9b7e5d794ca39ef1f9b3814888024fe0220009cf8880001488010014883173e00842ef71e000dc7838013bbe20c0009c78008001488824de022220000005225c780190ff8300380148026fe00004dcf88a4be0222200005226d780190c18936f1022176fc05c809b8f20111022024d7c8080934f2889bc1c80933f2048229006f3c8f447c0001b8f002777c418004080a44524f0111100002912d7c00c86ac22449879100b79e42402c091f9010100111101265e5127f810169e44452090498f90cb79e2222222917848b408b79e222de7b79e2288784b77e04987888884b77e8f78b4108967e12ddf8377e408df8bb7e097f989 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_240 : wideChunk book at3 at4 0 240 8 0x9978000371e0e005200000a5f8000301001383e20c0a4f808080010148983e00f2f9111a5f800371e0e04e0fb79f1a78371e000004ea4794830371e000cdc7b8229e4dc7ba1e004052e87bf9e0cee60794cbc15eee87995a57bba93eea47b8de2e37abbbbbbbbbbbba1eeeea37bba89eeeef97bbb8deeeea17bbc63ee49e8fe000dc781014b79f1a7830371e00dc780013a8de520c0dc7800371edc7b8227e4dc7ba1e00e04dc7ba1f207bb97fe4dc7ba1ef19fbba1e7068be0dc780371e12dc7bf9e4040120000ddf8493a89e40132e089793ade0ee5f7903d3ba1e0e77b71ef4f9395ba1f80390b79e0e00eea17903803a2feeeeeee004ee87803b9c7eef4eeeee4edc79058148883259e02000a0f800371e004a078148830888000148979e006437e7fe00000dc7803b71e004dcf800081014880253e02000208cf8010148977e00f2f910f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_248 : wideChunk book at3 at4 0 248 8 0x54bd4815c5f5550555555777d541d9f8c3df8f788bde21f76ffdedd46f7733c7cd0200717c01c5f0500717c15481408154dcf8c3df8f743e22f743e21f743dbff11bedd0f733c96d47c4550f333f1cff6fbdbaf53fed43f70fc46d43d4055d9f55515555015767d55ddf71bdc0f7713df9dbff753bdedd42f1df4ff7827743c05e09dd4ef01777770791827743c05dc1e5dddd0f277a771d31111111511767c4445d9f15111115511015574fdc6f703db8f713db8fe6e3dbff6e3d4df117ec99c44444e505124c44450504dc7ba1ea6fc493113bc3a1e5124d0505124cee87bbcbd43a1ee8792ca6780000014800000297e404e0f880295e02000a3f8128be2617814bf7ea1fbe1f177915 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_256 : wideChunk book at3 at4 0 256 8 0xad7aab1e040e478c09ee37b89fcdffda93ee67899aacf8100000000101001bde5027938de4e2797137fe247d9399e33eb1eaaa0a0aa40ae2faabbbeaa0ecfc0bf02fbb89efcedffbdba91ef1278ebaabf810038be000a000a0404040aa6efc0bf02fba1ee27ba1fce87b7fe23fdba1f1279158afa9800193e3027ba9ee27f37ff6927b99e23eade000ae2faa8280002b77e00ae2fa83b3ea0ecfb8dee07bb89eeaafbb7fef6e90fbb99e486901b77e866406ddf99c39e660ecfa381e8e27bf237fe8defa2a9e8e678e78aa7e222222222202a97987e10878491e107f8407e160a3fcbff0378dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_264 : wideChunk book at3 at4 0 264 8 0xab91f8e7fbd9ee27b75f695fb99e1be802adeb17a900391e2e07b89ee37f37ff6957b99e296c3eaa00e478f39fee27f37ff694fb99e206c1e0aff82bde0aefa2beaadf8292b1eaaa979bfe657991ea87f738dee7fb89ee27b8dedff893f6a57a51ef87b99e5c6b9e04063f8b81ee27f37fee37da4fee67887aa60aadf8018de2e37c01ee27f38df6937b99e25e92ab3e20eefa93a9e4e2797137fe4e37bb7be4e678a7a00e478c09ee07b89fcdffda4bee67879 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_272 : wideChunk book at3 at4 0 272 8 0x2222224222222200abf88889088b00aacbe9f2f7fce4b75edc7dc15efff8eba0020b2fa882c9e250df93dfe4dd79423e49b7bb87e4e7f8bd8888a888888a98381e0df7860375e1609afbb87e27e2b2f8888b0888a8888888b2980381e0df7860375e1609a7bb87e3462b278888a888888a98381e0df7860375e16099fbb87e2c62222a22222a60e07837de10978375e160977bb87e29622228a22222a60e07837de180dd785825beee1f89ff3fac7ea400e478b81ee27b8dfcdffda59ee67899 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_280 : wideChunk book at3 at4 0 280 8 0x8b0888888882d1e2b3f86039fe0df78375e1609d7be1f04f8c1888888b2b9e222226878381e0df7860375e1609cfbe1ee1f8c18b08b0888888888a8ab7e22267f8437e10d7837de10d78433e09c7c35f2cf8f5800083bbe02000aa04ea7937de584dd795bb7be51978ad8888aa8a8437e0f5f83dfe0dd785826feefff8958b088888888882b5e266786039fe0df78375e160997be1ee1f8c98888888b00888888802b3e22224222c02ab2ea7cb7df392dd7b71edefb95ee1f9018acde22222222aac78997e10df83d7e0f7f8375e160a5fc35efff8d5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_288 : wideChunk book at3 at4 0 288 8 0x6020296f3dc1f06000000275c7ca418180019c09b9f060066e3c80a5d0f06773a3ca65e9dd0f25f1111116111158fc4d7f0703c301bef06ebc2c141f7c3dc3f18344c400d6f1703d70f6fbf1bafb503dccf10b111111611115bfc4444844458d5f300703c1edf0c06ebc2c13ff72bdc3f1db1115b3c449844444416ef1353c301cff07b7c1baf0b04fbdf0f70fc6dc44585844566f01111111005b7c444553f012034fc951f9703e5edf96ebe6d4cf4f7df0f70fc96c56cf11111111057bc456bf0c073fc1bef06ebc2c13cf7c3dc3f19f002bbeb579a3eb4fe39fedf7b75f69dfbe1ef8789e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_296 : wideChunk book at3 at4 0 296 8 0x20503005002055777cd41d9f71bdc0f7713df9dbff7b75d3ddccf1a5a98182b91e3ce7fb89fcdffb7beb9fb99e22202026efcc801d9f8703e1c4f8e86ffd1bdf871be1ccf1659a2e7e8686868e379b77eee90a79a1bb7f4950a7a3b9a3bc17e6dc7a23b5e888e17a373e8955217a385edcfa553d1e8e8798a8888888b00888888802e5e22224222c02ab2ea7cb7df392dd7b71edefb95ee1f901ddf802ae5e004ddf800002138de50079389e5c4dffab7be4e678cd80800000c081bbf0050202020333a7dc2f703dc2f713dd0fe70bdbff12bdbdf70bde0f23102b8bea6000a00440ae2faabbbe6a0ecfb8dee07bb89efcedffbdbae3eee678fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_304 : wideChunk book at3 at4 0 304 8 0x1011001019002f7f0ea7c389f1d0dffa37bf0e37c399e2c377e0000040ddf900000180028101810199dfee17ba9ee17b89fdce17b7fe2a7b7bee17b99e4a6000044040417bf32753c9c4f2e26ffc97af46f7c9c6f16589bc44444442044445d9f13811115777c4440ccdd3f71bdd4fa713fba9bffa5e7e9bdf233c5f0002000002053bbcb8a05f2713cb89bff14feca24f16b77f0002100006efc0000156f103b7c9c0f271bcb8976f26ffc4ef6f7c9ccf1eb578f00005dfc00008014ecf2e273fc9c4f25d7c9bff137dbdf2733c6dcbb79112ebe4505050e379377e44e87ba1e4e879393a1f0e87babe44e87baabe504e87c3a1eeafc1414385e4dcfbb9d7eee37bd4385f0e879c0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_312 : wideChunk book at3 at4 0 312 8 0x6efc000157ff00000020577d7ef2e273fca23f2e26ffc5af6f7c9ccf1bf17df00005dfc0001c5f0253d7cb89c4f273fcb89bff15fdbdf2733c6dca5c4e7f9389e4e37937feedef94bbe1eb77e0000a0400ae79e9e4e079389e5c5c4dff8adedef9399e307022036efc0c14c00c80dbbf33897ccc1d3f4753d1c4f7e46ffd1bdf45f3d1ccf205bbf006efc000000000009c5f0056fc00f2f2e271bc9c4f2e271bc55f6f7ca5bf2030110101377e0004ddf98044df0e27c3a9f1d0dffa37bf0e07c399e362ab3e0400aa4ea79389e5c5c4dffbb7be4e67893 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_320 : wideChunk book at3 at4 0 320 8 0x377e000a004ddf8002c5e7ef9381e5c4e2797137fe307b7be4e678d3e2f9010480004014800402810441f9eeb7b81eeb7b7feeb7b89ee87f0bfedefbadf447919c5fb11e004ddf80000010002c1e7df97139fe4c6f97137fe2f7b7be4e678edddf90100000181377e0ddf802c3eaff8101010199f5ee17b81ee17b19fdce17b7fe2efb7bee17b99e50f17e0a00af7ab5e07bfb15fce7fb89fcdff8b9ec4fb99e2d711e00004bff800000102bde0c3f97139fe4e2797137fec37b7be4e678e3840440ae2faa818282810102b0beaaa7b79aab09ee37ba9eee27bf3b7fee2dfbb07eee67921bef80000102afe400bc78002800281010305e40aac0fb8deea7b89ee27f738dedffb01edefb95ee67945 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_328 : wideChunk book at3 at4 0 328 8 0x60202906060000062763bca41800019c09b9f06006202906773ffca65e9dd0f1f711111414379e4d124c444e87941b85f0de79371ee879d5f12eaf9377e44e50e879343a1e4d090de793449323a1e948e17a54379ede79aec0c40520c000dc78030371edc79d5e46dcf94ba1ec7f839de000dc783381371e0c0c0c48520c9494949453e01483000003011ba7f4520c00160804dcf830012148325203324a50dbddf80028010002c7e7f79381e5c4e2797137fe30fb7be4e678c583080000403e222a2000040040a4ea793d9e4e27961375eedef9399e37f34787d0d0d0d24d91d214f34376fe90e92614f36efd1dcd1ddf9f364476bd11251912a91c2f6e7d2a91bcf2b5028180280102abbbe6a0ecfb8dee07bb89efcedffbdbb1deee678d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_336 : wideChunk book at3 at4 0 336 8 0xb0888b0930b0888889038be222b2f8908890aacbd7f2f7fce4b75e327b7bee87b87e43e222a2222b27889283d7e0f7f860375e0c9780c7eefff8b3c978003011948300000021d14830005825014830020148325203324a50e58301373e0204022602002202600641ce000200ddf888019381e4c8f961417e4dd7a37be4e678af800377e0000000104e07938de4c8797137fe6def9395e2ce643c8888a0a0a249889c2f2743ca09d0f86f3c9d0f89757c9bbf227743ca1d0f28743c9a0a0a2499129291daf86f3dbcf30d200404eb783004c848480491417e4eb783000484014b79e004040884100de78fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_344 : wideChunk book at3 at4 0 344 8 0xd454c57ef15a7c71cff6fbf1baf65fc69f70fc4b444444458044444440196f1111211160155973fe5bef9c96ebdb8f6f7dcaf827c80eefc0001596f000000205a3d95f2e273fc9c4f2e26ffc68f6f7c9ccf1bfa8a8b2be2b3fe39fedf7e375eca78cff04f88ed24052de783000000311af9e520c000dc78201371e0c00cdcf9014b85e0c8880f94ca50379e4ae2002220bdf888008809813a9e4df7961375e4c9fa37be54378c7e040608a17af0128280182864fc0501061bcf2226e7c445b444445070de794493111141c13abf4bcfc493113d945144934241449325224a54379ede7920 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_352 : wideChunk book at3 at4 0 352 8 0x4444444580444584440185f1611121161215597e3e60ff9843e603f6e3c6cf8ffe06f22711155613c454c45458c01c1f753ddbef7c76ebdd9df71afddc3f1a381a480a5bcf06000006062760fca418001b8f067026e7c18181880a5d0f903c19df2f7413ca65e9df7f29b111111160111161110060bc584448485565f8f983fe610f980fdb8f66fe3ff81bc83c54455581f115511500707dd4f76fbdf1dbaf7673dd99f770fc64e066e3ec80a5bcf707c18000018189d80f29060006e3c19c09b8f0606066e3d9bf2029743d9af0677cbdd99f772bddf7f30700808012ffe004cc7909090080aaaac39ff0df7c64375eedefc395f0e578eeddf80002b31e004ddf80000010002d5e81f97139fe4e2797137fe357b7be4e67901 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_360 : wideChunk book at3 at4 0 360 8 0xddf800034ded17801377e00000040b77a17e5c4e7f9351e5c4dff8e1edef9399e40f77e404000006000b7fadbe040404066857b85ee07b85ed3ff7385edff8dfedefb85ee6791f8888888b00888b4de22b67888b088888b3c3e8379b4be0ea783dbe180dd780dde0d1fb95ee1f931d2fa8a98b15e2b5f8e39fedf7e375ed278dbee1f8a1d1f80000371e20c0edc7801373e000220c4052222c4f8080588083088148bebe82f803cbef3f93188b088b08b04888888880345e222b6789088b00bc3ed0fcba9f2f6fce4b75ecffb7bee57b87e4bf43ea2a2c3f8ad7f8e7fb7df8dd7b41ecf7b87e2673fe0000edc78010cde000220c4052222c37808058808308830148bebecf7bcbef3f90f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_368 : wideChunk book at3 at4 0 368 1 0x44e179111385f050de7944931323e445050de79385f12e9f9377e44b8794143a1e4d0505124c88e1fc385e8ed7c379ede7988 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 369 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168)) (appendSafe (wideChunkSafe sound4 g3_176) (wideChunkSafe sound4 g3_184)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_192) (wideChunkSafe sound4 g3_200)) (appendSafe (wideChunkSafe sound4 g3_208) (wideChunkSafe sound4 g3_216))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_224) (wideChunkSafe sound4 g3_232)) (appendSafe (wideChunkSafe sound4 g3_240) (wideChunkSafe sound4 g3_248)))))) (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_256) (wideChunkSafe sound4 g3_264)) (appendSafe (wideChunkSafe sound4 g3_272) (wideChunkSafe sound4 g3_280))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_288) (wideChunkSafe sound4 g3_296)) (appendSafe (wideChunkSafe sound4 g3_304) (wideChunkSafe sound4 g3_312)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_320) (wideChunkSafe sound4 g3_328)) (appendSafe (wideChunkSafe sound4 g3_336) (wideChunkSafe sound4 g3_344))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_352) (wideChunkSafe sound4 g3_360)) (wideChunkSafe sound4 g3_368)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 369
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x199999dcf672fd99cbf6f3d9cdf6666773de9f947d9cbf66767ddaf09bdcdf6677fdcbf837d9cbf66097f59cdf727dd9f84fd9dcf737ddcf75fdd9f6737ddcf6773f7509c444444e6f9379ea50e6f9373ee6fbd5f0e6f9491111379e4de7c26c39be4dcfb9bef57c3ade5244564de7a9439be4127c39be524de793b3eae2fb9bf0eb7938bebabb0e6fbb7f03f938bee6f847ebabb0eb7b9beebf938bee2fc27eb7b8be0dcf80373e0c0c40520c000e2f8373e000f17832a6938be0c0e4f8393e00160ca05a0c0e2fb8bef578338beee7938bee6f845e0ce2fbb9e0ecf832b8bee6f938be0cbabababa8f622bf7ea8b0b7a5aa2b9be8dcfab83e8fcfab8fea8ba8e97aa6ab9be8e97e843eba8e97ab8fee3fc2de8e97ab8febae3fb93ebae3fc3febabaaaae6fab8bebababba0dfaeeb95ebabbae0fa5788a107aa2b8be8dcfa83fe80f7aa2b83e8e57ab8fea8ae2fa373eba8e97aa3a5fa0efaea3a5eae3fb8fee4fa373ee3f839e8e97aeb8febae3fb83eae2fab8bebabaaabababbae57aee837ebabbae0fa79d7d033e0c782fe0b782bedef829ee5fe827e097823fa087eba5fadefba5ee5feba5e07f81de06feba5fa067817eeffba5edefe815e04feb95e047ebb9faee7eeeeeb95edefeb95fa007a4d88a03faa2b7be96a8a037a395eae6fa373eae3faa2ea3a5ea8e97e80beba8e97ab9be8dcfebd5eae3fb8ff68e97aeb8febae3f809eae6fb8fe01fe805ebabaaababaae6fab8bebbadefaeaee803ebbaf27a8988af1faa2c1de96ae2fa373ea8ae0fa3efeae3faa2ea3a5eae2fa3a5ea9aba8e97ab8fee3fc1de8e97aeb8fee4fab8febae3fc73ebabaae2fab8beaabababbadefaeaee801ebbaf27a45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x6dcf9b73e62479d208fe868def9bb7e868e0f9b77ee3fc3fee3fb93e8e2f9b73e8e97eb7be6edfb73ee5fa3a5ee6fbd5e6ddfba5eff7a6b8fe237a69ba5e8f17eb7be6edfba5f1b7a56a3a3fa1c79b77ee97bfde8e3fb8ff66f9fa38fe8e97b8fee0fa3b5e8ed7a22385e8dcfa3a5e8e97ba5e07fa3a5ee97b95e8e97be48bf4227887e217883e207b7be1ffde87de1efb8de1e7c9de1df875fae97eb7bee97c6dfa1cfba5eff7e86fe19fdba5edefe859fb05f853ee37ec27fa137eeebc9fae37eb7bfa0ef81de06febd1e02fbd1fae37a999999996efe5d6f975bdc1f972fe5e6f9996efdfef6e7dcbf75bdd1f0e3e65c9f97cfe5d6f75fe5dff6efdc5f75bdc5f75bdd7f9773f75b9f72fdcbf75bdd7f7cfdc1f429b9f06e3c0000181880a4181b9f727deaf0727c000018189c7f0dfca4181c9f727ec19b9f72fdc7fd0727c9c9f737deaf06727dc1f0727dc5f0727c19c7f02727c181819c9f097c80a5d1f79bc19c7f6f7dc7f033dc7f72bdc7f707d6dede000e4f85838be01afb93e1a7901383e0e77848000393e0e4f838be0e4f938fe19f9393e0f178480393f2f37b8fe015f9393eeb7bcde0f178393e0e4f838be0e4fb93e197901393e0f17b8ff0b7b8fe0e7b8ffae3f863e0f17b93ee0fb8fee57b8ff23fb2488a187aa2b7be96ba8ae6fa05feae0fa395ee3fb8fea8af17a3c5ea9aae6fa3a5fa177abe7e8e8fab8fee3fda3a5ee3fba5ee8faeb8fee0fabb3ebaaaae6fab8beae9faeaeaee815ebbadefab8bfaf57aeeb95ebabae6fbd5ebbae0fae1dcf805be00000c0c40520c0dcf8393e00000c0f17938fe167948393e0e2f8393e16e4fd83373edef9395ee6fb95e0ce4fb83e001615fd8338fee97ba3e4e578304ff167830310148338fedefb8fe04fb8fee57b8fee0fab5dcf8371e001578003031014830373ee4fbd5e0e4f838be0000c0e4f938fe14f9483c5e0e2f8393e0e4fb93f6e3fb93fa1478393e0e2f80393e0cdcfbfdee3f804fe4e4fb9bef37830393e40520f17b8ff237b8fe047b8fe027b8ff1cfae5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x1b9f717ddcf2026efdbcf707c1daf00000606e7c1c5f06e7c9040f26efc1daf000727c181c5f0727d409c5f06f3c1c5f0717c1c5f0717dc5f15fc809c5f0767d616f507fc9cdf5d076bdb9f72fd5caf591fd45ee7c1b9f0727c1b9f0717c1b9f4d06e7c9b9f737dc1f000015bc01b9f06e7dc5f773c809b9f066e7dcbf00000606230ffca418002c19009b9f0606062029064b407bd1caf4707d1ac4442af911379e4ed7a539bf0eb79373e44444de793b5ea9b0e6f9373ee6fbd5f0eb79373e44564de7ae9439be42a7c39be524ecf9379ea50e6f938bee6f8a7f0e6f94aeaec39beedfc0fe4e2fb9be297aeaec3adee6fbafe4e2fb8bf09faf0dcf8373e0e4f805be0e2f8373e0defb8bef5783373ee5f90a3ee6f8a1e0cdcfb97e00000027f837be0c94e6f9383e0c00000c0c461f79483000583201395e0c0c0c40520c917fa027e9047a383e9ae22213bc89cdf296f3dbdf270be089b9f6f3dd7f222229270be103df875bc9b9f8737c9b9f222b29528737ca61cdf2137dcdf133c9cdf2737e0a1cdf2717e1cdf2717d5bdf504bc9b9f70bdcbf501bd5c1f8737d44bf55db9f06e7c1c5f06e3c1c5f06e7c1b9f717dbdf4d06e7c0000001b9f066e7dcbf2026e7dbcf75fc000018188c3cf29060006e3c19009b9f06060620290647cbd011f472bd1f7f45bb9f06e3c000000181880a4181c5f0727c1c9f727ec19b9f72fdc7fd0727c9c9f737deaf06727ddff0717dc5f000606271fc46f2906000727c19c7f02727c18181880a419c7f91bdc7f043dc7f72bdc7f8e7d47c444444de79379ea50e6f9373f0eb79491111379e4ed7a56c3ade4dcf91159379ea50e6f9095f0e6f949379e4ecfc2c39be4e2fc3ade4e2faeaec39beedfc0fe4e2fb9be24faeaec3adee6fbafe4e2fb8bf09fa98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x464000000087440dc780002371e04dc78001210471f37fba3edf7ba3f14fba3f2afba3f14feb95ee8fb95e55a228fdea8a3efa0f9ea8a8ae0fa395eae3faa2ea3a5ea8a8e97e8f7eba8e97ab8fee3f8f5e8e97b8fe3cfa2eb8febae3fb83ebabaaaaababaae8fba3ebbae57aeeb83e857c7d0efe3b78ebe3a78e7e397e8e3e387b83e37fb97fa377eba5fae97eba5e36f8d9e35fe8d5ee97b97fa34f8d1f6e97ebc1e33febafe337b83fbbbbaebfebb9faf07c53fbae57b7bfae0fbc1e99773edcf8000373e0c0c40520c0e2f800030311891e520c0e2f80cbe0e2f8377edcfbfde0ce2fbbfe0cdcfb97e4e6f98c9e52e6fb83e0cdcfb97e00160c804dcf830303101483237be80d7a395e8e0fa77e4fb93e000c0c40520c000e2f8373e000c0c482279483000393e0ca04e2f83038be0dcf8338beeff83373eff7939be0e9794b9beebf83373f45783031014832c8dea0cfab95eb1cfa41c7edcf8c5e0dc7838be0dc780c3ee4f8c1e0cdcfb97e2ff8bdfaf57805be42efb9be2e783371ee0f800393ee4f800b1e0c0c2b7d90abe052277b83e0c00000c0c423f887e520c00161b7d83061e04e5783055ee0f83031014833f7edef841e0c780fee57bc7ee0fb3ddcfb8be0c0c40520c00000e2f8373e0c0c48217948300038be02df858328138be0c0c0c40520c0ce2fbb9e0ce2fbb9e4e6f80b5e52e6fbafe0ce2fbb9eb377a82feb22fab83e8bf73e0dcf8393e0dc78373ee2fb7be0cdcfb97e9a0dcf9373ee6f8b3e0cdcfb97e0dcf8000b1e0dcfb8be0c0cdcfb97e4027f94b9bee0f830000377e0c0c4620f9483000583201373e0c0c0cdcfb97e40dcf94b85f20783245fe80b7a411e8e0faff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x6a226f4e22ee5278bb09b3b947e6e94ee822ee22e00e0fb81ee3fb7dee3fb83ee3fe38ff1efb8fe34fb8fe067b8fee1f980a2f287c50a0f211477727fc9c99c9dc451ddc9ef474a700707dc0f71fdbef71ff1c7f6ebdc7f1ebdc7f277dc7f02fdc7f70fcc944585844444404585844444401d5f16161116612611101339703e5bef9c9c96ebdb9f6f7dd2f70fc9ece788b937e84d7b933e022ee8eee4c78088338371eee22ee8ee4bfbbb71ee8dc7bb83ee07b8fedf7b8ff8e3fb75ee3f8d1ee3f839ee3f92dee3fb87e77a57d5c94f24fc92f247c90f623fdc8ef237dc8cf76e3ddddddddde1ef22fc8af76e3dddd9b8f7213dc80f7777227ddddb8f6e3ddc1f703decf6fbf31c1f6ebc79fb223c87f72bdc3f4859a10de868c68686ee86868686eafd10be8ee6ce4279a222222371edc7a383f147eb7df99add7ebc1fa057ec13e5a320fc44dc45dc82f47076e3c4d9dc81f3076e3c5dc80f301100707dc0f71fdbef71ff1c7fc71fdbaf71fc67f71fc09f71fdc3f32d190000000219039dedc78ffe0000edc781371e000484126fc51ee8fb7dee8fc57ee8fb75ee8fbc1fa0dfba3f3d796e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x226822866854f88ba3a08a222175e4088aea7ab7dee3fe2b75ea39fa83feae0fab87e447373431476bc4d8d28cb9f314613411832a3c449bf3113347bbd1c0f46fbf311baf41cbd01ef470fca066841fa182509b1a3b5e6608c268230658f88919e622668f77a3a9e8df7e62375e838fa027e919793cd4451c5d84d9dcb8f374a74411772d3c45dc4401c1f703dc7fc71fdbef71ff1c7f6ebdc7f1bbdc7f043dc7f70fcb5444444585844844458445daf00767db8f11161611211616110016f3c5daf0906f3db8f7a7d125c0f96fbe725baf92dfdc5f6f7dd1f70fcdac4416df0e9f996be707070f0f7b9c1b9df4f4fc1babf5074e5a79d43abe6ecfd43abe750eaf9bbc3c3df0666726fb81ee97cb5ee97b89f15fc57ee97b75ee978dbee9781fe89b342cfd0d0b2f36efd0d28cb1f774346e3cdbbf4a34776e3cdd5f722fcd29c82f46e7d1b9f444a4a4aa71bdc0fd713fbb5bffd1b3f40efd72bce4587ba7e57f95de56f959e55f955e54f951e53f94df4eafd14beeafd485eeafd149e4ffbabe4c7915eeafd55538dee07b89ee27f738dedff8f7e35f83be06f9f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x66628c2823065b7a193e906eaf8a309b21a41991e224af988802381e8df7a383f988dd7a0f1e80d7a387e54bb88a1889a15fe22e88628c26c86862200ae07ab7dee3fe2b83eadd7a8efea0cfab87e4571fccc6f545317dcc4f13630fdcc2f3307d2883f772f7c4bcf612e7dc44b5f2cfcaef128bd8494f273c93f21bc440331c1f73fdecf6fbf31c1f6ebc7ef1dbc20f063dcaf70fd16682ac286226856fa181e22497a088a30a32222002b81eadf7e62b75eae0fa8ebea0bfab87e49b375042ffc4d8d0bef34332f7cd044d8ce0460cacf11247cc44d8cc011c1f47d3d1befcc4707d074f405bd1c3f2cd0bcf5346440143342afca1f147243d005110bbf44440057d3d5befcc56ebd47df5707d415f570fc9dd84458584458018444458584480b2f1116161612611616672fc44845bcf176bc2429125f4f96fbe725baf9707dc5f6f7dcaf70fccee6e686668c23065578891fe622008f77a381e8df7e62375e83e7a029e8e1f8f4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0xf0f9c11ea8af0fbbf3e6f0fa53c3ef0fa50bc3eceef2fbc3ee02f0fb3cbe00f0fc03ef1fbc3e20200fdfe3f7ee7fbf7edf7bf7f9297b75efdfb7bf297bc1efdfb95e83f3734343787ccd004c00dbbf31013347bbd1c0f46fbdfbfc46ebd2d1e0f472bc7e668f2fa1a1a1a385e6ddfbba1a1a3b9a3a53b71e88888e17a373e9551c7b81fae27f76b7ffadefeb99fae5795ccd1e1f434343470bcdbbf77434343a4773474a76e3d11111c2f46e7d1b8f6e3e38f703f64bf85be4afd6ebf5bdfd783f5caf321bbf6efdb8f807db9f6efdf7f6efdc2f6efdb8f6e3db9f6efe9bbf70bdbbf7c7db9f6e3df7f757dc2f6e3dc2f6e7dc2f6e7ea87ff927dc0f793e4bf953e4af793dbaf087dbdf793de0f493a809bd3b803b71ee68ee942ece8e2e02ec00fdfb81ee3fb7dee3fb83ee3fe38ff1efb8fedefb8fef07b8fee57966de1f013770076e3d1dcddd1d1b8f101007efdc0f71fdbef71ff1c7fc71fdbaf71fdbdf71fe5ef71fdcaf2a19a3c3e868686926d4e5fbba1a1a1d249b77f4f8fa3b9a3b71e8888928d4e5fa2371edc7c71ee07eb7df0b7e6b75fadefebc1fae579a6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x22226af888b0889a9e022c22222220e69f8b088b308889a5e02ee407bb71ef167b81f3efc31f097c25f167b75e15fd9a3e687b95ee1f9afdcf8377e00ddfa010000373ee2fccfe0ddf802373e00dc7b77ef8f8377e0067fb9901385e0dcfa373ee179022539bee07b9bee27f739bee37b9bf2bfe84dee6fb99e83e222c222222022c2222c2220067f8b33d3e22ce778908b30889090bbcbf1f307fcc55f3087cc07ee4f84bf19fc0de5c64041cef000701073bc0000040cdf000743c41c040ccf420291062703c9bef2c26ebcac8cef71fde0f272bcac44585844444404585844444401b8f1616173bc589c2f161611337c49c2f11101779703e5bef9c9c96ebc24f6f7dd1f70fcc2c444445858450444445858440e84458584ccf141161616f3c4111c2f4a4a4717dc0f717dbefcc717dbaf717ccbf717c23fd70fcccc4444445844445c45cef11111111173bc458445841d001c0f06fbc301c1f080fc2c0caf71fdc3f26f9980a1801b77e8f0fa41babe868609206ddf9880802381e8df7a383efdfe2375e8defa3c1e8e5793a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x1bfe504ee87880bc1383bbefe4442f04ee8780bb909ee2ee77a39371ee9424ce0fb81ee3fb7dee3fe38fedd7b8ff6e3f9bdee3fbc1ee3fb95e712222c222202c2c2c22222200dc78b0b0b0b0b79e2c122c22224c22202672e07cb7df2e0fce4b75edcfb7bee8fb87e5c6cce5f8b0b0b0b39de6ef8b088888b08848888888801b7e2226af8908880bc3e41fce4ba9f2df7ce4b75e16fb7bee57b87e626c22c2c2222220222c2c222edf80371e2c2c2c2c2de78bb7e120dc7888b090888099cb81f2f67c9b9f392dd7b73edefba3ee1f997dc781b7e000040400dc78371e0dc7800380373e0dc7b9b1e0eaf8039a7e04dc7b85e4040ee417b8dee07ba3ee27ba3fce8ff3a3edff859edefba3ee579e588888888b8888b08889b5e22022ee00e07837de18180dd78581b3ee3fb87e3ce222222c22de78b008888888b79e2c0e6c78888b0b9de2ce2222de78b00bb903ef4edc7b83ee07b93edf7b93f8e4fb75ee4fdb93e6bfb95ee1f9cb8888888b088888b88888b0888b0b888b3b80381e0df786060375e1606b7b8fee1f909 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x2222c2222c022c2c222222007178b0b0b0b0b79e2c122c222c2422202672ea7cb7df2e0fce4b75edcfb7bee57b87e5c78bc1bbf0000202006e3c1bbf00003806e7c1bbf270bc1d5f007387db8f20232033757dc6f703dd2f713dd2feee74bdbff74bdbdf74bdccf37d11611111116011111111100387c448584485845cef0177995be5bef99fbe725baf727dbdfa1fdc3f2831385e4444e707914385e4444430de7844891001403e6ff890090def0f8c6439ff0df7c64375e187b7bf0f07c395e5c281018280287dfca08420a1c2f01441822a0891273bcdd4f36fbcf0dbaf56f7cdc1f3783cdcaf2651111114385e450e178931114080931001377e20026630f77c381f0df7c64375e970f07c395e4b2c2c2c2c2c2c2ed78b13385ee5f8b088b088b08b134888888880377e2222422202672f77cb9ff2df7ce4b75e17fb7bee17bc1e65777eddfb71f00fb73eddfbefeddfb85eddfb71edc7b73eddfd377ee17b77ef8fb73edc7befeeafb85edc7b85edcfb85edcfd510bee37b81ef27b89f2a7f3c9edff85dedefbc9ef07a3f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0x11443d50ff02076e3dddf7f11171377dfc0581db8f7777727743c1db8f5700072076e3dde1ef37073bdc1f703dc7f7b3dc7f713dc7fc71fdbaf71fedc7f39bdc7f733d09c3bd5d0df433d0bf42bdd09f423ddd0f41fd06f417d04f740fdd02f777777407ddb8f76e3ddce1f6e3ddcd3f77770bddb8f3ffcfef7777263c8bf22bde9cfcf6e3cfaf71bdc0f713dc4fee71bdbff0cfecf5f397dcaf733d5ec44500f11173bc45bcf1673bde9f01173bc45cef11116f3c581cfff173bc45cef73bdc4d2f117177227ddf9f76e3e2af7e3dc9f83fdc9f843dc9f80fdc9fb727cf4f8cfe06f457999999cef6966667a7d9bcf696e3cfef67a7d9cef73bdd0f673bd9d0f67e7c97f8abdf8f79be0ff79be10f79be03f0cbee33f81bcd1fef88b903b71ee2240ee7e7b88b9b5eeeee2240edc78bb93deeeeedc7b83ee07b8fedf7b8ff8e3fb75ee3f9f7ee3fdb8fe797b8fee1f9b0c0ce04000000c0c4040e77b71e7d78003033b9371e00c0c4040ee77bd3b71eee0fb81ee8fb7dee8fe3a3edd7ba3e7cf863f6e8fb87e6afe3c001c9f00727c0f7f727cf6f202707dbcf707c1cef0727c000001c9f0727c9c7f3d7c9c9f078bc1c9f00727dc9f71fc0d1f2727dd1f79bc001c9f0727dc9f3d3c809c9f747cf3f078bdc7f71fc88f2727dd1f707dc7f85bdc7f3cbdc7f72bdc7f91fd8e78fb71ee4f9e1e77f9dde76fb93edef9d9e75f9d5e74fb83e747b83edc7bd3ee4fbbfee4fb93ee4fb93ee4f9cfe7379cbee8fbcdee4fbbfee4fbbfee4fb93ee4fb7beeff9bde6b79a1ee8fbd5ef37b93ee4f99de657ba3eebf9c9f327b93eeffc2de4b790fee8fb83edef9c7ee57c1df35fb8c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0x44445845c4451bf1111116111423c444444589bf3007bbc1c0f06fbc301baf0b03b3dcaf70fc96c44451af111173bc5c44444518f111161116f3c0444507f1111111623bde1f007bbc1ebf06fbc301baf0b03dfdcaf70fcc0d8585858585859cef467c589c2f16161616161616166f3c581d0f161111110041bc4444844405e1f26be5eef97afe5bef9c96ebc35fb72bdc3f397111463c445cef171173bc444445bcf1607417c5cef11673bdc4d4f1116f3c59cef7a7c05dc8df77e7ddb8f7afdf4f727deff727f1c9f6ebdc9fb727cf6f82bdfff413999999cef45fd9d0f666666f3da5b8f413d99cef6743d9bcf6967e7c99f7afdf4f79bdeff79bf1e6f6ebc34fb82bdfff30316f0000743c40001c041cef00010010457c002404114f701044fd080a441b8f2703c9bef2c26ebcac8ebf71fdc3f2707cc1c4444d5f111173bc445cef11611111161011140fc444444588cf3007bbc1d4f06fbc301baf0b03abdcaf783caec808002b8000008225e001202e02088fa101488371e4e07937de584dd79591cfee3fb87e4e57930 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 8 0x377e0957800010100377edc7a53e0dc78371e000e0e9478377e4e178371e0dc7b73ee0404067f903b949ee37b81ee8fb89ee8fb8dee8ff3a3edff86fedefba3ee67a0b888888b08b79e2ce77bd3e022222222de78b03a51e2c222c2e778b3888b39de2de78b39def4f80bb947ef4edc7b83ee07b93edf7b93f8e4fb75ee4fdb93e93fb95ee1fa198888888b08b08a21e222937888b9de2222de788b024be2222222c4af980381e0df78383e180dd78581e3ee57b87e5be292788888b9de22ee77888888888b00888a1be22226ff8888b129ef0f806039fe0df7860375e160787b95ee1f967a47ec91788b08a43e2c907a3fe26af8888a3be2c28df8b79e28c7822de2222222087fa19e222280780bc7e4e7927ef1f9fbf98e0fb9fef67b7dee0fb75e1b7d9f1e77fbe1ee1fa35888888b08888a17e22228f7888888b0888b79e22c02497a00381e0df7860375e0e0f8581ddee57b87e51e222e77888b9de222e7788b38888a3be2222222c2222285788888888b0923e600e0f83e9e0df7860383e16076fb95ee1f983888b0888b3008b088888880213e2c222cc42c22c22e778088b79ee77a33e008e7bbcba9f2df7ce4b75f2e0fb93edefb95ee1f995 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_112 : wideChunk book at2 at3 0 112 8 0x377e0ddf8371e09579a77e0ddf9377ee17be3e0ddf8377e0009d78377edcf90377e40ddf800049800215e04040ddf90377e66567b85ee37b85f007b85ee27f7385ee37883edefb85ee67a4f939f2222236efdc2f8222224384b7c9bbf227427ca1d0f24e3e09121c2f26e7d37f4dbe0910a9f870bc935fa4d3dc6f753dc4f713fb9c6f6ffc40f6f7dc6f71bdcaf733d0f6efc1bbf06e3c1bbf06e7c1bbf270bc1bbf00004cfc01bbf36efdc2f2000003000423c0808080cca8f70be04f70bdc0f70bdc4fee70bdbff0ffedc2f733cf6eefc1bbf06e3c0dbf06e7c1bbf3a06efc1bbf000006efc809bbf90000300040fc0808080ccb1f70be04f70bdd4f70bdc4fee70bdbff0fbdbdf70bdccf3c732f0004c7c1b8f06efc0080801b8f6e3c1b8f0706e3c01b8f740bc081b8f06e7c1bbf7407ddd5f270bc1b8f20207729fdc6f703dd1f713dd1fe747d30f747dbff0efdbdf747dccf47bbbf0717c00000080801b9f06e3dd2ff06efc1b8f6e3c01c001c0808081dca6f71bdc0f747f9d1f713dd1fe747dbff0ebdbdf747dccf35b9a25de8686896f9b77e86ee90a799b77f48ee6880fbb71e8e88dcfa385e8dcfa22255485e9494dc794bee37b81fae27f76b7ffadefea59fae679ceb3397e2c2ce77a57e2c4ce17b97e2c22222222c022222220095788889088b00aacb83f2e7fcb7df3931efb71edefb95ee1f98d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_120 : wideChunk book at2 at3 0 120 8 0xcd1e7f434346f3cd90d1d214f3436efe91bcf36efe9f1f43a477347dfdd91d11b9f46f3d191112a92929b8f7a7dc1f703f5bef83bf35bafd6f7f549fd783cf9600006e3c1bbf0020200060604060076e3c0801b9f06efc9d0f3757c9c2f06e3c8081129c1f703dd1f7b3dd1fc747e0bf747dbafd6f7dd1f733ce6eefc1c5f000000202006e3dbbf7c7c1b8f06e7c1b8f7523c1bbf26e7dc2f06e3c1b8f6e3c001c001c0808081dcb4f71bdc0f747f9d1f713dd1fe747dbff11bdbdf747dccf447111114143a1e4ddfc1111379e486de7913943a1e4dc7c1424385e4dcfc12254385e4dc7b71e52fb8dee07be7ee27be7fcf9fb7ffadefbe7ee37be7ee679eaddfb77e009f780377e49cf810377e0997800180371e0a3f8373e12ddfa8de496f8377e4e178377e00877810101019961ee17b81ee17b89ee17b8dfdce17b7fe22fb7bee17b99e8ce7bedc7801010000371e0ddf80200038100373e0ddf93a1e0eaf9385e0dc790102215fee37b81ee8fb89ee8ff3a3ee37ba3edff889edefba3ee679d3a2fb77ea27838be0dcf8255ea1fa85ea0fa81e0ddf927fee17be3e06df827de009efb71e009d790267e4e8780263e00097780021be86781010103cbe59f95dfdce37b9fee27b89fdce37b7fe21fb7bee57b99ea5f77edcf901000000373e0ddfa0000373e09e7a17e04040404e178373e4e178373e8856fb9bee07b9bee27f739bedffb9bee37885edefb9bee679cb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_128 : wideChunk book at2 at3 0 128 8 0x181880a418001b8f00606efdb8f7c7c8db9f29073bdb8f297c001b8f067026e3c18181890a41929291b8f4a707dc0f747dbef747f1d1f6ebdd1f53bf5bdf747dcaf413999999bcf6966667a7d9bcf73bca5f96efdcbf6673bd9d0f66f3da5b9faa937dc0f79bdbef79be2bf79bdbaf537de0f793dbdf333333332ddfcbadf2eb7b83f2e5fcccbcdf2ddfb73ee5fbafeeb7ba3ee37badef37ca7f32e4fcbe7f2eb7bcdf2effb77ee2fbadee2fbadeebfcbb9fbae6fbafefefbe7ef27bfbf06fb77efefa5a88b0b088888808b0b0b0888880371e2c2c2e778b1385e2c22289789385e22202ef2e07cb7df39392dd7895edefba3ee1f985888888b0b08a088888b0b0b79e206e9fd088b9de2c288f8a08b0b08822385e94948e2fb81ee2fb7df98e2fb75ee2fa99ee2f893fae1f9b1c0000ddf90100403e000600dc78297e0dcf84b77efe793a1e0ddf9385e0ddf80221e0404040665b7b85ee07b85ee27b85ee37f7385edff891edefb85ee679f1ddf88300377e00e2f8003a95e004ddf80830800000100403e222f3f88000100121fe5af96139fe4f679389e584dd788fedef9399e68e4de7891011088a090b79e02c44450650e8781377e50040404ddf99003abf0ea7c3d9f0e27c64375e8defc383f0e67977 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_136 : wideChunk book at2 at3 0 136 8 0x111155bc4458585bcf103111116161143a111616144fc5284585845051c2f4a4a4717dc0f717dbefcc717dbaf717d55f717c52fd70fcd5c44444458444440444c444444cc01eef0753c1bef0c06ebc1bdf0553d1e0f1e76672fc444444499c2f116111616611161111611006efc444484458058ce65cf97d3e673f9c9973c4ff6f7dc2f783cb9c4444444444604484444458801eef0753c1bef0c06ebc1bdf0707e1e0f1cf1116611611011166116672fc58584580153f111612111110054bc4405125c0f9707e72550f96ebdc5f6f7dcaf70fcb9d4bc0181800008080181bbf6e3df1f006efc1b8f0206e3c9b9f06e3c1b8f0606063a876fc01db8f026e3c08080cdd5f707dc0f747dc4f747d51f747f1d1f6ebdd2f6f7dd1f72bd1acaa1f33332ddfcbadf2eb7b83f2e5fccbafeebfcbcdf2ddfcbcdeeb7ba3f05fbadef37ca7f32e4fbcdf2f9fcbadef37bfbeddfcbadf2eb7baff2ee7eeb9bef57cbb9ef9fbc9eddfbfbe92a222222c22de78b008b08888b0b79e2c0ea478888b0b9de2ce222c2de78b00bb971ef4edc7b83ee07b93edf7b93f8e4fb75ee4fdb93ea7fb95ee1f9d7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_144 : wideChunk book at2 at3 0 144 8 0x44444459bcf0111111116f3c580937f1116116f3c5a044405102495af6efdd4f6efdbef6eff1bbf6ebdc5f6f7dbbf707e3ff70fccee666666f3d9cbf9666666f3da5bbf4dbd99cef670bd9daf670bd9f9f2ebdd7f753dd7f6fbf31d7f6ebc57f6f7e3ff70fcc0c4c8844800935f1102021120256bc5108a61d4f86fbe321baf8567d5bdf8707e232f21f8188ca40000018188c81d5fa4d3c001819d1cf02a006062420476bd29291c1f753f5befccd6ebf558fd6f7f632f2db667a7c458445859bcf12611116611162743c44444440133f11146fc4844405e1f2e7e5ebf97afe5eff9c96ebc56fb82bdfff3232000121121200000104e8790480022de10de7814800401034aafeee40ab7badef5fbadef7fbadf8eb7b75e2afb7bef9fb87eeb7b9fe6b222c2c2c22222022c2c22222200dc78b0b0b9de2c4ce17b97e2c2228af893385e22202ef2e07cb7df39392dd78a9edefba3ee1f99bccccabfb3379ed2ce5fb333379ece17b77ef8fb3229ece17b3b5ece17b553afee07bafedf7e63afedd78a7edefbc9ee1f985 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_152 : wideChunk book at2 at3 0 152 8 0x11385e4444eb0f909311110448844880127fe004b07a41e42420202f0f983ef0fabff190e7fc37df190dd78bfedefc395f0e57996b3397e2c2c2c2ce77abde2c222cc22c22c12222222200aef888a3fe2422202f0fab9f392e7fcb7df392dd78bdedefb95f04f991b0888b0930888888808888888027be222de78808880bbce4b9ff2df7cb83f2dd7b93edefcbbee1f93d88b0b0b088b08808b3397e2c222222009e78b0b0b9de2c4e178b0b08a3de2422202f0f981f2e07cb7df39392dd78b7edefb95ee1f9a58888b0b08b308930888b0b088890373e2c2c2222422c2c2ed78b08930a24b81f2df7ce4bddf2dd78b5edefb9bf44f9758888888b379e2de78b3b5ee5f80888888b0b79e2c069df888b9de22e778b2088b3b5e2de78b3b5ee5f80a217de0dc7a538beea7b8bedf7b93f8e2fb75ee2fb7bee2fab7ee57b87e8eecce5f88b3397e22cc22c2c4c2c222cc222c4e8788888b0880275e2228ef89088b00b3cbe5efcbd7f3057cb7df3930578b1edefc15f2cf9b788b0b0b08888b008b0b08888880271e2c2c2ce77a33e2c4e178b088b39de2422202ef2ea7cb7df39392dd7b93edefb95ee1f991 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_160 : wideChunk book at2 at3 0 160 8 0xc0c00ddf8000377e404ddf8030377eddfbe3e0dc78303031d0302a7e000404ddf8377e0092f810101019991ee17b81ee17ae1ee17b7df98e17b75e327b7bee17b99e83e22c2c2222224c22c2c22222200dc78b0b0b0b0bb5e2c22224c22202672e07cb7df345fce4b75ee97b7bee8fcbde5b6c2c2cb6fad5e2c4ce17b97e2c222cc22c22c12222222200b7f888a47e2422202f0f98ff392e7fcbdbf392dd78c7edefb95ee1f99bcccccce5fb79ed2cccccde7b4b77eb77b3249e917b385ecde7b4b411e637bafee07bafef6fe63afedd78c5edefb95ee1f9858adbe22222c2ee778888888b088b00888a87e2290f888a35e222222cf0f987ef0fad9e180e7f837de180dd780c3e0b5fb95ee1f99db32d5e2c2c2c4cb0fabde2c222cc22c22c12222222200a17888a43e24222c02f0fad3f392e7fcb7df392dd7ad1edefb95ee1f995888888b79e2cde78b79e2ce77bd3e0222222de78b0b79e2c0ea0f888b9de2c2e778b388b79e2c2de78b39deb3f80bbf3ee617bd3acdee0fba9ee4fb7dee4fe393edd7b93e307b93eb2fb95ee1fa69ccccccde7b22ff2cccccde7b4a95ea07b339dec707b379ecb27cb3f3eb1fb83eea7bd9edf7e6383edd7ac5edefb95ee1f985 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_168 : wideChunk book at2 at3 0 168 1 0xb0b088b088b08808b3397e2c2c2c2e778b1385e2c2cc2222200a5f888a4de2422202f0f993f2e07ce4b7df392dd78cbedefb95ee1f9a9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 169 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104)) (appendSafe (wideChunkSafe sound3 g2_112) (wideChunkSafe sound3 g2_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_128) (wideChunkSafe sound3 g2_136)) (appendSafe (wideChunkSafe sound3 g2_144) (wideChunkSafe sound3 g2_152))) (appendSafe (wideChunkSafe sound3 g2_160) (wideChunkSafe sound3 g2_168))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 169
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x385ee17ba3e2a7b9bee178a7e297ba7ef27b85ee9fbafee178a3ee8fba3ee6fb85ef9fba3ee9fb85ef27ba7eebfb85eff7bc9e287b9bee8f89fee97ba3eff7bcdee9feba7ee6fba7eebfb9beee7ee845fa1c7ec27ee0fb81f107b7df99107b75e057b7bf107bc1f107b95ed573309dec26fb333379ed2cc267b3bfeccccde7b93f2e4f897ecee7b3bfe257893ec12fb3091e23fb3a3eff7bcdede7b4b073e10fb83ee07bd9edf7e666383edd7813edefb95ee1fa3bcccccee7b397ecce5fbb3ed2ccccee7bd3f28fb397eccecfb38bedcf88deceffb97f06fb397ecc22fbc5eed7eb39bef27b3b9eecfbb9f03fb8bedbafe7b81efe7b7df98fe7b83efe7caff06780fee57b87ea2e666665c5f974fe5d6f75fe5cbf75fe0df99996efe5d6f70bde4f75bdd7f972fdd7f837e6444f974fe5d6f75fe443f6efdc5f737ddcf75ff75d6f75fdc5f10be02f703e02f6fbf3202f6ebc06f6f7e20f783e02f72bd5666666773d9cbf6672fdbcf696666773d9cbf66767d9cdf6e7deaf677fd9dff66107d9cdf6767e13f6773dd9f6737ddcf75ff75fcf703dfcf6fbf31fcf707dfcf80fc05f6f7e3cf70fd22c0fa87fc3ff917e08f83bc3efd823f5d7f823dcbfd87ff5d2fd74bf5d2f0f7f5d7f74bdfef0f3c3bfd0ebe0ef74bf439fd0e3e1ff77ff77775d7fd773f420f07fdc1f703decf6fbf31c1f6ebc04f6f7dcaf783dcaf72bd5aeff41b786be1a7867e197863e187b97e17f85dfa16fe859fae97e857ee97b97fae97eba5e157853e147e84fe137bbfee9784be127847ee97e845e10febb9faee7eeeee841e0ffb83ee07bd9edf7e6383edd783de0ef807e017b95ee1fae4e7bd5e0df835e0cf831e0bfb7be0b7d82be0a7827ee0f825ee57c19e08fc19f0afc19edefc2bf1bf821e07f81df1e781bf0afc6ff067819e05fdc2bedef815e04fc79ee57811ee0fc19f227c19e03f80de02fc79f36fc19ee0f809edef807e017803ee57801ee0fb3d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x672fd9e9f6666666f3da599dcf677fde2f223d9cbf747de4f677fd9dcf773d99bcf69727c7df6678bd9d1f66f3da5a1ff0b3dc1f703dfafc7ebdbef7ebf1faf6ebc11f6f7dcaf70fd20ef3dbcf6f3dbcf6f3dbcf76fdbcf76fdfdf6f3dcbf6efdbcf6f3dbcf6f3dfdf6f3ddaf72fe07f6efdd1f1f3dbcf6f3de2f6f3ddbf7f7dbcf77fdf3f6f3ddbf767ddbf81fdbcf773dbbf767f75bbf75fdd1f79bc87f21bdc1f703e3af6fbe3afc8ebdbaf833dbdf8ebc85f72bdc3f6df333332ddfcba7f2eb7baff2e5fccccb77edcfb85ef8fbc9f32307cba7f2eb7baff2427b77ee2fbadee6fbadeebfcbb9fbaeb7bafee2f907f017b81f017b7df99017b75e087b7bf107b87f017b95e9c377ee5fb77ee5fb77e417b77ef8fb93e40fb73eddf901eddfb85eddfb93f357b93eeffb73eee7b77ee5fba5e3ffb77ee5fb93e3f7b93e3efb73ef57b77eff7ba3e3e7b77eff7b85ef8fbc9edcfb93e2ffbe7ee17b93ee17b73ee17b73ee97ba5e157b83ee07c77ef67c77ee27e6477edd781fedefc77ee67bbff7ef8f8f5e3cf8f1e3bf8ede3afbc9e3a78e7e397bd5eff78e3eff7bd5e37f8bde2b7bc9e25fbc9e237bc9ef5787be14f851ee37b81ee27b89fdce37b7fe077b7bee57b99e89f33397ec387b333379ed2cce5fbbff06fb3bfeccccde7b4b93e37fbc5e377b397ee8fbc9eceffb3bfeee7bc5ece8fb379ec22fcb075e13fb83ee07bf5edf7bf5ee0fbf5f8fd7c7be067b7bee57b87e9d76fb9def178d9e35f8d5e34fbc5e3478cfef17bfbe3378cbe3278c7e3178c3ef17bbfef17bc5ef17bc5ef17bc5efefbc5eeff8c1e2ff8bdef17bbfef17bc5e2afbbfe27f891e23fbc5ef17bc5f03fbc5eeff8bbe2e7889e20fc1de127847f077871e2df8b5ee0fb81ef67b7df98e0fb75e05fd8b3e2c7b95ee1fbcfccc2bfb397eccccde7b4b33bfece5fb333379eedfcbe7e2b7b3b9ece5fba5ef27b04beccf178abeeffba5ecde7bb5f2ce97ba5ee0fb81f0afb7df0afe6642bedd7c2bedefb95ee1fa41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 8 0x18a5f72fca4f67a7d9dcf61c3ca3f28bca1f283d9cbf27fc9ef793e0df6137d9989df77fd9899f6f3d893f924bd99999bcf69207c79f661b3c6bf6153d9bcf6960ffc35fcc707dcff7b3dbefcc707dbaf06bdbdf72bdc3f57399999cbf773dbcf69666666773d9cbf6f3da5b9f1e3d999dcf6273c6af6737d9bcf6966f3e07f6773e5d7f626fe45f0d3dfcf703dfcf6fbf31fcf6ebdfcf707c19f6f7dcaf70fd1be72fd9cbf677fd870f76bc9af672fdc2f793d9cbf672fd99899f672fddcf6f3d9cbf96237d999a34f6f3da5bbf1dfd9869f670bd9bcf672fe59cbf823c33f75fdc1f75fdf4f75fdbefcc75fdc1f063dbdf72bdc3f547bcf6f3dbcf6f3dbcf6f3ddaf72fe07f6efc8cf6f3dbcf6f3dbcf76fddaf76fdfdf6f3dcbf6efc80f1dbdbcf6f3de2f1a3dbcf76fdfdf6f3c98f14fdbcf767dd9f76fe07f6f3ddcf25fc96f717dbcf83bc2ff6efdd7f257c94f707dd4f7b3dbefcc707dbaf05fdbdf707dc1f72bdc3f6f39cbf672fd9dff672fd9dcf672fdc2f793d9cbf666624fd99cbf76bdcbf81fdb9f666666f3da5bbf1d7d9867f614bd9bcf6960fbc2ef75fdeef75fdc0f75fdbefcc75fdbaf05bedcaf70fd29cccc925f32ddfb73ee17be3eebfccccb77edcfba7ee17bc9eeb7baff2e5fbaff06fcc8c5f2e9fbc9f2eb7baff248fb8bf2e9fcbadeebfcbb9eebf921fbaeb7bafee2f91ff017b81f017b7df99017b75e0afb7bf107b87f017b83eb4b397ece5fb3bfec26fb3b9ece5f91df09fb397ecccccc46f919ece17be3eebfb333379ed2ddf8e9ecc30fb385ecde7b4b411e16fbddef77b83eea7bd9edf7e6383edd7829edefb95ef07a4fc45fb3333bfece5fb3379ed2ccee7bb9eceffb379eceffcb93e3f7b33c5eeffb3a3eccee7b397ede7bfbeed7c6df2ebfb93e457b79ed2dbae0fb81efd7bd9efd7e3f5e44fbf5edd7c19edefb95ee1fa79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_24 : wideChunk book at1 at2 0 24 2 0xce5fb97ecccce5fb79ed2cc45fb33379ed2ddf905eceffb151ecee7b469ee5fcc5ede7bfbece5fcbafeddf94fecc36fb385ecde7b4b081e1bfbafee07bafedf7bafee0fe63afedd7839edefb95ee1fa79ccc4efbbfeccde7b4b3333bfece5fb3379ed2e4f8f5eccf17b3a3eccee7b397ede7bfbed1b7cbafec537b79ed2d0ff86dee0fb81efd7b7defd7e3f5ee0fbf5edd7837edefb95ee1fa41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 26 := (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (appendSafe (wideChunkSafe sound2 g1_16) (wideChunkSafe sound2 g1_24)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 26
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0xcfc1be0c782fe0b782be0a7827e097823e08781ff227c6fe077c6fe06f819e05fc89e057813e04780fe037cd9e02f809e01f805e00fb83ee07bd9edf7e6383edd7801edefb95ee1fa41 = true := by decide +kernel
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
def shortCode (s : Nat) : Nat := if s % 16 = 15 then (s >>> 4) % 512 else 170 + s % 16
def shortTail (s : Nat) : Nat := if s % 16 = 15 then s >>> 13 else s >>> 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wideEdges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := shortCode s
    let tail := shortTail s
    if code < 170 then
      decide (next code = some t) && wideEdges book next width ts tail
    else packedHint t (book.symbols[code-170]?.getD 0) && wideEdges book next width ts tail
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
def book : Codebook := ⟨[],#[0xb,0x7,0x13,0x23,0x83,0x43,0x1b,0x203,0x103,0xf,0x33,0x17,0x1c30828,0x143,0x2b,0x283,0x1f75c10,0x53,0x113,0x3451c30,0x4b,0xf14184,0xa3,0x8b,0x93,0xf35c10,0x1a28010,0x27,0x10b,0x107,0x1f75c30,0xb28288,0x3492088,0x1e38f34,0x2f,0xf39e58,0x213,0x1e38f14,0x831c50,0xf34984,0x123,0x183,0x223,0x47,0x87,0x63,0xf349a4,0xb28830,0x5b,0x935c10,0xf35c30,0x1f,0x20b,0x403,0x1e38f1c,0xf31c50,0x186088,0x828218,0x3acb084,0x3edb450,0x4f,0xb28218,0x3b,0xb28010,0x3acb0c4,0x31,0x11b,0x3492084,0x186090,0x38eba4,0x29,0xf35c50,0x3edb410,0xb3,0x10f,0x9b,0x153,0x115c30,0x2babac8,0x8f,0x243,0x228830,0x3edb490,0xc3,0x28a084,0x935c30,0x2f93450,0xab,0x19,0x25,0x49,0x57,0x12b,0x207,0x117490,0x73,0x91,0x15,0x986088,0xb29ac8,0x1e38f10,0x28abac8,0x89,0x1a1,0x1a3,0x303,0xf10084,0x85,0x99,0xa7,0x133,0x14b,0x15b,0x251,0x928218,0x934f38,0x986090,0x9a6b88,0x127,0x129,0x1975c10,0x1f51c30,0x1f55c10,0x51,0x95,0xb1,0x117,0x828288,0x1e38f18,0x3ed9c30,0x6b,0x163,0x3ed9c50,0x3fd7410,0x37,0x45,0x97,0x249,0x928288,0x986ba8,0x1c53490,0x35,0xd1,0x147,0x191,0x28aba4,0xf1c388,0x2b8a084,0x2f9f410,0x3cb2884,0x3ed9c10,0x61,0xa1,0xa9,0xb7,0xe1,0x109,0x121,0x125,0x131,0x149,0x151,0x189,0x233,0x261,0x293,0x2a1,0x2a3,0x115c50,0x218f30,0x31cf30,0x31cf38,0x38eba8,0x9a6ba8,0xbabac8,0xf1c38c,0x2b8f084,0x2f9f450,0x3fdb410,0x3ff7cb0,0xa5,0xc9,0x111,0x137,0x13b,0x173,0x18b,0x1b3,0x1c1,0x229,0x11c30,0x38eb84,0x38f084,0xf15c30,0x1c30f1c,0x20abac8,0x28aab8c]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def dict : Array Nat := #[0xff00ff,0x55555555,0xffffffff,0x551100005511,0x555500005500,0x555500005555,0xffff0000ffff,0x55005500550055,0xcc00cc00cc00cc,0xff00ff00000000,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x1111111111001100,0x1111111111111111,0x2222222222222222,0x3333333300000000,0x3333333333333333,0x3333333333ff33ff,0x33333333ffffffff,0x33ff33ff33ff33ff,0x4444444444444444,0x5500550055005500,0x5500550055555555,0x5511551155115511,0x5555000055550000,0x5555555555005500,0x5555555555555555,0x7777777777777777,0x8888888888888888,0xaaaaaaaaaaffaaff,0xaaaaffffaaaaffff,0xaaeeaaeeaaeeaaee,0xaaffaaffaaaaaaaa,0xaaffaaffaaffaaff,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbbbbbbbb,0xcc00cc00cc00cc00,0xcccccccc00000000,0xcccccccccc00cc00,0xccccccccffffffff,0xdddddddddddddddd,0xeeeeeeeeeeeeeeee,0xeeeeeeeeeeffeeff,0xff00ff00ffffffff,0xff33ff33ff00ff00,0xff33ff33ff33ff33,0xffaaffaaffaaffaa,0xffffaaaaffffaaaa,0xffffaaaaffffaaff,0xffffaaeeffffaaee,0xffffffffaaaaaaaa,0xffffffffff00ff00]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at0 := widePageBank dict 12 1 8 #[0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at1 := widePageBank dict 11 18 14 #[0xcfff0bf97fefff77feaff0ff837e1ef8bfe2f78cee47f91f66ff9bfa,0xd3fe6ff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at2 := widePageBank dict 10 110 20 #[0x95bfebdbfa016fe75bfaa9bfa015fe029fe6cbfd6d1fdd1bfa99bfa6d9ba95bfa6d6fa6d5faa5bfa,0x443fd44bfdd11f6cd1f6450f6c11b6bd1f6b91f644ff6911f6011fdd1bfe99bfecdbfac1bba019be,0x94ceebccee74ceea8ceed11fe991f6cd1fe010fec11be951f6bd1fe02efe751f6a91f600ffe024fe,0x9fe022fe2c7bd98bdeccbde2cadec0b9e74bdea8bde2c9de88bde2c79dd0cee98ceeccceec0cae,0xa837ea037ed07be987becc7be947bebc7be747bea87be01fbed0bde00afec0bbe94bdebcbdea8bfe,0xc2abbaa5f700efed037e9837ecc37ec03be943fe02cfea83fe028fec033e9437ebc37eb037e7437e,0x27f7001fe013fe002fed30bfc26bf006bed25dfc25bf014febe5df008fe01cfed2aff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at3 := widePageBank dict 9 170 26 #[0x1b27f746d1fd01b43f706d1b901946f40591fd02e6ff40551f50003bf409dbf201b6be8001afad256f6a56d9ba95b5b680a56fa,0xd256f7b095bba02566f806d4fdbe56f680956ded2a6feaa95bf202a5be80c29bad1b2f7406cafdc1b2ee4064bbd0162f740a4bfd,0x2d475808d1f6d3046db0450b6c2e46db044fb203447f40cd1fd03046f40bd1fd02a47d409dbf60006bf806d3fdd306eeb099bba,0xbe547580448fd030bafb4a91f6c2a46c80c0fbad110df70443bda910fd7444bddc112ef6f44bdda912fd403cbfd02247f40014fd,0xd25333b094caebe5333b4a8ceec2a32aaa94ce601107f40442fd000b7780023fed3046fb0991b603042f80446bdd25475b0951b6,0xc0b2678080bde0202f6aa88bda022277a62c79dccb1e74b2879d74b1e76a2c79d2c91e7622c79d01f2e7409cce6d3032bb098cae,0xe2ff40c09be00083f80020fa0258b780aa2fad0b1e7652c79dbcb1e76a2c7bd01f2ef4084bdec262e7b02ca9e00b1a770a8b9a,0xd251e780507bdbe51e780207bdd2a1efaa947b60257ef809cbd600087fb4c0b9e0302af802c6bdc252e7b4a8bdec2a2eeaa94bd6,0xd250d7b0943be0140ff40c2cbed2a0dfb0a83baaa50fd80383fd030a2fb09433ebe50d7b0b033ec2a0ceaa94376c280cf809c7b6,0x251af80d14de03052f80bd4de02523780a81fed30aaec0a86bad2a975c0a94f60343bf80c0eba0253bd809c376d300cfb09833e,0x4bd8001efe0007be80c27b703006f80c13be0341af80986be025077b4c259f]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at4 := widePageBank dict 8 121 32 #[0x68bddd306cb990306cab9030a4bb90306c9b900081bf9000691fd000b5bddd306d1b90306d0b9030b9bb9000018fd000d0efd000c0eb90256dada00095ada,0x34c11bd034a91f5030a91b10309dbb2000c1aba0306d3b900095aded3095b9a0346d4dd0306d4b9000654bd000594dd000a9afad2a95bd202a6d4f102a956d2,0x25446b502a441f5d30a91b202a446b1d304433dc2a443b1d3044b9dd2a44bd5c2a44bb10303cbb902a891f1000d14dd000c14bd000bd4dd000a94f5030b5196,0x3280b9a0212c79d0202c79d0202c799aa22c7990309cca6d3094c8ed30a8caad2a94cc6000791fd000791f9030441bd000c2d9e034446bd026446b5d3095196,0x3438bdd03038bb9000c20ba000ca0ba000818f902a962d20272c795d2a2c79daa52c7950257cb9d0005cbdd0262c69d00b2869d02a2c69900b2469d03080b9a,0x30503bdd30a833ad2a9435602a503f5030383b90345079d02f5079d0252079dd2a9479602a507b50007d4bd0309cb960342c69d0252c69dd30a8b9a02a2c6b9,0x349469e000501dd034c149e000506bd000a9efa030a81ba034a86ba02a941d6034a94d6000381fd034c0eba000386b903494ed60309c336d309431e0345035d,0xc5eba000adefa000c12b6000c1eba0009c6b6000181bd00095ede00095eda0309419e]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at5 := widePageBank dict 7 46 38 #[0x30a9106c40d2a446b1d30a912e440034c149d000d2a53540d30a91b1000c256a680000694dd034c1b52640d2a6d4d1000a965344003068b99000c1a46e40030b5b9900003062e40034c0eb9,0x1e3be40030381b9000d0e1ae40d305031d034a941e5400272c695034a8b1a640d3038b9900003262e400202c69900080b12640031791b9000ade47c40030791b90349511a54002a791f1,0x1e16e40000c6bba00001e37e40000786b9000c657a68002b95ed2000c257a6800251819d00001e53740000794d9000c14067400345069d000a8606e4002a501d5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at6 := widePageBank dict 6 9 26 #[0xac5b903136e657859995e1a67179499ade5347079499c6b46c7069499]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at7 := widePageBank dict 5 1 25 #[0x1e50598]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def at8 (_ : Nat) : Option State := none
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound8 : ∀ i t, at8 i = some t → ¬Possible full target t := noNext
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g7_0 : wideChunk book at7 at8 0 0 1 0x75f80c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe7 : SafeN at7 0 1 := (wideChunkSafe sound8 g7_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound7 : ∀ j t, at7 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 1
  · exact safe7 j (Nat.zero_le _) hj t get
  · simp [at7,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_0 : wideChunk book at6 at7 0 0 8 0x217e037afc01e06400605e00f03581780e801001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g6_8 : wideChunk book at6 at7 0 8 1 0x75f80c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe6 : SafeN at6 0 9 := (appendSafe (wideChunkSafe sound7 g6_0) (wideChunkSafe sound7 g6_8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound6 : ∀ j t, at6 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 9
  · exact safe6 j (Nat.zero_le _) hj t get
  · simp [at6,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_0 : wideChunk book at5 at6 0 0 8 0x803c80940404d04840040ec42402406b2bc0cc0c600a00060474385f817 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_8 : wideChunk book at5 at6 0 8 8 0x43401715005d0605e05a502f0251817812d0c055ffb93d89ecaf007dafc26f8800c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_16 : wideChunk book at5 at6 0 16 8 0x1001c802e8002605b2bc003f04f05500f8812caf033031802a0880d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_24 : wideChunk book at5 at6 0 24 8 0x20080b8f0f34031151e1e063afc06000e66802606a2200ba0809 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_32 : wideChunk book at5 at6 0 32 8 0x2bff02fbdfd95e02f72784fa0f9017c811402f1002f22027900fc0017dd7e202f03fbafc07d07d5540cf5f88014 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g5_40 : wideChunk book at5 at6 0 40 6 0x2220379023c441840be29e08f6e7bffc0fe01f0b703fb2bc40fc4205f051104f02f8a781bed1ecaf027b93c2de05f14f7c7b67d95e03f87785c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe5 : SafeN at5 0 46 := (appendSafe (appendSafe (appendSafe (wideChunkSafe sound6 g5_0) (wideChunkSafe sound6 g5_8)) (appendSafe (wideChunkSafe sound6 g5_16) (wideChunkSafe sound6 g5_24))) (appendSafe (wideChunkSafe sound6 g5_32) (wideChunkSafe sound6 g5_40)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound5 : ∀ j t, at5 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 46
  · exact safe5 j (Nat.zero_le _) hj t get
  · simp [at5,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_0 : wideChunk book at4 at5 0 0 8 0xb0203f501265784c7c01e14e211222022020179028091057c1f000000080200f800014059880881007c0d8088484440620944439585511007b2bc41ae6a00f535353885356079aafbcd6224de6b0aaaaac0f6078bc803c3d7feeaf627b83ddbf40f95f87188880bc3c229e0eaf062784abc1dbf2bf91f891 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_8 : wideChunk book at4 at5 0 8 8 0x18070081b011813c56c8004209ecbf8130023011330d909142f7c48c09e24044444444504f210b09110911001102929104ac13d522222206206056216142f440444404c1f121301208222e0c710110260f81b0110908880c2c400072fc995e515f957c2c2be07eb017e1101210201781b0110908880aaaa873 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_16 : wideChunk book at4 at5 0 16 8 0x2008f00303f901bdd7e127f890d842128088c281450441014307d4404242c5f0111212023a08208443220df00860f8c08c04017c44c000080435c457fee5f65fb13d9ff2af6478648b2fda3f2ef627b3fc0debaf0c1bc44620446200bea11111022182282280bff08078313c19fe005f891f87b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_24 : wideChunk book at4 at5 0 24 8 0x16055404995e00af82784ab02aa20af10519a82bd4d4d4e214d5ade6ac0f358835607c2aaaab03d81e2f212ffc9c9e4bdf2627c6130fc3040040013e64bff27279013c989e03fc26e788c8488488808808e814848981e418e209f015ffcbbd89ecaf047b3fe47e1d67dc9ed1f727b13d95e07f61f863 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_32 : wideChunk book at4 at5 0 32 8 0x41bea9101110310302d6f85888855888b7888c97d522220620461622215602f420054a0206622201ee44040000040809819e40bf000c79e243610a02230a051411116f2058607908688c0888014002835bf111888b7888c4284442c059888984a7c2dbe180e3f1c561f865 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_40 : wideChunk book at4 at5 0 40 8 0x23e010c1f33852800860fa40307c80922004467fc002843e014e860ff8ff83bc1bf1cfc61f85c80ef45454545488547efc4422222223f7dfbe89288fdf16904050619e51ff1857904aa231ff4545410553583555555550d9811120306f8497c19e123022200df005f833 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_48 : wideChunk book at4 at5 0 48 8 0x1042fdb3f1ef687b9fe3bec4f5d786ea025ecaf2858af843d6215f03f0d11201110a7808032bc4042444062be13f857c0fc4df0caf207f82c2bc25e5013b264f93c7c9b9e4dbf5c201785f8044280308f903be17e12e00000005f78003f7c80810443044caf867847db7f8caf61f858 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_56 : wideChunk book at4 at5 0 56 8 0x8904e77e615f37bfc61af7c987e1af0000000012901083b8c808ca02200d55424d554e82f4444646464446464651064c646aa5c661fa285a233328805d11201c23cda1e6f7f88ef9b13c987e1e285fbdfdb7ed0f6dfb6fd89ec3f0d5a242fdffedbf687bffdcff1cf61f872 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_64 : wideChunk book at4 at5 0 64 8 0x2848332302088807c4184b8070880704109089888c051888888888888888810849e0000060f91900883d880c0880880800480214840000050410041300c1f2060fc4074c8c08e00949542de42aaa4c0f0c92011377f985bcdeff186bdf261f86e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_72 : wideChunk book at4 at5 0 72 8 0x60440031e009a18f548882881888a1f88c2c4442c303d60444000c97fe4f1f26e7936fe30803e1ba12ffc9e3e4dcf26dfc6105fc3044044082fe06c044242220311101aa222400bff08078367c17be0bdf887787b888a8c8c8c88a8c8c8ca20c8c8d54b8cc41404041101c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_80 : wideChunk book at4 at5 0 80 8 0x3e3e1bed0f66f86fe5debaf0b5bf0000088420888488809b0162f888888000170c0000a186288890db1e61af37bfc61af7c987e1bf380d781871991ab03c0cd4ccc33e6026207038607a01c303ce228bea4106c2f20508018125446e7b63c33efff0c7837d87e1933e8811011145f088488418487efc4407b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_88 : wideChunk book at4 at5 0 88 8 0x1cf1318375f8a9103aa22ebf68fb47db1edbf68fc7fd87e1ce75fb47e1bf1ef68fcd7da3ebaf0d535f075fc0826a22d1f4515455253787c1aaaaaaaa87580888880808c8e8c37e44015e000002203822400751011418000410103a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_96 : wideChunk book at4 at5 0 96 8 0x4605e20f9af86fe3bf806f5d7864f7c32bc143fe100df4385f87bda3e1df0c7b9ff187e1a6077d1515151522287ea91108888888fdf7efa23f7d1185e2f6285fb2bda3ecdf73fe33fd75e19622202bff16c78c23c5c5e2bff261f8779d7e4d1f68fb6fe19e1cf68fb0fc3740c0404444401cf309af910011106c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_104 : wideChunk book at4 at5 0 104 8 0x75f89bda3ed0f08f88bdc9ec3f0cf00889d8088fc08c041e4425225f212787e940bc47e1cf117b6ff00fec3f0c9178187100042141c35fca224fe6490fdf3013413341115ffbe3d91ed9f0ff843e1de1b23afccda3e21f6e7bffc3de0ff61f873888ebf10fb47c33ed0f0ef83bd87e1cfafc05a3ef8f6cfb2bc41ecbf5d786f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_112 : wideChunk book at4 at5 0 112 8 0x8b3c451f14f7c7b23db3e2bf09fc3bc3d444101c5e10ff0c08ef8e430fc32c004004fe64bff21579373c9ffe12fc272788c8889044d7fe61af3687c43fcdc9e4c3f101133132113799099087cd0d77e006662af3335df89e9fc057fef8f6cfb2bc4bf40f95f86d8880a7c451e114f07c78367c195e024f95fc3bc4d75f809fda3e26f7bfb2bc47ee4f61f878 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g4_120 : wideChunk book at4 at5 0 120 1 0xa7c59e514f216f9373c9ffe14fc272787d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe4 : SafeN at4 0 121 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_0) (wideChunkSafe sound5 g4_8)) (appendSafe (wideChunkSafe sound5 g4_16) (wideChunkSafe sound5 g4_24))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_32) (wideChunkSafe sound5 g4_40)) (appendSafe (wideChunkSafe sound5 g4_48) (wideChunkSafe sound5 g4_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound5 g4_64) (wideChunkSafe sound5 g4_72)) (appendSafe (wideChunkSafe sound5 g4_80) (wideChunkSafe sound5 g4_88))) (appendSafe (appendSafe (wideChunkSafe sound5 g4_96) (wideChunkSafe sound5 g4_104)) (appendSafe (wideChunkSafe sound5 g4_112) (wideChunkSafe sound5 g4_120)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound4 : ∀ j t, at4 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 121
  · exact safe4 j (Nat.zero_le _) hj t get
  · simp [at4,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_0 : wideChunk book at3 at4 0 0 8 0x155007e8a8a8a8cb28e8a8a8ad2fd017a32ca3bb2bd535d19e511111925179ebcf44dd4dd2431111111901111111060111121119018865ffb3abd997ecc4f637e3cbd75e3c201101290360036000f90908080bc3e21f0a6bff37579b2fcd89ee0fc37979bf3c8244444644406444444418044401e2422202f0f887b453d9d5eccbf6627cabf1f9ec8f21f19111100f803c44444405e1e0cbf068f83abc189e0e0f076fd03d75e38300041000341a1013fbc997e4c4f270793b7dde5e0e5f165408c35be020204484462d9fefef7757bb13ddc1eeedf7797baf7c69e2220442c1efef79efbb2fdd89ef0ef7c79ef894 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_8 : wideChunk book at3 at4 0 8 8 0x3002032102305f92d1191af3c4c4c0d8d65fe042004064eeee64c660af326335df9078e28009f042100303f932bca2bee0f75fc57e15f03f01fbc3c636622004004606f25a2323303032304780101922221099319bb7cc98cd77e3baaa01fd153158be8a806f5e77454d562fa3f7d85e9abc8eecaf5697baa6b817d1abe8d5f4445dfa2fbd35377137405e9a6062222b2b82323a2622265795c1191b0bc98ac9ade7064744c1f869fc34fcd8be4c2f4d7efc34fe1a7e746c2f2bd102076379908b93993bb2bc401c9e5fe224064eef2af7163f83afbc01de1dee64cef21f23b110880912f3c884080be06c0444e46bbf12923027894911109491cbfc44405dddc83d5475fa2a2a5aca2a3a2a2ea5ab17d151d1dd8feb29ae889692889ba8bbf5f7a26e90c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_16 : wideChunk book at3 at4 0 16 8 0x620460421f03110ef5ffbc03dd97eec4f767fbcabdd91e2db3598fa9a9a9c429ab03dfbea6b10c1f3835555affdabf6b5e0cf5efeba7f67dfb8427162f9899baf7c4c58be06c6a0ff019303305e020363302307792d10010413d97f25f8579919193399980b17c0806c08c1be4b446460604600406488886864c66edf326335df8f188979e40ef223232306f9307c979e4bcf22723617d1af3c98de564bcf75ef931fcda5e5664646bbf2637bb833cc17efa6bcf35df9a1aca8888948c8e898aca897be56ad5f2a362f951119991d133b991d1307cd79ec2f3a56979d1d131cccd4d78d6cd9a5ef5f53335353697ad9af3d4d4d4d6cd94ddd97ead2f79597fb9b32f72ab17d8be4ff0af004817076077067a38b83b1bc065c5c58fee008eeee4c80d5f77744779ef8ff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_24 : wideChunk book at3 at4 0 24 8 0x8433e2218f0097bc3e57ed1f977b13d95e17f1298f020860fc28200004104307e20a1581ee4f5ffbb93dd7beec4f7657b85bdd87e41300001000342110421327c97be4e9f26579057dd9fe0e1f1757f100203162f9083b85bc9c2bee64222e0f3ff770a782000101bb5fc9ddc23eef49f73047d375e79baf3d1f4afc44404446061417fe0e5f067f8313c1c1e13ff79278a8a0461adf01003010f121118b117e7affde01eec4f7657b853dd9fef23f1d1606027e2212f65fb47dcbecbf627b3fdc1ebaf1332f1808801088087c4442b3fd7feee5f765fbb13dd9fee11f75d78d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_32 : wideChunk book at3 at4 0 32 8 0x2aa07fd153158be8a8c3f5e77454d562fa6af23bb2bd5a5e8e9aec3f46afa357d11177e8bef4d4dd0efa6ecfbd34b644040045c0400018de21204bef1090065788100848880bbbb8c4aa81ef45495945454745495945697e877d151de56535d35d2525111137535347d422022041cf0360212121101888835ff9b97cd7be6c4f7c17708d8809488106fc0d8033e4242220303f09fc2889affcdcbe60ff3627827f0d9fe6c8f23330020310230d792d119198181900101ab5fc91110c4cd77e61667a64c39380002039e0041bf00000000000c7cc7c9c9e4d1f2727903bc989e07fc261f8f7808808008080b948018be6bff37279af7cd89e9861af361f8c1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_40 : wideChunk book at3 at4 0 40 8 0x22222322202322222220f0011191291110055694fb337db19c7f98bef5d78ef88888888888928038bc19be180e3f1c1c45d78958b17c444458be22ac5f111111011827860433c21fe180e3f1c0ffb0fc714404404041e02a02529f287f96138fc31187e1826a2222d6f11111162f888884038bc21fe18180e3f1c761f8b7cd609ea6a6a710a6a6b0b0b0c0f55559c7b8bf6ddf99ae3fd9f7ee0d9bef00000637884822fbc0097de2120002212404c2221ff0100657880848880c57c3df0af81f92dbef109025f7884808810088a8080808880aaaa899 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_48 : wideChunk book at3 at4 0 48 8 0x10463ff0810c08c290200a82af4500447500444442640944444419b0d909112f3c06486c886c0988080098c8e80880053e40004110f147913150be09e44424f24314f8019243bb8393b8bbbaf7c058fe2ee2c7f276e7801923bbb89fdcb11f5dc4dee8e87aee23f26b20020120072012225e780d90d8131000103b91313b9111108bc65c51e00902e00ee27f471707601b7163fbb8b1fdc011dddc99025dd1dc4be8ee21f20fa1790240bbb89bc81d91c5dc5c58fee4360ec408eeeeee88ef5cf426726378f6881301190883b993baf7c50cc1c9e47e224064ef49f01977712fb92fbcdd79eef5cf7229278004810135b77c2424000009c47e4c121200132e022f25f7b0010132f3dd1e12ee21f2667d75e7942 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_56 : wideChunk book at3 at4 0 56 8 0x40108108c138bc99be4bdf273f963b83c249e24a0200072020225ef8109013008010103b913012fbdddc8898898de35707c0000200b8000020993e4f1f261f9373c9b7ef8405f16d6055445be22ef8ffb37c51f1cfc707aebc43e6a2df535353885356b79ab03cd620d581f0aaaaac0f6078abe69fa2cf13faf7f639fb9ac3f2579ac13d4d4d4e214d4d620d6181eaaaaac0f607ce3d93fb5bf137af7f5b7fb9b5af213130bc48486c09886c88d85e03240002bf202286781013110010051be3fe401347f8279113112a8222bf8401c045f78a1c327c8577e80848acaf04275003244444157a12fbd0311271e88886bbf4361f949 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_64 : wideChunk book at3 at4 0 64 8 0x2222232220232222220033f11191291110155664fb387d991ece9f5f7e023d9fe40611010222111515364f9b87cd91e6e9f4c37e79bb7c545815501218780b7e09e34f15f8cbc53edbf03f8988808888888b17c44581e02a18031f0c071f8e0e230fc57442240440433f2050122364f9bc7cdb9e6dbf4c3037930fc5ec0cbe12063e8bef84878fa2efe121dc5fe9b0f0d3f778fbbc307e183f110c0f8617c4434fe1a7ed3f167c30be1a7f0d3f69fd6fe1a7f0c1f6b7c303e1a7e7bb0000130081010c3c04607e4caf28679337c9cfe58caf70782ebc6861e230d6f285128301186b7ac0b5bc062195ee2f717fbaf7ddb7ef8ecaf761f8fc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_72 : wideChunk book at3 at4 0 72 8 0x6000000000221cf8dfc49b3e51ef2687939fca45ec4f62782ebc66f3e4650c2f852228288937ac1307ce0b9b7f08f7687bbdfddb7eedbf7627bb0fc80c00041093bbcaa5e4d9f273f9557dd89e124f12760214071e037f6cfc7bda1ed9f73fc73d89ebaf13b9a8e3d4d4d4e21583e6ac0f3538389379c1aaaab6fe11fad0f7ffbdff5cffb1cfd61f916dfc20a224de05104450e9f777bb43ddb3eee7f78efbb13dd75e32e24004c24740020034f202026379132bc08098040080828de2ef226025f7d1fe09e436f21af9131131bca640022400200840404040400040408844c04bef4401226225f78c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_80 : wideChunk book at3 at4 0 80 8 0x7031410000007031390031bd8dee0404e40c7f25dfbc47c977e0c7fe987b80f4c0c000050400c0c00004e40ed7f062a060637b1bdc18de404e3bf25e7831fdc07f6666a6a74b474a666a6bc6b474a6ee6d4a6a900f55dfa0f7dafe3cf435dfaaf2b5fd5aff4f5f25f55151981ee8f5a46bfaa2a2a2a72d22a2a2bc47d59dc77e900f7454d4645dfaefd135108dccccccb57d8bedd33736c5f6eb963fb1fd77f2bbf95f7e8b8c40400000443af200030208820920a777d343e9b3ebcf8efb13d89ecbaf1d9151140ebc88e88c88888cc873e38f37ff9b6fcda1e6fff6dfb8fcd89e4c3f1eb91991192991303cc8b9611ead0f57bfa38fd5b7eac4f361f8c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_88 : wideChunk book at3 at4 0 88 8 0x4046046c2f1028103033207abbfd483eaf7f7c55ef9b0fcdb9e32a040246c2f223207881040c409191abbfd47beafbf7c55efaaf7cd75e3860200000221ff900010104410491d4efe879f553f5e7e2f7d97ecbaf1bd106c044410c8f9dfb8efdea7eebdf75efbb2fdd91e2a202133110035b4fac03d5f7ef8b2ff55ef9c8fc4c660022200006066747801110001831007031bca8a8a81890824c068e06060626bf951503007000771110000011100018101290317cc068c544544c1f23ae322222533a263222523a2632343a21f7993291d170dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_96 : wideChunk book at3 at4 0 96 8 0x13151111191919131512f3c98e977e6d7f2622323232773a2323a5a52e331db23c8a201c9e8819dc8fe0e0c6f770228773a826323378769fc3bc03ddde077c870000002817058487011bc24977e12ad5f0e0020232e0b20772e06b7970317cb95a5e46a232222222222220600eff01f78befc7048be2bdf35d78b38888888d88888b5bc081b1e044f17bf8e0b73c57be6c3f1712101010010126c7910fc1efe180bdf361f8373c4df7113f97dfc43f607aeff97dfcbefe5dfb4bd77fcc6f63790bc83ec6f5dfb1bd77fabef667b33f749ec444444410445ade22d6f18811110881816b7b73ddfec6f217b1fdefec7f5efb1fd7bedcf61f930 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_104 : wideChunk book at3 at4 0 104 8 0x93fc81205ddc9de408e2eeebdf17163fb90d83b102399bbba3ebba3bbb7d099c98834404404c1f12120120822226f9affcde3e6dcf36dfbe182fc987e34a202204c1f00226f910908080c2c41affcdc3e6c8f374fbe1813cc15e386222222202222222004cf111912111018865ffb387d991ece9f637e12fd9fe3d68010188031182579090c8fd7fef00f76cfbaf7dd7beef2f75ef8cf8c08c092bd420a40191ebff7807bb23ddb3eeedf712fbc3bc614c5454bcf24f932d2fbdd1e5475474d7f79f931151151b5fc8e8a8c888c8c8ca63e48f3a2323552e3328f115113152f3de7e6464c1f3222262a5e7bcfcc8e88c9dc8fe6d7f26327637bb4bc998dafe4c6f00f7223799d162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_112 : wideChunk book at3 at4 0 112 8 0x109c88008110880a8a9affcdc3e6c8f374fa61bf3cddbe2d21b212282a7890d9101111911147c8db9e6d8f329f9bffc53f860ef261f8eb84888480088149488db1e6f1f36e79b6fd30c1be4c3f161b4bcca7e66a6a6af1f3617a99f1b4bdca5e6c6f55f79b4bd74da5ea6a6ac0f35e7a9bb943d5e3eed3f575607ab4bd798bead2f56979aa84a185e8250250c2f28893f980c1307c061b9ed8f7297bbdfdd7beebdf75efbb0fc85606040a3e0c8f6c7923db3e4ff147b2fd75e23a51f5488088818818893f8ac42c2c303db9ed8f7287bbffdc9dee27f1bd091127f28220210188257b23db1ee47f76cfbaf7dd7beecbf75d78d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_120 : wideChunk book at3 at4 0 120 8 0x4057f127c79437c9a1e4cdf22d7cbbdd5e0baf12f116bc88988c8eb9d1e4c644c444cce459f3617d19311191d34be13e4c64ee56f3aa32769fbb4bdc8abe7474572084993e458f2a979337c8b3eee5f0927883888888c8e898c8888b1e4b4bef226e3222323a2632773a260f992b4be94b8e8e881404240015fdf1f0df247b43d9becdf72faebc48d7f082028828228870fb27dc8feed0f766fb95bddcbeebaf17f1111b11111111b80142064f811bc1a1e0cdf02af83cbddcbe3131010000011153c80018808220808e9b1f449fa6cfaf3f17becbf65d78e3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_128 : wideChunk book at3 at4 0 128 8 0x8880808180080814993e4f1f26e7936fc987e984e4f1591111110111b119bf9088c811b0affc5b1e308f17178cdbc57fec3f61f8e688888088088b27c57fe2eef17178d5bc57fe124f141091089091082811affcdb1e6d8f3847a38bcd7fe4c3f16311119116af8a088888cdfc4144445111011adebff6c7bbfdadf08f6b7b27dadf34f61fb0fc93c466fe222220202242c9f16c78bbbc593e357f15ffaebd75e30b112b2203101242135ff9bbfce11e6c9f894f9affc987e2d710100000181000310104410185d437e893f4d0f5e7c3fdcbeeaf65d78e3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_136 : wideChunk book at3 at4 0 136 8 0x180000000c3e025df1010b0268f9437ca3de50cf2307b47da3e0baf1b387c44a09d7e0044f1f6e7b6fd95e5ff72788a84488c1e4403642447403205ff2020000222235e7811d010173c8880250c808988988740000a04064c9f278f930fc9b9e4dbf5c2727894820225ef02ef8347e1bed8f8f7b47e3fed1f5d789da225ef454515055375fc1aaaaaaa3c7db9edcf46dfa16fd055e32eef83afe05c3ec8f74fb2bcb9ecff0e5045a3f08282851408ca85bf2045657a103a902219a22222222132130de = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_144 : wideChunk book at3 at4 0 144 8 0x302f347977cafe37f31f99fc25e1a73f888c445bc446214222160b9f57f72b7baf7de3bef8e11f75d78d3b0aa2265f31f899bda3ecdf27fb9ff19febaf1299a997d4d4d4e214d581e6abef35889379ac2aaaab03d81e5bf64fe993c9debdfd73fee6b0fc95e3f8028893794418c11444432bd93eecdf75efbb9fdf1d9feebaf1a71111111317908888888008c889008804905c37edb1f6eefb717affd7fecbaf1f312efc48484c5e44364404461f2202f7811b47cda3e6d8f36df8afe19e6d1f261f90688888888aefc448445abe442bff16c78c23c70593e2bff361f8c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_152 : wideChunk book at3 at4 0 152 8 0xdfe4650c2f22288328617c449fd20983e6822f1f5ffb94bdda1ee2ff7367bb93dd87e44f22020000020404c6df233f8011bbc8c1e45af29179605fddbe0baf1b5b7c486c2140446140a282222de40b0c0f22ffcdbdcd9eebdf76dfbe385bdd87e402230222005000a556f22cf92f7caabe58f3ff09278a3c000410888c012ffc8b1e4d9f25ef92f7dd9fe124f151abe00d1e0aa6bf68fbe3d91ed9f3378bbd97ebaf143a240bcd5e5ef34f947c71e65f16f872869f454545454885893fac4222222224a23f7de3ebff28790bda7ed0f69f993da7e2cfd61f929 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_160 : wideChunk book at3 at4 0 160 8 0x111111911061111111003c78889c7c4844405e1e77f68a7b3e3d991ecd9f1afe3f3e1de462118bc8e9e454f21d7c1dbc839e1a61122101220260f9c3c0480d5e4a5c44475f368f99cfcdb9e6fff1a7e1b93c987e41612212022023a052122e2364f9bc7cdb9e6dbf4c30d79b0fc60445074f2235df911b0bc88888c8dfe469f11339f9b47cca7e6d0f197c3fcdc9e4c3f21f19919191aefd0c89fbe6422abff5227ab43e063eaf1f57279b0fc69c40444e1e000068f1091139781c7c9a3e4f8f26cf932bc8ddf2bf65f82ebc78c0bce1e61f37f8e7c61e6df0c7868 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g3_168 : wideChunk book at3 at4 0 168 2 0x444444442c4444444ede02222242220c310ce2f687fb63477f318debaf1cf0108130801307c008ebe72f21210101857879afcd7fe6f8f36479b67c6df86f2f37e7916 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe3 : SafeN at3 0 170 := (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_0) (wideChunkSafe sound4 g3_8)) (appendSafe (wideChunkSafe sound4 g3_16) (wideChunkSafe sound4 g3_24))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_32) (wideChunkSafe sound4 g3_40)) (appendSafe (wideChunkSafe sound4 g3_48) (wideChunkSafe sound4 g3_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_64) (wideChunkSafe sound4 g3_72)) (appendSafe (wideChunkSafe sound4 g3_80) (wideChunkSafe sound4 g3_88))) (appendSafe (appendSafe (wideChunkSafe sound4 g3_96) (wideChunkSafe sound4 g3_104)) (appendSafe (wideChunkSafe sound4 g3_112) (wideChunkSafe sound4 g3_120))))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound4 g3_128) (wideChunkSafe sound4 g3_136)) (appendSafe (wideChunkSafe sound4 g3_144) (wideChunkSafe sound4 g3_152))) (appendSafe (wideChunkSafe sound4 g3_160) (wideChunkSafe sound4 g3_168))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : ∀ j t, at3 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 170
  · exact safe3 j (Nat.zero_le _) hj t get
  · simp [at3,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_0 : wideChunk book at2 at3 0 0 8 0x11201df09188d5f860fa3b7e185e9b00df45dfc37fe1220fe8d5f860fa3ebd73e0cf8617c4fc17e8faf86a7a2efe1bfedff657a3ebe173edff707b7fc15e8faf85cfb7fc13f0d6f86b7c307e183f0c2f860fc303e185f0b9f5cfe42e7d73ee0f85cfae7c11f0b9f5cfe42e7d73ee0f85cfae7ddbf0b9f5cf81fe173eb9f797bf6ccb33c646464658fe06f192902f813c644466446446406444444418044407e2422202f0f887b32fd9a3eceaf665fb313dc1f8f2f5d79ad888888cd808888888d8c871088c88d8c98888d8cdb33c05101897dfcbffe757f32ff989ec1fce67fbcbd75e56f33373303da999805ecd2f6a6e60fd30be99a7ed3fa60fbcfdfdecbf65fbcfd89ee0fc897bcbe03ee5f29511101f888c88d8cb1fdf3e0232222223632002f7191199700f8888d8cb1fdf3e02f21f775e7beb3fdfdedef757b7bd97edef627b7bdc1edef76fbcbd75e7b222222323b236295e7be7c8888c8da5e46c4c6f22700f914d99191b14bb803cd79eed5f67fbfbda9eeaf6a7b2fda9ec4f707e353de5ed4f76f9c7aa8f0f4545454659474545469faa32f23bc87d5d5d79eb288888c928bef5f7b3fdfdeb9f757c6fd97eb9f627ae7ed9eb9f5d7ae7ddbe6beaa443d15256515151d1525a7ee6f5945469fab4bd1dd8febcf997acbab803d52525111117debef9d7bfbd73eeaf65fb2fd73ec4f5cfb83d73f8b9f7979e7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_8 : wideChunk book at2 at3 0 8 8 0x3fe464ebcf11012321770f783877dc889c5c37eee1af13275e78880bbb863dde43eee9ae4c6f735e7ba6bf3d7fedff72fb7fd7bedff627b7fd95edff0e79eb88c8c888888808c8c8888888300c8c8b1fc64a579e2221bf1291911017765ffb397d99feccbf6627b83f19debaf2d911111191d91b14af3df3e44446464bcf36263791386bc8d8be5264646c52ee17f35e7bb57ca65f9ebff6a7c03da9e11f6a7b13c15f8d4f67fb53d91e782aa40fd15152d65151d15152d7b603e8d3f547754d7975444b49444d4d4dd88fbfbd73eeaf99faf7d73ec4f5cfe2e7dc1eb9f5d799faa819f45495945454745495945469fab4bd1de565c31eae17f5494944444dd4d4d67faffd73ee5f65fb2fd73ec4f5cfb3fd73ee0f5cfaebcdf554787a2a2a2a32ca3a2a2a2ea32f23bc87d51dd79eb288888c929a9a9babaf5ffae7dc3f1bf647ae7e45eb9f047ae7d9feb9f5d79a4aa910f454959454547454969fb9bd651515a5fa16f47763faf3e65eb2ea9ae929288889ba9a9b3af64fae7dc3e10f5efae7dd3eb9f797ae7f173ecff3c199b53cc2be66a6bc6cb46ca14f35e79c1fcda9e66a6bc6cef6a784fd69f5e12f3677ab53cd9de6c5f36a7b7fd7be707f56a7b57e41e6cd4f65fab53df5e11f3662fca3d4d78d968d9581e6cef6ffccfdbfecbf6ffc6fdbfe10f507fb7fd73eac0fa7b7ab53da9eedf56a7d323d581ed4f7b7b92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_16 : wideChunk book at2 at3 0 16 8 0x155221e8a8a8a8cb28e8a8ad2fd157a2a32ceb33d1d35d1d177ef3accf4444464945f7afbe75ee2f5cfb37f3173ee3f5cfe2e7de5eb9fc36b551e1e8a92b28a8a8e8a92ac5f45d4547463fbca3a6ba4a4a22222fbd7df8e2f5cfb37e37f8b9f71fae7c11eb9fc5cfaebcc5df7afbd83e29f60fafbd83f8bef667b0bc51ec2f5d7afbd99ec1f6f7b07d7dec1f7a7afbd99ec2f7d789fd85eecf5f7b33d83edef6f7b2bd7df06f5cf89bd85f19f6f7aebd83ee6f60fb9bd85ec1f617b6bd83ee6f5cfe2e7c4beb9f797ae7d75ec1a25df91113893c88d77e2524623f129222213b1012910210f81b007fc8484440607e19f787c43cdf9e6d1f372f9857cd89e0efc3351888099091883c17888c8c4c4c8d77e2202888827645a06c44bef55ffab97d57beac4f8c5117932c8c8c8c8c8c8b57c64a58444446444a46444444418044448444055599fecbff6757b2f7d989eedfc5dfaebcad7731bc43ebefe107f2eff98dec6f5f7f6f2efe59edaf5f7b1bc3ded2f5e7f2efd7debbf5f7ee85bdc9ebff7b7b93c27ebdf7b7b13c19f8f6f61f9d0cccdccc0f6a6660efb303da9b983f4c2fa669fb4fe983ebbf80fcb3de7ec9f097af7de7ee9f05fe44bd9ff01f70f971 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_24 : wideChunk book at2 at3 0 24 8 0x130bcacac873e4bcf2617935e1330bdb5e6c7f29e79d34bd93e4d6daf22222626341c79d131b0bc97de444caf26823617931b3bc97de4c4c64744c6c2f260fc533e06fe6c2fa6d79307db2223f0baf35cf9307cd85f4daf3617d2ebd6dc456436f222626323a263617931bcac99de444c4c6dff1af9d131b0bc9bde564cef2677b3bd7be4d728f6ffc1fc869e6cef62fca3c999dec8f2626323a263617937bdbff4ef6ff8cfcd9df584c1f677c67dbfe32f6ffccfcd73edff18f9b0bea33e6cef6778c3d9ae6599e32323232d5f6678c94aefd99e32223322323620c22222222df0111112191101887bc3db1a19eccdf6c671fe60a7d75e64b232323232324bbf19111111919b0111111162f808888908880aab6338bd99bed8ce3f6afe0a3d75e5070030014d8000000b3c8898240000ec0982585fe00644c12884c02efa94fd337eb29c7f98c2f5d7b6143c5f62fb1fc5bed5f62fb57d8be2cf62fb1fd8fed5f62feb17dabec7f6afb1ff457ed5f6afafbdabfa2afdc717c67e1ff9919f71fce7f04fec3f3991191911111101191911111163f808c8c92efc644466c8644405dd9c5eccdf6c6c671fc1ff04debaf283119191191111011997cf8c8c888888afc00646465abef9f191911192961100776717b337db1b19c7f98def5d7966 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_32 : wideChunk book at2 at3 0 32 8 0x15508be8a844f562fa2a10fd79dd153558be9abc8ee40f5697a3a6b8f7d1abe8d5f4445dfa2fbd3537477e9ba3af4d1c7b27d73e42f1afaf7d73edbf5cf833cfbc1f000909637be7c809801800024249c81e400c0e03ff2a090909637be7c8081f5d8fe132ef48f657b8bd9decdf677af7d9dee7f677e32bdc1edef5d79e48808008b80800031bc424097de212003ff102010911017777264f9337c87de434f273fb7fdc1e4ce23232232222202332f9f191911111001ef8c8c8cb1fca577ef9f191911919219110177664fb387d975ecc8f674fb7bf013ecff3355522be8a8a96b28a8e8a8ba96ac5fd8bfa2a3a3a6bca3a225a4a226a6a6ed33dc5eb9f66fd3bf173ee3f5cfe2e7f173ebaf31b55079e8a92b28a8a8e8a92b28ad2fd1dfa2a3bcaca6ba6ba4a4a22226ea6a68dfe69eb9f66f8cfd7beb9f8e7ae7f173ee0f5cfaebcd3d54857a2a2a2a32ca3a2a2a2b4bf475e8cb3accf47754d745f7bceb33d11111925353537623ec9f5cfb87c65ebdf5cfba7d73f8b9f707ae7de5e73aaa40fd15152d65151d15152d791751de91ea8bcf7947444b49444dd4d4d5d7b27d73ee1f99fb23d73ee7f5cfe2e7d75eb9f76f99b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_40 : wideChunk book at2 at3 0 40 8 0x9fe0c01c0cc6f7af90100300007031393bc80199c09be40cee4af207d75e795031fd999e40e9f777b3bda1ecef6cfb3bdcfecef917b13d89edef5d79ddc0c000040400c0c000044bcf2006378315030137c0da881dc80829ddf4d0fa6cfd553dcfee3f6a7b13d975e56eaa42fd15152959151d15175296b5e7e8aea8e9aecea8bcf5e7a222252559bdddeb9f687d9fdf7eb9f71fae7d89eb9f917ae7d75e686aa133d19591515151d19591515a5fa4bf4576567257aa6bbaa52322f3d79e8888e9f777ae7da1ed9f7dfae7dcfeb9f8e7ae7d89eb9f5d79bbbef00000637884822fbc0097de2120002212404c22245f010020f880848880c57c79f0af81f9127c873e4cdf21b7939fc1dee0f33911111110b09111119191122780088c8c889488c8ccb33c44806c7426511b199bed8ce3fbccc60faebca3df7884812fbc424044080445404040444055554891e53cf266f92f7c9cfe8edf1ff80182424800000008887e4c12000c0604c12c47f0020260944099263237d327e9c3f4c8fa74fb0bf01becff65d796e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_48 : wideChunk book at2 at3 0 48 8 0x222232322222102232322222c7f63f983c1c646444441de86458fec7f7163f83973d91eeff6f795be0fefbf83faf7e0febdf83fb2fd91ebaf38511111191931b1311111997fcec8d89a9ebe44647646c4cee52c6a5bf3e52f7d177dafeeff6bf957dafefbf6a7e2f7d97f4bafa6479a6cccd4d6577eddf365a35333535935e7a9b4bd4d4d6cd94d4de97e72ee5cf52dfbaf7323ddfefaf2a7bebdf7ebdfc7d7847df5ebdf6a7b23cdf747ba3cb5ee8f967967cb1ef3f84fba3db5ee8f967ba3e13f18f84fba3cafe56f2afbb3e13eecf7b7953dededaf29fcb7e0de64b33a3c18198de52f06366bfba3c18a81800198018a80a80000088a3e4004ff0302085f933c80829b3f51efa687d367dcfee3f627b13d975e6f7710100000070311943c80180381940811080a8f4a82d999e40bbf777aefda1ebbf7dfb0bdc7ebbf74fb13d89fcbaf2ed818181817de0c540c0000006d4540000045440006040aa40414c4fa777d343e9f7ee7f71fb5fd89ecbaf2a354bcf28f943e9aff4d7fa5e7af3f69aff44ef697b5fd79ed2fadd25fb5fd77ed7f6bfb6fe11f2df687bffdefedbf71fcb7d89ef6f61f9b2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_56 : wideChunk book at2 at3 0 56 8 0x180000809824240000088dde4c12cf9f0900609306099002026097726336fb1b3e97ff4e1fa647d3a7d9df80ff67fb2ebcc1c444446477cddf293622222323b2637992f3c89cd7e46bbfa3a2932362932790f94bb9abd91ebff6a7c03da9ec8f6a7b67c63f8d4f797b53ddbe73aa31f469faa5dfd35fe9afee1fa7afb5fea9d1f518f6779a3e9d9efaf8cfd19fdaff2dfa767aefe9aff4d7f79fd3b3daff550f337b5fdc3ecefb27b5fe9aff12f7d7c03df5ebbf32fb5fe31ed7f8c7a778888cc888008888c8c8898fc004464665bbe220022432362c7f06060566c7b16bedf7f796c8f5efb2ff975e56f23232323232140c222362237600222223600222200224207d5dfe77ff167d8befbf5efe317d7becbaf29580181abe04d600000062f22260900003226090030260925260327d363e8b1fcfbfec5efb2fe975ecc8f29b777663fb62fd98bd85f76c7fb697af3d8bf6c5fbe5e7b1fd8fe60f2ffb1ff9a5edcf77fc1bcc3f20f7bfaf7f241ebdf6e7b0fccbc44444446c64204444458fe3636c7f9978388888d8c838b1fd8fee20e1cf4bfa57bbfdbde57f83fbefe0ff907f5efc1fd7bf1bf5d79a8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_64 : wideChunk book at2 at3 0 64 8 0x83dfc2432342424243bb2339ebd21a7eee90d0d111111150d0bcf5e7c4434fe1a7ee1f64f99bcadf13f687c4fd9bf13f66fc4fdcbeb9f5d79c1bbbb62fdb17ed81f77679fbeb607db17dadfd7cc2f60fdb4fda7f01f64f997ca7f01f687b37d9bf01f797c4bdcbe5bf4b77c182418198de78f093662fb77c1899800018018a809818000088ede4000404125f39793011d323e9b1f469fa6cf8dbf02becbf65d79bb906006006262f8000000111d7c98240000c02580080982510981abe4c677fa6c7d387e991f4e9f617e053d9fecbaf2e9112f3c8ede446464675f260f92f3c979e44e46bcf26379592f3dce7e4c7f362f92f3cc8c8d77e4c6f7738f99bbdf4d77e6bcf6e7b63da9e74f6a7bffc6bf8d4f09fa0ec0120cc6f7af901035bc000024189ce7e4c000120cc6f7af901303b9c3ca825d8feebcf0992735fb23db1ecef347b3bdb3ecef5efb3bd7bebdf65fb7bd75e7ce41800008080241800008979e40120c0c6f0926e002020772602636a77fd19fe991f554f1a7e353d97ecbaf2b539780240b803b9c7d1c5c1d8065dce1e2e2c7f7004772640922747d477357b23db1edff337b7fdb3edff37fb7fc67edff65f992 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_72 : wideChunk book at2 at3 0 72 8 0x11111b1911116afb5bd07f0222322d5f141788b5bc4106c5ade222311150c3761010c7f64fb63ddfec7f777b1fd93ec7f9a7b1fd7febaf5d79c2e09002240f900004b377c18180c0824381ade00404126c5f068826b20a64fd3bfe9ddf4c9f5e7ca7d7fefef65d796dc0c0cc6f407831b303db5e0c4d4f5f060660060062a0200003ff8181000101040fcf7e406174f8fa86fd1a7e9a1ecdf66fb97dd5ecbaf369b88080001803819408000381b9b5e40411040546d3f2a065062faefd7febbf2d7aefda1ebcf66faefdc3ee5f757f2ebcbfe060606060f83150300003001b510000018100010102210185d3e3eab1f459fa687b37d9bec0f757b2ebca8fff000600e06637bd7c8080180199c0fbe40c001c0cc6f7af90103b9ebc81da7eebcf2a0e703cfb87d93ecef347b3bda1ecef66fb3bcfdee5f757b7bd75e7bb0300000010100303031bc18a818000fbe06d440004040ee406174c9fa3e7d19fe9a1ecdf66fb53dcbecbaf2b5103f8484848a4684877487869fbb3a444445434442f3d79f1110d3f8607c34fe9b5f4af64fd43caff13f687c4fd9bf13f757c4fdcbeb9f5d79c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_80 : wideChunk book at2 at3 0 80 8 0x44664646446446418464644444440119e32322d5f1925df8c8888908880aab327d9c3ecbaf6647b3a7d7df8fcf67f9748228bf8408604614140054457a280227d1d401110990248911121c3ec8f647c3a7e111f037f867f93d888c88c8dd8d8c8088888d8c888021fc446e5bbe3232242363222024bbf1944664fb387d991ece9f65d7b07f1f9ecff2f97776d6fb607ddda1bdabec5fbe427b17dadec5fb607b0bdaded6f41fb03d03fcc0f8bfaffdb1eeff8bfc23d93ee2f8bfaffd87ec3f353911111191911437908c88cc88a17c1804464665bbe22402282f00616b78d8305f377c02d93f6d8fb777db8bee6debff7f7aebd75e693632222222236423632322d5f0e0611142f88dd80088890088000317d93ec5f5ffb17ddfec5f777b27dc5ec5f5ffb2ebcc06090000002242790030484831b17c180000c09ac008082510824982993f4d8fa6c7d3bbd85ee2f5ffbfbd975e58a2222222d6f1b1b6b7c17e044444445ade3208222236331037610100d14c7f64fd7bddfec7f777b1fdc5ec7f7f7b1feb3f11f5d799f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_88 : wideChunk book at2 at3 0 88 8 0x66a99f535353885356b79ab03cd620e22de6aaaa8af41fea63ce3e60fd25fea53f477e45a5fc602222de0211100089f417b9ebdce1ee4af749fba5bdc31e336aa257d15151519651d151515a5fa94f465947749faa6ba33ca2222324a2f3d79e89ba9ba88f64fae7d9be6ff5efae7dcfeb9fc5cfb3fd73ebaf39d99b5e120c120d292f063662fb77c189980000008923e400008ff0302606002020992fa2fc8249829a3f50dfa6c7d47bc73f0cf68fb47d975e7122222232322290f21111911919110011191996d788900885858d8b5bc2d882d7ff6d8fb777de5b27d7febffe5d796bc12120c0c12120c4dc00000044bbf2000003020002020944202636a5ffd563e9dff4eef9e7b8bd81ebff65d7961977e5656491f261792efcd21e4bbf362f92efc888908d77e5c448ef23235e79233cc8c8d77e4bef444579aefc90fe6bbf35dfb03de3edcf6e7b03db7e38fc607b93d0744011fe00032003200c200008ef010000026378800300a27c04250809842c049c3e4c8f274f932bc91befcf67f968 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_96 : wideChunk book at2 at3 0 96 8 0xbcf51fb0bd77ea2f5dfb03d77ec0f5dfb0bd79e9ffd607af3da5ebcf607b0bd81ec2f607b0bda7ed3f4c7b03da7ec0f82fc17de3ebff3a7987e25ed0f217c3fe25ee4f7b7b0fd194644444444444141e297f050f823fc0ffe04ff020f827bc3fe03f1a741e0410c1f850000820860fc445bd601ade8ef437ba7fdce7ee4ef7207ba77dc3de4327bc00240809adbbe1212000004e9df26090900099704e792fbd800809979ee8f09774b79333ebaf3d1bf36f6779fbd9debdf677c8bd9df81cf76fb7bd75e7c62230222300085f03ef826fc09be03ff04e7b86fc50404c1200000044bcf26090004df81b317c026c00809825dc981abe6bcf6a5ffd1f3e991f4d9f1f7e353d9fecbaf2d7551e1e8a8a8a8cb28e8a8a8ba8cd3f6d7af23baa3bc87d6511111925118dec6f4dd4dd88fd67d73ee5f8dfaf7d73f22f5cfe2e7dc1eb9f5d79c6b030a299f14bfa6bd17e7bf397933d2be3cf0cf89d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g2_104 : wideChunk book at2 at3 0 104 6 0x8888888c808888888029bc4444844640621925ec80f63c7b14bd8dea9f12781bc814c80030031317c0264000000894be4c12cf9f00050f81804c80101304c97d35e4c0d5f6667931aa3d94ff4d1fa7c7d323e9b3e49fc7e7b2fd975e74a58809ac0000008949e4c12000c0604c1200404d4e8f094426b35df85d327e9c3f4c8fa74fb0bf045ecffe5d7963c0076c5f009b000000225df9304800018130480101304a2130357ceee97ff4f8faaefd313c91f8c0f67fb2ebcb170000429bc00b80000008141e99f252f9247c947e476f228f917c5be421f1df011001010172900303cd21e6a2f331f9943d089e6a4f31078c2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe2 : SafeN at2 0 110 := (appendSafe (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_0) (wideChunkSafe sound3 g2_8)) (appendSafe (wideChunkSafe sound3 g2_16) (wideChunkSafe sound3 g2_24))) (appendSafe (appendSafe (wideChunkSafe sound3 g2_32) (wideChunkSafe sound3 g2_40)) (appendSafe (wideChunkSafe sound3 g2_48) (wideChunkSafe sound3 g2_56)))) (appendSafe (appendSafe (appendSafe (wideChunkSafe sound3 g2_64) (wideChunkSafe sound3 g2_72)) (appendSafe (wideChunkSafe sound3 g2_80) (wideChunkSafe sound3 g2_88))) (appendSafe (wideChunkSafe sound3 g2_96) (wideChunkSafe sound3 g2_104))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : ∀ j t, at2 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 110
  · exact safe2 j (Nat.zero_le _) hj t get
  · simp [at2,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_0 : wideChunk book at1 at2 0 0 8 0x1d9e4df7afb6bc99edaf79f92fde7edaf7afbb3c95f19f897927e31eecf80fbd7de7ef5f79fbd7c91e47f79fbb3e25f01f237b87d93e3df1a7d97da1ecdf66fb97dd5f1af5d7a2ecccecf622fb373535113d9f3ecf4f6767b373533bc87f4ecf67a7b377d9d9edef217b3d3da9f20f620ff353536bd9e9f1bf207d0ffdbdf39fa7b7b53c7dec8f6c7d37c7bf4df6cf87bf011ecbf4d1bbeddf6efb77c79eddf9878efc75ef5f6efb77de9eddf987ca3c73eecf767b33dbbf30f6efba3dd9e38f1bf8dbde9f06f1afb23ddff62f1a7d87df7ebdfc5efb2fd91ebaf44bd1ee8f7678cfc65ee8f84f8c7e13ee8f767bb3e0dee8f84fc63c61f09f7478bfe0df2df177c63dd1e2df167c27db5f09f967ba7dddf63f687b67df7ee7f71fb13d89f1af5d7a2ebef5f7b07c57ec1f5f7b07c55ebef667b0bc53ec2f147afbd99ec1f6f7b07d7dec1f7a7afbd99ec2f7d789fd85eecf5f7b33d83edef6f789bd7df06f5cf897d85f19f6f7893d83ee6f60fb9bd85ec1f617b6bd83ee6f5cf88fd73e22f5cf887d73e20f0ffb27e9fecdf0f7af7e9fee7f03fb83dcd667b33de9e1df737b33e0be1cf0dfb33de9ef4f737b33e0bf20f0d7bb3d99ee6f7a7ce7c33ef6f0c7c17dcdedaf73785fc2df8e2f8d7b37f3235ee3fcc0afaebd00ddfaefd9de14f617aefc27ebbf607c17d77e12f607b6bd77f01f677b3bd85ebbf6a7aefd81f05f5dfc1bdede11f607b6be25e10f5dfc1bd85ecef07fbebd81ef6f67783bda9e0df5dfc1bd81ec2f607c17d85ee6f607b6bd85ee6f5cf833d73e0bf5cf82bd73e09f7e7affea3ee5f047af7ea3ec4f03fe3b8ccf667bd3c0dee6f667817d99edaf80fbd3de9ee6f667ca3d99edaf027c1bdcdef4f01fc83c05f06f82fb9bdb5ee6f00f803d9fefef8d7babd97ecbf8d7b13dc1f8f2f5d7a25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_8 : wideChunk book at1 at2 0 8 8 0x6464646464645abe3222222322252c22222201c2222422202aac6af62d7b12fd877ec31f14f873d77e12f2a7dcc6f34fafbf8d1fcbbfe637b1bd7dfdbcbef637997da5ebbf637aefd7debbf5f7ee97fcb3e54f7b799fc87e39f7b78c3c4fe1af7b7847cddc444cde223223632c7f7cf808c888888d8c83997c644665c4c7e223632c7f7cf80bb97bdf5d8de58f29fb7bc95edef217b7bc5fedef137b7bcc9e0ff01f9ec88c8c888888808c8c8888888031bc646458fe3222263f12961101776297b127d8c5ec41f6177897c33ecef077965aa8f0f454545465947454545d465ed80fa3baa3a6bca2222324a31bd8df11f287ae7c91f1bf1c7ae7c5beb9f11fae7c19eb9f30f9a1aa860f4549594545474549594545697e97fd1de565cbdea9ae929288888c6f63795bc9feb9f23f903c6feb9f167ae7cbbeb9f117ae7c17e6ef36bd9bbecddf62e7b3d7d9b5fc5bf66d7d45fd8b5ecccdcd4bbf2cfd36bd999ecc58f6607b53b3d8affcd4d4daf6737c47cadf4daf62afd3dbfa0bef3f70fb23d91ef3f74f87ff1f9ecff4adbbeddf6efb77d99eddf8bfc17ca9ef3f6efb77dbbe53f737c5fca5ee8f28fb33df3f17f997bcfdebe50f27fbcfc9df01f80fd13d93ed8f77fd13dddec9f717affdfdebaf5d7a2e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g1_16 : wideChunk book at1 at2 0 16 2 0x1996678c8c8c8cb1fcdbe3252bbf6678c888cc88c88c830888888801a7c444cde2422202f0f307b1b3d8b9ec4df622fb0cfc57e1df0a781bcdfc4444466c044444446c6408d1e223223632622236336ccf0144062de2dff133f879fc32f60f8abf8d7e13f02f964 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem safe1 : SafeN at1 0 18 := (appendSafe (appendSafe (wideChunkSafe sound2 g1_0) (wideChunkSafe sound2 g1_8)) (wideChunkSafe sound2 g1_16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : ∀ j t, at1 j = some t → ¬Possible full target t := by
  intro j t get
  by_cases hj : j < 18
  · exact safe1 j (Nat.zero_le _) hj t get
  · simp [at1,widePageBank,hj] at get
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem g0_0 : wideChunk book at0 at1 0 0 1 0x199eccf7a7847dcdeccf087b33db5e0ff7a7bd3dcdeccf947b33db5f06f077b9bde9e0df907bdbc19f05f737b6bdcde0bf057827c11f1af03f81bc0bf1af02780fc05e01f007a2e = true := by decide +kernel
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
  have drop := checked_chain_bound (r := 0) (xs := [32,36,52,54,62,63]) run (by decide)
  have many : 2 ≤ successiveDrops target 0 [32,36,52,54,62,63] := by decide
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
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 15]⟩], 18⟩
end PEqualNP.Outside.V_meta_129472__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.V_meta_129472__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_129472__k13.witness, by simp [PEqualNP.Outside.V_meta_129472__k13.witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_129472__k13.checkedFloor
