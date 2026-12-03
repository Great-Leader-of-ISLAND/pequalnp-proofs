import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131005
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev BitLE (u v : Bool) := u = true → v = true
private abbrev Edge := List.Forall₂ BitLE

private theorem wire {a b : List Bool} (h : Edge a b) (i : Nat) :
    BitLE (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => exact id
  | cons head _ ih =>
    cases i with
    | zero => exact head
    | succ i => exact ih i

private theorem snoc {a b : List Bool} {u v : Bool} (ab : Edge a b) (uv : BitLE u v) :
    Edge (a ++ [u]) (b ++ [v]) := by
  induction ab with
  | nil => exact .cons uv .nil
  | cons head _ ih => exact .cons head ih

private def reads (indices : List Nat) (w : List Bool) := indices.map (fun i => w.getD i false)
private def bit (w : List Bool) (g : Gate) := g.op.eval (reads g.inputs w)
private def step (w : List Bool) (g : Gate) := w ++ [bit w g]
private abbrev run (gs : List Gate) (w : List Bool) := gs.foldl step w
private abbrev MonoOp (g : Gate) := g.op = .and ∨ g.op = .or
private abbrev Allowed (g : Gate) := MonoOp g ∨ g.op = .not
private abbrev isNeg (g : Gate) :=
  @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not)
private abbrev negs (gs : List Gate) := (gs.filter isNeg).length

private theorem monoStep (g : Gate) (hm : MonoOp g) {a b : List Bool} (e : Edge a b) :
    Edge (step a g) (step b g) := by
  apply snoc e
  rcases hm with ha | ho
  · simp only [bit, ha, GateOp.eval, reads]
    intro yes
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
    exact wire e i (List.all_eq_true.mp yes _ (List.mem_map.mpr ⟨i, mem, rfl⟩))
  · simp only [bit, ho, GateOp.eval, reads]
    intro yes
    obtain ⟨z, hz, zz⟩ := List.any_eq_true.mp yes
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, mem, rfl⟩, wire e i zz⟩

private theorem monoTail (gs : List Gate) (ops : ∀ g ∈ gs, MonoOp g)
    {a b : List Bool} (e : Edge a b) : Edge (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact e
  | cons g gs ih =>
    exact ih (fun j hj => ops j (List.mem_cons_of_mem g hj))
      (monoStep g (ops g (by simp)) e)

private theorem firstWire (indices : List Nat) {a b : List Bool} (e : Edge a b) :
    BitLE ((reads indices a).headD false) ((reads indices b).headD false) := by
  cases indices with
  | nil => exact id
  | cons i _ => exact wire e i

private theorem inverterChoice {u v w z : Bool}
    (uv : BitLE u v) (vw : BitLE v w) (wz : BitLE w z) :
    BitLE (!u) (!v) ∨ BitLE (!w) (!z) := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp_all [BitLE]

private theorem notStep (g : Gate) (hn : g.op = .not) {a b c d : List Bool}
    (ab : Edge a b) (bc : Edge b c) (cd : Edge c d) :
    Edge (step a g) (step b g) ∨ Edge (step c g) (step d g) := by
  have alt := inverterChoice (firstWire g.inputs ab) (firstWire g.inputs bc) (firstWire g.inputs cd)
  rcases alt with left | right
  · exact Or.inl (snoc ab (by simpa only [bit, hn, GateOp.eval] using left))
  · exact Or.inr (snoc cd (by simpa only [bit, hn, GateOp.eval] using right))

private theorem oneNot (gs : List Gate) (ops : ∀ g ∈ gs, Allowed g) (small : negs gs ≤ 1)
    {a b c d : List Bool} (ab : Edge a b) (bc : Edge b c) (cd : Edge c d) :
    Edge (run gs a) (run gs b) ∨ Edge (run gs c) (run gs d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl ab
  | cons g gs ih =>
    have rest (j : Gate) (mem : j ∈ gs) : Allowed j := ops j (List.mem_cons_of_mem g mem)
    by_cases hn : g.op = .not
    · have used : negs gs + 1 ≤ 1 := by simpa [negs, isNeg, List.filter_cons, hn] using small
      have empty : gs.filter isNeg = [] := List.length_eq_zero_iff.mp (show negs gs = 0 by omega)
      have after (j : Gate) (mem : j ∈ gs) : MonoOp j := by
        rcases rest j mem with hm | neg
        · exact hm
        · have bad : j ∈ gs.filter isNeg := List.mem_filter.mpr ⟨mem, by simp [isNeg, neg]⟩
          rw [empty] at bad
          exact False.elim (List.not_mem_nil bad)
      rcases notStep g hn ab bc cd with left | right
      · exact Or.inl (monoTail gs after left)
      · exact Or.inr (monoTail gs after right)
    · have hm : MonoOp g := (ops g (by simp)).resolve_right hn
      have budget : negs gs ≤ 1 := by simpa [negs, isNeg, List.filter_cons, hn] using small
      exact ih rest budget (monoStep g hm ab) (monoStep g hm bc) (monoStep g hm cd)

private def x (mask : Nat) (i : Fin 6) := mask.testBit i.val

theorem floorProof (C : Circuit) (fan : FanInTwo C)
    (ev : ∀ y : Fin 6 → Bool, C.eval (List.ofFn y) =
      (18374966922701845311 : Nat).testBit (tableIndex y)) : 2 ≤ PEqualNP.NotBracket.notCount C := by
  by_contra bad
  have budget : negs C.gates ≤ 1 := by
    change PEqualNP.NotBracket.notCount C ≤ 1
    omega
  have allowed (g : Gate) (mem : g ∈ C.gates) : Allowed g := by
    have valid := (fan g mem).1
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at valid
    rcases valid with ha | ho | hn
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ho)
    · exact Or.inr hn
  have choice := oneNot C.gates allowed budget
    (by decide : Edge (List.ofFn (x 0)) (List.ofFn (x 16)))
    (by decide : Edge (List.ofFn (x 16)) (List.ofFn (x 20)))
    (by decide : Edge (List.ofFn (x 20)) (List.ofFn (x 52)))
  have fall (p q : Nat) (e : Edge (run C.gates (List.ofFn (x p))) (run C.gates (List.ofFn (x q))))
      (hp : (18374966922701845311 : Nat).testBit (tableIndex (x p)) = true)
      (hq : (18374966922701845311 : Nat).testBit (tableIndex (x q)) = false) : False := by
    have up : BitLE (C.eval (List.ofFn (x p))) (C.eval (List.ofFn (x q))) := wire e C.output
    have clash := up ((ev _).trans hp)
    rw [ev, hq] at clash
    contradiction
  exact choice.elim (fun e => fall 0 16 e (by decide) (by decide))
    (fun e => fall 20 52 e (by decide) (by decide))
end PEqualNP.Outside.L_meta_131005

theorem PEqualNP.Outside.L_meta_131005 :
∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18374966922701845311 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_131005.floorProof
