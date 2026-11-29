import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61575_aux

namespace CoTwoGateSupport

open PEqualNP.CircuitLowerBounds

private def readBit (x : List Bool) (i : ℕ) := x.getD i false
private def value (g : Gate) (f : ℕ → Bool) := g.op.eval (g.inputs.map f)
private def push (x : List Bool) (g : Gate) := x ++ [value g (readBit x)]
private def pin (g : Gate) (j : ℕ) := g.inputs.getD j 0

private theorem gate_agree (g : Gate) (bound : g.inputs.length ≤ 2)
    (f f' : ℕ → Bool) (ha : f (pin g 0) = f' (pin g 0))
    (hb : f (pin g 1) = f' (pin g 1)) : value g f = value g f' := by
  apply congrArg g.op.eval
  rcases hi : g.inputs with _ | ⟨a, tail⟩
  · rfl
  rcases tail with _ | ⟨b, more⟩
  · simpa [pin, hi] using congrArg (fun z : Bool => [z]) ha
  rcases more with _ | ⟨c, tail⟩
  · have ea : f a = f' a := by simpa [pin, hi] using ha
    have eb : f b = f' b := by simpa [pin, hi] using hb
    simp [ea, eb]
  · simp [hi] at bound <;> omega

private theorem read_push (x : List Bool) (g : Gate) (i : ℕ) :
    readBit (push x g) i = if i = x.length then value g (readBit x) else readBit x i := by
  by_cases earlier : i < x.length
  · simp [readBit, push, ne_of_lt earlier, List.getD_eq_getElem?_getD,
      List.getElem?_append_left earlier]
  by_cases atEnd : i = x.length
  · subst i
    simp [readBit, push, List.getD_eq_getElem?_getD]
  have lo : x.length ≤ i := by omega
  have hi : (push x g).length ≤ i := by simp only [push, List.length_append, List.length_singleton]; omega
  rw [if_neg atEnd]
  change (push x g).getD i false = x.getD i false
  rw [List.getD_eq_default (push x g) false hi, List.getD_eq_default x false lo]

private def Scope (F : List Bool → Bool) : Prop :=
  ∃ a b c : ℕ, ∀ x y : List Bool, x.length = 10 → y.length = 10 →
    readBit x a = readBit y a → readBit x b = readBit y b → readBit x c = readBit y c →
    F x = F y

private theorem raw_scope (i : ℕ) : Scope (fun x => readBit x i) :=
  ⟨i, i, i, fun _ _ _ _ h _ _ => h⟩

private theorem one_scope (g : Gate) (hg : g.inputs.length ≤ 2) (i : ℕ) :
    Scope (fun x => readBit (push x g) i) := by
  by_cases hi : i = 10
  · refine ⟨pin g 0, pin g 1, pin g 0, ?_⟩
    intro x y hx hy ha hb _
    simpa only [read_push, hx, hy, hi, if_pos rfl] using
      gate_agree g hg (readBit x) (readBit y) ha hb
  · refine ⟨i, i, i, ?_⟩
    intro x y hx hy ha _ _
    simpa only [read_push, hx, hy, if_neg hi] using ha

private theorem second_scope (g h : Gate) (hg : g.inputs.length ≤ 2) (hh : h.inputs.length ≤ 2) :
    Scope (fun x => value h (readBit (push x g))) := by
  by_cases h₀ : pin h 0 = 10
  · refine ⟨pin g 0, pin g 1, pin h 1, ?_⟩
    intro x y hx hy ha hb hc
    have first := gate_agree g hg (readBit x) (readBit y) ha hb
    apply gate_agree h hh
    · simp only [read_push, hx, hy, h₀, if_pos rfl, first]
    · simp only [read_push, hx, hy, first, hc]
  by_cases h₁ : pin h 1 = 10
  · refine ⟨pin g 0, pin g 1, pin h 0, ?_⟩
    intro x y hx hy ha hb hc
    have first := gate_agree g hg (readBit x) (readBit y) ha hb
    apply gate_agree h hh
    · simp only [read_push, hx, hy, if_neg h₀, hc]
    · simp only [read_push, hx, hy, h₁, if_pos rfl, first]
  · refine ⟨pin h 0, pin h 1, pin h 0, ?_⟩
    intro x y hx hy ha hb _
    apply gate_agree h hh
    · simpa only [read_push, hx, hy, if_neg h₀] using ha
    · simpa only [read_push, hx, hy, if_neg h₁] using hb

private theorem two_scope (g h : Gate) (hg : g.inputs.length ≤ 2)
    (hh : h.inputs.length ≤ 2) (i : ℕ) : Scope (fun x => readBit (push (push x g) h) i) := by
  have len (x : List Bool) (hx : x.length = 10) : (push x g).length = 11 := by simp [push, hx]
  by_cases hi : i = 11
  · obtain ⟨a, b, c, H⟩ := second_scope g h hg hh
    refine ⟨a, b, c, ?_⟩
    intro x y hx hy ha hb hc
    rw [read_push (push x g) h i, read_push (push y g) h i, len x hx, len y hy]
    simpa only [if_pos hi] using H x y hx hy ha hb hc
  · obtain ⟨a, b, c, H⟩ := one_scope g hg i
    refine ⟨a, b, c, ?_⟩
    intro x y hx hy ha hb hc
    change readBit (push (push x g) h) i = readBit (push (push y g) h) i
    rw [read_push (push x g) h i, read_push (push y g) h i, len x hx, len y hy]
    simpa only [if_neg hi] using H x y hx hy ha hb hc

theorem threeRaw (C : Circuit) (hs : C.size ≤ 2) (hf : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ a b c : ℕ, ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      x.getD a false = y.getD a false → x.getD b false = y.getD b false →
      x.getD c false = y.getD c false → C.eval x = C.eval y := by
  change Scope (fun x => C.eval x)
  rcases C with ⟨gs, i⟩
  rcases gs with _ | ⟨g, tail⟩
  · exact raw_scope i
  rcases tail with _ | ⟨h, more⟩
  · exact one_scope g (hf g (by simp)) i
  rcases more with _ | ⟨third, tail⟩
  · exact two_scope g h (hf g (by simp)) (hf h (by simp)) i
  · simp [Circuit.size] at hs <;> omega

end CoTwoGateSupport

namespace CoTwoGateCells

open PEqualNP.Represents

private def pos : Fin 4 → Fin 5 × Fin 5 :=
  ![(3, 0), (4, 1), (3, 0), (4, 1)]

private def neg : Fin 4 → Fin 5 × Fin 5 :=
  ![(0, 0), (1, 1), (3, 2), (4, 3)]

/-- The four changes use disjoint pairs of wires; class 4 contains the other wires. -/
private def wireClass : Fin 11 → Fin 5 := ![0, 1, 4, 0, 1, 2, 3, 2, 3, 4, 4]

private theorem missed : ∀ a b c : Fin 5, ∃ k : Fin 4,
    a ≠ k.castSucc ∧ b ≠ k.castSucc ∧ c ≠ k.castSucc := by
  decide +kernel

private theorem stable : ∀ (k : Fin 4) (a : Fin 11), wireClass a ≠ k.castSucc →
    (oneEach (pos k).1 (pos k).2).getD a.val false =
    (oneEach (neg k).1 (neg k).2).getD a.val false := by
  decide +kernel

private theorem changes : ∀ k : Fin 4,
    Nat.testBit 2129920 (5 * (pos k).1.val + (pos k).2.val) ≠
    Nat.testBit 2129920 (5 * (neg k).1.val + (neg k).2.val) := by
  decide +kernel

theorem insufficient (a b c : Fin 11) : ∃ u v u' v' : Fin 5,
    (oneEach u v).getD a.val false = (oneEach u' v').getD a.val false ∧
    (oneEach u v).getD b.val false = (oneEach u' v').getD b.val false ∧
    (oneEach u v).getD c.val false = (oneEach u' v').getD c.val false ∧
    Nat.testBit 2129920 (5 * u.val + v.val) ≠
      Nat.testBit 2129920 (5 * u'.val + v'.val) := by
  obtain ⟨k, ha, hb, hc⟩ := missed (wireClass a) (wireClass b) (wireClass c)
  exact ⟨(pos k).1, (pos k).2, (neg k).1, (neg k).2,
    stable k a ha, stable k b hb, stable k c hc, changes k⟩

end CoTwoGateCells

namespace CoTwoGateConclusion

private def clip (i : Nat) : Fin 11 := ⟨min i 10, by omega⟩

private theorem getD_clip (w : List Bool) (hw : w.length = 10) (i : Nat) :
    w.getD (clip i).val false = w.getD i false := by
  by_cases hi : i ≤ 10
  · simp only [clip, Nat.min_eq_left hi]
  · have hti : 10 ≤ i := by omega
    have hc : (clip i).val = 10 := by simp only [clip, Nat.min_eq_right hti]
    rw [hc, List.getD_eq_default w false (by omega : w.length ≤ 10),
      List.getD_eq_default w false (by omega : w.length ≤ i)]

theorem impossible (C : PEqualNP.CircuitLowerBounds.Circuit) (hs : C.size ≤ 2)
    (ha : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2129920 (5 * i.val + j.val)) C) : False := by
  have hf : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := fun g hg => (ha g hg).2
  obtain ⟨a, b, c, dep⟩ := CoTwoGateSupport.threeRaw C hs hf
  obtain ⟨u, v, u', v', ea, eb, ec, hdiff⟩ :=
    CoTwoGateCells.insufficient (clip a) (clip b) (clip c)
  let x := PEqualNP.Represents.oneEach u v
  let y := PEqualNP.Represents.oneEach u' v'
  have hx : x.length = 10 := by simp [x, PEqualNP.Represents.oneEach]
  have hy : y.length = 10 := by simp [y, PEqualNP.Represents.oneEach]
  have unclip (i : Nat) (h : x.getD (clip i).val false = y.getD (clip i).val false) :
      x.getD i false = y.getD i false :=
    (getD_clip x hx i).symm.trans (h.trans (getD_clip y hy i))
  have same := dep x y hx hy (unclip a ea) (unclip b eb) (unclip c ec)
  exact hdiff ((hrep u v).symm.trans (same.trans (hrep u' v')))

end CoTwoGateConclusion

end PEqualNP.Outside.L_meta_61575_aux

open PEqualNP.Outside.L_meta_61575_aux in
theorem PEqualNP.Outside.L_meta_61575 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 2 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2129920 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hmono, _hback, hsize, hrep⟩
  exact CoTwoGateConclusion.impossible C hsize hmono hrep
