import PEqualNP.Defs

namespace Co2859Adaptive

variable {α β : Type*}

def Good (answer : α → β → ℕ) : ℕ → List α → Prop
  | 0, S => ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  | d + 1, S => ∀ q : β, ∃ r : ℕ,
      Good answer d (S.filter (fun a => decide (answer a q = r)))

theorem Good.mono {answer : α → β → ℕ} {d : ℕ} {S T : List α}
    (good : Good answer d S) (incl : ∀ a ∈ S, a ∈ T) : Good answer d T := by
  induction d generalizing S T with
  | zero =>
    obtain ⟨a, ha, b, hb, hab⟩ := good
    exact ⟨a, incl a ha, b, incl b hb, hab⟩
  | succ d ih =>
    intro q
    obtain ⟨r, hr⟩ := good q
    refine ⟨r, ih (S := _) (T := _) hr ?_⟩
    intro a ha
    obtain ⟨haS, hval⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨incl a haS, hval⟩

theorem Good.map {answer : α → β → ℕ} {d : ℕ} {S : List α}
    (good : Good answer d S) (f : α → α) (g : β → β)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (agree : ∀ a q, answer (f a) (g q) = answer a q) :
    Good answer d (S.map f) := by
  induction d generalizing S with
  | zero =>
    obtain ⟨a, ha, b, hb, hab⟩ := good
    exact ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩,
      f b, List.mem_map.mpr ⟨b, hb, rfl⟩, fun h => hab (hf h)⟩
  | succ d ih =>
    intro query
    obtain ⟨q, rfl⟩ := hg query
    obtain ⟨r, hr⟩ := good q
    have mapped := ih (S := S.filter (fun a => decide (answer a q = r))) hr
    refine ⟨r, Good.mono mapped ?_⟩
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    obtain ⟨haS, hval⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨a, haS, rfl⟩, by simpa only [agree] using hval⟩

theorem indistinguishable_from (answer : α → β → ℕ) (ask : List ℕ → β)
    {d : ℕ} {S : List α} (history : List ℕ) (good : Good answer d S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ((fun h : List ℕ => answer a (ask h) :: h)^[d]) history =
      ((fun h : List ℕ => answer b (ask h) :: h)^[d]) history := by
  induction d generalizing S history with
  | zero =>
    obtain ⟨a, ha, b, hb, hab⟩ := good
    exact ⟨a, ha, b, hb, hab, rfl⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := good (ask history)
    obtain ⟨a, ha, b, hb, hab, same⟩ :=
      ih (S := S.filter (fun a => decide (answer a (ask history) = r)))
        (history := r :: history) hr
    obtain ⟨haS, haVal⟩ := List.mem_filter.mp ha
    obtain ⟨hbS, hbVal⟩ := List.mem_filter.mp hb
    have ea : answer a (ask history) = r := by simpa using haVal
    have eb : answer b (ask history) = r := by simpa using hbVal
    refine ⟨a, haS, b, hbS, hab, ?_⟩
    simpa only [Function.iterate_succ_apply, ea, eb] using same

theorem indistinguishable (answer : α → β → ℕ) (ask : List ℕ → β)
    {d : ℕ} {S : List α} (good : Good answer d S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ((fun h : List ℕ => answer a (ask h) :: h)^[d]) [] =
      ((fun h : List ℕ => answer b (ask h) :: h)^[d]) [] :=
  indistinguishable_from answer ask [] good

end Co2859Adaptive
