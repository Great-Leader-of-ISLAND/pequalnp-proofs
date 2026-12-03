import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas), #142044 (Junko Tambo), and #142075 (Uwe Schwarz), Apache-2.0.
-/

namespace PEqualNP.Outside.V_meta_124744__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section LiveNB

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def buildNB : Bool → ℕ → Finset α → Prop
  | _, 0, av => goal ∈ av
  | nb, k + 1, av => buildNB nb k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildNB nb k (insert z av)) ∨
      (nb = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildNB false k (insert z av))

def reachAvNB : Bool → ℕ → Finset α → Finset α → Prop
  | _, 0, av0, av => av ⊆ av0
  | used, u + 1, av0, av => reachAvNB used u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvNB used u (insert z av0) av) ∨
      (used = true ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvNB false u (insert z av0) av)

def stepOkNB : Bool → Finset α → α → Prop
  | false, A, z => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true, A, z => ∃ a, A = {a} ∧ z ∈ uop a

def liveStepNB (u : Bool) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkNB bop uop u A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTraceNB : Bool → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nb, z :: zs, s =>
      (∃ s', liveStepNB bop uop false s z s' ∧ liveTraceNB nb zs s') ∨
      (nb = true ∧ ∃ s', liveStepNB bop uop true s z s' ∧ liveTraceNB false zs s')

variable {bop uop goal}

theorem buildNB_mono {nb : Bool} {k n : ℕ} {av : Finset α} (h : buildNB bop uop goal nb k av) (hle : k ≤ n) :
    buildNB bop uop goal nb n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem buildNB_nb_mono {k : ℕ} {av : Finset α} (h : buildNB bop uop goal false k av) :
    buildNB bop uop goal true k av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem buildNB_subset {nb : Bool} {k : ℕ} {av1 av2 : Finset α} (h : buildNB bop uop goal nb k av1) (hsub : av1 ⊆ av2) :
    buildNB bop uop goal nb k av2 := by
  induction k generalizing nb av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hnb, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hnb, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAvNB_subset_right {used : Bool} {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvNB bop uop used u av0 av1) (hsub : av2 ⊆ av1) : reachAvNB bop uop used u av0 av2 := by
  induction u generalizing used av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hu, a, ha, z, hz, ih tail⟩)

theorem reachAvNB_used_mono {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop false u av0 av) :
    reachAvNB bop uop true u av0 av := by
  induction u generalizing av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem reachAvNB_buildNB {nb : Bool} {u m : ℕ} {av0 av : Finset α}
    (hr : reachAvNB bop uop (!nb) u av0 av) (hb : buildNB bop uop goal nb m av) :
    buildNB bop uop goal true (u + m) av0 := by
  have go : ∀ (used nb' : Bool) (u : ℕ) (av0 : Finset α),
      (used = true → nb' = false) →
      reachAvNB bop uop used u av0 av → buildNB bop uop goal nb' m av →
      buildNB bop uop goal (used || nb') (u + m) av0 := by
    intro used nb' u; induction u generalizing used with
    | zero =>
      intro av0 _ hr hb
      have hsub := buildNB_subset hb hr
      rw [Nat.zero_add]
      cases used <;> cases nb' <;> simp only [Bool.false_or, Bool.true_or] at *
      · exact hsub
      · exact hsub
      · exact buildNB_nb_mono hsub
      · exact hsub
    | succ u ih =>
      intro av0 hdisj hr hb
      rw [Nat.succ_add]
      rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
      · exact Or.inl (ih used av0 hdisj skip hb)
      · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih used (insert z av0) hdisj tail hb⟩)
      · subst hu
        have hnb0 : nb' = false := hdisj rfl
        subst hnb0
        have htl := ih false (insert z av0) (fun h => Bool.noConfusion h) tail hb
        exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz, htl⟩)
  have hres := go (!nb) nb u av0 (by cases nb <;> simp) hr hb
  cases nb <;> simpa using hres

theorem reachAvNB_snoc_noop {used : Bool} {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop used u av0 av) :
    reachAvNB bop uop used (u + 1) av0 av := Or.inl h

theorem reachAvNB_snoc_bop {used : Bool} {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop used u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvNB bop uop used (u + 1) av0 (insert z av) := by
  induction u generalizing used av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hu, x, hx, w, hw, ih tail⟩)

theorem reachAvNB_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop false u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvNB bop uop true (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem liveStepNB_reachAvNB_bop {used : Bool} {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvNB bop uop used u av0 s) (hs : liveStepNB bop uop false s z s') :
    reachAvNB bop uop used (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAvNB_subset_right (reachAvNB_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)

theorem liveStepNB_reachAvNB_uop {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvNB bop uop false u av0 s) (hs : liveStepNB bop uop true s z s') :
    reachAvNB bop uop true (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAvNB_subset_right (reachAvNB_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTraceNB_nb_mono {zs : List α} {s : Finset α} (h : liveTraceNB bop uop goal false zs s) :
    liveTraceNB bop uop goal true zs s := by
  induction zs generalizing s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', hs, htl⟩ | ⟨hfl, _⟩
    · exact Or.inl ⟨s', hs, ih htl⟩
    · exact Bool.noConfusion hfl

theorem liveTraceNB_to_liveTrace {nb : Bool} {zs : List α} {s : Finset α}
    (h : liveTraceNB bop uop goal nb zs s) : liveTrace bop uop goal zs s := by
  induction zs generalizing nb s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩ | ⟨_, s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inl hok, hout, hs, rfl⟩, ih htl⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inr hok, hout, hs, rfl⟩, ih htl⟩

theorem liveTraceNB_false_to_mono {zs : List α} {s : Finset α}
    (h : liveTraceNB bop uop goal false zs s) : liveTrace bop (fun _ => ∅) goal zs s := by
  induction zs generalizing s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩ | ⟨hfl, _⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inl hok, hout, hs, rfl⟩, ih htl⟩
    · exact Bool.noConfusion hfl

theorem compress_traceNB {nb : Bool} {k : ℕ} {av : Finset α} (h : buildNB bop uop goal nb k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceNB bop uop goal nb zs s := by
  induction k generalizing nb av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hnb, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, Or.inl ⟨insert z rest,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · subst hnb
      obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTraceNB_nb_mono htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, Or.inr ⟨rfl, insert z rest,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTraceNB_to_buildNB {nb : Bool} {zs : List α} {s : Finset α} (h : liveTraceNB bop uop goal nb zs s) :
    buildNB bop uop goal nb zs.length s := by
  induction zs generalizing nb s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩, htl⟩ |
                  ⟨hnb, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildNB_subset hb hsub⟩)
    · subst hnb
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inr ⟨rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildNB_subset hb hsub⟩)

end LiveNB

section PorNB

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPorNB (u : Bool) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkNB bop uop u A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePorNB : Bool → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nb, ls, z :: zs, s =>
      (∃ s', liveStepPorNB bop uop false ls s z s' ∧ livePorNB nb z zs s') ∨
      (nb = true ∧ ∃ s', liveStepPorNB bop uop true ls s z s' ∧ livePorNB false z zs s')

def traceReachNB : Bool → List ℕ → Finset ℕ → Finset ℕ → Prop
  | used, [], s0, s => used = false ∧ s = s0
  | used, z :: zs, s0, s =>
      (∃ sm, liveStepNB bop uop false s0 z sm ∧ traceReachNB used zs sm s) ∨
      (used = true ∧ ∃ sm, liveStepNB bop uop true s0 z sm ∧ traceReachNB false zs sm s)

variable {bop uop goal}

theorem livePorNB_to_traceNB {nb : Bool} {ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorNB bop uop goal nb ls zs s) : liveTraceNB bop uop goal nb zs s := by
  induction zs generalizing nb ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩ | ⟨hnb, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    · exact Or.inl ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · exact Or.inr ⟨hnb, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shortenNB {u1 u2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStepNB bop uop u1 s0 z1 s1) (h2 : liveStepNB bop uop u2 s1 z2 s2)
    (hnot : ¬ liveStepPorNB bop uop u2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepNB bop uop u1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepNB bop uop u2 s0 z2 sm ∧ liveStepNB bop uop u1 sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

lemma traceReachNB_snoc {u1 u2 : Bool} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (hdisj : u1 = true → u2 = false)
    (h1 : traceReachNB bop uop u1 p s0 s1) (h2 : liveStepNB bop uop u2 s1 z s2) :
    traceReachNB bop uop (u1 || u2) (p ++ [z]) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil =>
    rcases h1 with ⟨rfl, rfl⟩
    cases u2
    · exact Or.inl ⟨s2, h2, rfl, rfl⟩
    · exact Or.inr ⟨rfl, s2, h2, rfl, rfl⟩
  | cons w p ih =>
    rcases h1 with ⟨sm, hs, htr⟩ | ⟨hu1, sm, hs, htr⟩
    · exact Or.inl ⟨sm, hs, ih hdisj htr⟩
    · subst hu1
      have hu2 : u2 = false := hdisj rfl
      subst hu2
      exact Or.inr ⟨rfl, sm, hs, ih (fun h => Bool.noConfusion h) htr⟩

lemma traceReachNB_to_liveTraceNB {used nb : Bool} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (hdisj : used = true → nb = false)
    (h1 : traceReachNB bop uop used p s0 s1) (h2 : liveTraceNB bop uop goal nb q s1) :
    liveTraceNB bop uop goal true (p ++ q) s0 := by
  induction p generalizing used s0 with
  | nil =>
    rcases h1 with ⟨rfl, rfl⟩
    cases nb
    · exact liveTraceNB_nb_mono h2
    · exact h2
  | cons w p ih =>
    rcases h1 with ⟨sm, hs, htr⟩ | ⟨hu, sm, hs, htr⟩
    · exact Or.inl ⟨sm, hs, ih hdisj htr⟩
    · subst hu
      have hnb0 : nb = false := hdisj rfl
      subst hnb0
      have htl : liveTraceNB bop uop goal false (p ++ q) sm := by
        clear hdisj hs ih
        induction p generalizing sm with
        | nil => rcases htr with ⟨_, rfl⟩; exact h2
        | cons y ps ihp =>
          rcases htr with ⟨sm', hs', htr'⟩ | ⟨hfl, _⟩
          · exact Or.inl ⟨sm', hs', ihp sm' htr'⟩
          · exact Bool.noConfusion hfl
      exact Or.inr ⟨rfl, sm, hs, htl⟩

lemma traceReachNB_reachAvNB {used : Bool} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachNB bop uop used p s0 s) :
    reachAvNB bop uop used p.length av0 s := by
  have go : ∀ (p : List ℕ) (u : ℕ) (u_pre u_rem : Bool) (s1 s2 : Finset ℕ),
      (u_pre = true → u_rem = false) →
      reachAvNB bop uop u_pre u av0 s1 → traceReachNB bop uop u_rem p s1 s2 →
      reachAvNB bop uop (u_pre || u_rem) (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u u_pre u_rem s1 s2 _ hr htr
      rcases htr with ⟨rfl, rfl⟩
      simpa using hr
    | cons z p ih =>
      intro u u_pre u_rem s1 s2 hdisj hr htr
      rcases htr with ⟨sm, hst, htl⟩ | ⟨hu, sm, hst, htl⟩
      · have hr' := liveStepNB_reachAvNB_bop hr hst
        have res := ih (u + 1) u_pre u_rem sm s2 hdisj hr' htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      · subst hu
        have hup : u_pre = false := by cases u_pre; rfl; exact False.elim (Bool.noConfusion (hdisj rfl))
        subst hup
        have hr' := liveStepNB_reachAvNB_uop hr hst
        have res := ih (u + 1) true false sm s2 (fun _ => rfl) hr' htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  have hres := go p 0 false used s0 s (fun h => Bool.noConfusion h) hsub h
  simpa using hres

lemma traceReachNB_split_last {used : Bool} {L : List ℕ} {z1 : ℕ} {s0 s : Finset ℕ}
    (h : traceReachNB bop uop used (L ++ [z1]) s0 s) :
    ∃ u_pre u1 s_prev, (u_pre = true → u1 = false) ∧ (u_pre || u1) = used ∧
      traceReachNB bop uop u_pre L s0 s_prev ∧ liveStepNB bop uop u1 s_prev z1 s := by
  induction L generalizing used s0 with
  | nil =>
    simp only [List.nil_append] at h
    rcases h with ⟨sm, hs1, hsm⟩ | ⟨hu, sm, hs1, hsm⟩
    · rcases hsm with ⟨rfl, rfl⟩
      exact ⟨false, false, s0, fun h => Bool.noConfusion h, rfl, ⟨rfl, rfl⟩, hs1⟩
    · subst hu; rcases hsm with ⟨_, rfl⟩
      exact ⟨false, true, s0, fun h => Bool.noConfusion h, rfl, ⟨rfl, rfl⟩, hs1⟩
  | cons w L ih =>
    rcases h with ⟨sm, hsw, htl⟩ | ⟨hu, sm, hsw, htl⟩
    · obtain ⟨u_pre, u1, s_prev, hdisj, hor, htr_p, hst1⟩ := ih htl
      exact ⟨u_pre, u1, s_prev, hdisj, hor, Or.inl ⟨sm, hsw, htr_p⟩, hst1⟩
    · subst hu
      obtain ⟨u_pre, u1, s_prev, _, hor, htr_p, hst1⟩ := ih htl
      have hu0 : u_pre = false ∧ u1 = false := by cases u_pre <;> cases u1 <;> simp at hor ⊢
      obtain ⟨rfl, rfl⟩ := hu0
      exact ⟨true, false, s_prev, fun _ => rfl, rfl, Or.inr ⟨rfl, sm, hsw, htr_p⟩, hst1⟩

lemma suffix_por_of_minNB {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceNB bop uop goal true zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTraceNB bop uop goal true ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx pfx : List ℕ) (used : Bool) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReachNB bop uop used pfx s0 s →
      liveTraceNB bop uop goal (!used) sfx s →
      livePorNB bop uop goal (!used) (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx used s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx used s heq_full hlen hreach htr
    have step_case : ∀ (u2 : Bool) (s_next : Finset ℕ),
        (used = true → u2 = false) →
        liveStepNB bop uop u2 s z2 s_next →
        liveTraceNB bop uop goal (!(used || u2)) sfx s_next →
        liveStepPorNB bop uop u2 (pfx.getLastD 0) s z2 s_next ∧
        livePorNB bop uop goal (!(used || u2)) z2 sfx s_next := by
      intro u2 s_next hdisj2 hst2 htr_tl
      have hpor2 : liveStepPorNB bop uop u2 (pfx.getLastD 0) s z2 s_next := by
        cases hpeq : pfx.reverse with
        | nil =>
          have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
          subst hp
          rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
          exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
        | cons z1 prev_rev =>
          have hp : pfx = prev_rev.reverse ++ [z1] := by
            have := congrArg List.reverse hpeq; simpa using this
          have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
          rw [hlast]
          by_contra hnot
          rw [hp] at hreach
          obtain ⟨u_pre, u1, s_prev, hdisj1, hor1, hr_prev, hst1⟩ := traceReachNB_split_last hreach
          rcases swap_or_shortenNB hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
          · have hr_av : reachAvNB bop uop u_pre prev_rev.reverse.length av0 s' :=
              reachAvNB_subset_right (traceReachNB_reachAvNB hs0 hr_prev) hs'sub
            have htr_short : liveTraceNB bop uop goal (!u_pre) (z1 :: sfx) s' := by
              subst hor1
              cases u1
              · refine Or.inl ⟨s_next, hst_short, ?_⟩
                cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
                · exact htr_tl
                · exact liveTraceNB_nb_mono htr_tl
                · exact htr_tl
              · have hup0 : u_pre = false := by cases u_pre; rfl; exact False.elim (Bool.noConfusion (hdisj1 rfl))
                subst hup0
                simp at hdisj2 htr_tl
                subst hdisj2
                exact Or.inr ⟨rfl, s_next, hst_short, by simpa using htr_tl⟩
            have hb_tl : buildNB bop uop goal (!u_pre) (1 + sfx.length) s' := by
              simpa [Nat.add_comm] using liveTraceNB_to_buildNB htr_short
            have hinv_u : reachAvNB bop uop (!(!u_pre)) prev_rev.reverse.length av0 s' := by simpa using hr_av
            have hb_all : buildNB bop uop goal true (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
              reachAvNB_buildNB hinv_u hb_tl
            obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceNB hb_all
            have hlt_t : zs'.length < t := by
              rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
            exact hmin_len zs' hlt_t s_w hs_w htr_w
          · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
            have htr_pair : liveTraceNB bop uop goal (!u_pre) (z2 :: z1 :: sfx) s_prev := by
              subst hor1
              cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
              · exact Or.inl ⟨sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
              · exact Or.inr ⟨rfl, sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
              · exact Or.inl ⟨sm, hst_a, Or.inr ⟨rfl, s_next, hst_b, htr_tl⟩⟩
              · exact Or.inl ⟨sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
            have htr_ys : liveTraceNB bop uop goal true ys s0 :=
              traceReachNB_to_liveTraceNB (by cases u_pre <;> simp) hr_prev htr_pair
            have hlen_ys : ys.length = t := by
              rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hlex : listLex ys full_zs := by
              have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
              rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
            exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
      have hreach' : traceReachNB bop uop (used || u2) (pfx ++ [z2]) s0 s_next :=
        traceReachNB_snoc hdisj2 hreach hst2
      have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
      have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
      have htl_por := ih (pfx ++ [z2]) (used || u2) s_next heq' hlen hreach' htr_tl
      rw [hlast'] at htl_por
      exact ⟨hpor2, htl_por⟩
    rcases htr with ⟨s_next, hst2, htr_tl⟩ | ⟨hnb, s_next, hst2, htr_tl⟩
    · have ⟨hpor2, htl_por⟩ := step_case false s_next (fun _ => rfl) hst2 (by simpa using htr_tl)
      exact Or.inl ⟨s_next, hpor2, by simpa using htl_por⟩
    · have hu0 : used = false := by cases used; rfl; simp at hnb
      subst hu0
      have ⟨hpor2, htl_por⟩ := step_case true s_next (fun h => Bool.noConfusion h) hst2 (by simpa using htr_tl)
      exact Or.inr ⟨rfl, s_next, hpor2, by simpa using htl_por⟩

theorem exists_min_porNB {k : ℕ} {av0 : Finset ℕ} (h : buildNB bop uop goal true k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePorNB bop uop goal true 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceNB h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceNB bop uop goal true zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceNB bop uop goal true zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceNB bop uop goal true zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceNB bop uop goal true xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_minNB hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end PorNB

section NB1Kernel

theorem liveTraceNB_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (nb : Bool) (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceNB (bopM M) (uopM M) target nb zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildNB (bopM M') (uopM M') (target &&& M') nb m av := by
  intro nb zs; induction zs generalizing nb with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                    ⟨hnb, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih nb (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih nb (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih nb (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · subst hnb
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildNB_nb_mono hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildNB_nb_mono hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨rfl, a', ha', z &&& M', hz', hb'⟩)⟩

lemma ncuts0_of_mono {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hm := liveTraceNB_false_to_mono h
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) (fun _ _ hz => False.elim (Finset.notMem_empty _ hz)) hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

def reach1W0 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a.tt target)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W0 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a.tt target)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq a.tt target)
        (orB (Nat.beq b.tt target)
        (orB (Nat.beq (Nat.land a.tt b.tt) target)
             (Nat.beq (Nat.lor a.tt b.tt) target))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

lemma reach1W0_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W0 target ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W0, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ | ⟨hfl, _⟩
    · change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W0, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · exact Bool.noConfusion hfl

lemma reach2W0_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W0 target ws = true := by
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W0_complete hnd h h1
    cases ws with
    | nil => simp [reach1W0] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach1W0, reach2W0] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W0, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
        | cons _ _ => simp [reach1W0] at hr1
  · have hlen2 : zs.length = 2 := by omega
    match zs, hlen2, h with
    | [z1, z2], _, h =>
      rcases h with ⟨s1, ⟨A1, r1, ⟨a, b, hab, rfl, hz1⟩, hout1, hs0, rfl⟩, htl1⟩ | ⟨hfl, _⟩
      · rcases htl1 with ⟨s2, ⟨A2, r2, ⟨u, v, huv, rfl, hz2⟩, hout2, hs1, rfl⟩, htl2⟩ | ⟨hfl, _⟩
        · change insert z2 r2 = {target} at htl2
          have hz2_nr2 : z2 ∉ r2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
          have hr2_0 : r2 = ∅ := by
            have hc := congrArg Finset.card htl2
            rw [Finset.card_insert_of_notMem hz2_nr2, Finset.card_singleton] at hc
            exact Finset.card_eq_zero.mp (by omega)
          subst hr2_0
          have hz2_eq : z2 = target := Finset.singleton_injective (by simpa using htl2)
          subst hz2_eq
          have hs1' : insert z1 r1 = {u, v} := by simpa using hs1
          have hz1_nr1 : z1 ∉ r1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
          have hr1_card : r1.card = 1 := by
            have hc := congrArg Finset.card hs1'
            rw [Finset.card_insert_of_notMem hz1_nr1, Finset.card_pair huv] at hc; omega
          obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hr1_card
          have hz1_nc : z1 ≠ c := fun he => hz1_nr1 (he ▸ Finset.mem_singleton_self _)
          have huv_eq : ({u, v} : Finset ℕ) = {z1, c} := by simpa using hs1'.symm
          have hz2_zc : z2 ∈ bopM M z1 c := by
            have hu : u ∈ ({z1, c} : Finset ℕ) := huv_eq ▸ by simp
            have hv : v ∈ ({z1, c} : Finset ℕ) := huv_eq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact hz2
            · exact bopM_comm M u v ▸ hz2
            · exact absurd rfl huv
          have hcard_s : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          by_cases hc_ab : c = a ∨ c = b
          ·                                                                                                                            
            have hs0' : (ws.map W.tt).toFinset = {a, b} := by
              rw [hs0]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; rcases hc_ab with rfl | rfl <;> tauto
            have hlen : ws.length = 2 := by rw [← hcard_s, hs0', Finset.card_pair hab]
            have hz2_simpl : z2 = a ∨ z2 = b ∨ z2 = (a &&& b) ∨ z2 = (a ||| b) := by
              simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2_zc
              rcases hz1.1 with hz1e | hz1e <;> rcases hc_ab with hce | hce <;> rcases hz2_zc.1 with he | he
              · right; right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; right; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; right; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
            match ws, hlen, hs0' with
            | [x, y], _, hs0' =>
              have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs0'
              have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
                have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
                have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
                rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
                  first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
              simp only [reach2W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hz2_simpl with he | he | he | he <;> simp [he]
              · rcases hz2_simpl with he | he | he | he
                · exact Or.inr (Or.inl he.symm)
                · exact Or.inl he.symm
                · exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm, ← he])))
                · exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm, ← he])))
          ·                                                                                  
            have hca : c ≠ a := fun h => hc_ab (Or.inl h)
            have hcb : c ≠ b := fun h => hc_ab (Or.inr h)
            have hlen3 : ws.length = 3 := by
              rw [← hcard_s, hs0]
              have h1 : (({a, b} : Finset ℕ) ∪ {c}) = insert c {a, b} := by ext x; simp; tauto
              rw [h1, Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
            have h3 := reach2W_complete hnd hsub ht0 ht1 (liveTraceNB_to_liveTrace h) (by omega)
            match ws, hlen3, h3 with
            | [x, y, w], _, h3 => exact h3
        · exact Bool.noConfusion hfl
      · exact Bool.noConfusion hfl

def uOneG0 (m60 guard : ℕ) (maxNext sz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0) fun baseZ0 =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (next0 tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ0 m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (next0 tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ0 a.s0) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL0 (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG0 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL0 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
      (porOk1 ls a.tt tt)

def uAux0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut0 =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut0 a.s0)) true
        (uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
    rem pre preCut0

def kidsUOne0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ0 := Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60 then [⟨tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨tt, pza, nw :: a :: r⟩] else [])

def kidsU0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU0 cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)

theorem uOne0_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
      (kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next0 s.ls s.pz s.ws) := by
  unfold uOne0 uOneL0 uOneG0 kidsUOne0
  simp only [st_eq, brec, revK_eq, orB_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, List.any_cons, List.any_nil, Bool.or_false, hd, Bool.and_assoc]

theorem uAux0_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux0 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
        (kidsU0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next0 s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    change Bool.rec (motive := fun _ => Bool)
      (uAux0 cell m60 guard maxNext sz ls pz next0 ws post (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post) = _
    rw [brec, ih, uOne0_eq]
    simp only [kidsU0, List.any_append]
    cases (kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next0 s.ls s.pz s.ws) <;> simp

lemma mem_kidsU0_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut0 : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne0 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU0 cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut0 := by
  intro l0; induction l0 with
  | nil => intro acc accCut0 post c hc; simp only [List.nil_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢; exact List.mem_append_left _ hc
  | cons x l0 ih =>
    intro acc accCut0 post c hc
    simp only [List.cons_append, kidsU0, List.mem_append]; right
    apply ih (x :: acc) (Nat.lor accCut0 x.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc

structure StB where
  nb : Bool
  ls : ℕ
  pz : ℕ
  ws : List W

def stepMono (cell target m60 guard : ℕ) (nk : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    orB (isGoalW target ws) (bOuter cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)

def stepNB1 (cell target m60 guard : ℕ) (nk : ℕ)
    (next1 next0 : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
               (uAux0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptPair (cell target ngoal m60 guard : ℕ) :
    ℕ → (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool) :=
  Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
    (fun _ _ ws => isGoalW target ws, fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
        (fun _ _ ws => reach1W target ngoal ws, fun _ _ ws => reach1W0 target ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
            (fun _ _ ws => reach2W cell target ngoal ws, fun _ _ ws => reach2W0 target ws)
            (fun k2 _ =>
              Prod.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
                (fun ih1 ih0 =>
                  (stepNB1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
                   stepMono cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
                ih)
            k1)
        k)

def noptNB (cell target ngoal m60 guard : ℕ) (nb : Bool) (k ls pz : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (noptPair cell target ngoal m60 guard k).2
    (noptPair cell target ngoal m60 guard k).1
    nb ls pz ws

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : StB) : List StB :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if st0.nb then
    if Nat.beq sz (Nat.succ maxNext) then
      if Nat.beq (ncuts false st0.ws) m60 then
        (kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨true, c.ls, c.pz, c.ws⟩)
      else []
    else
      (kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨true, c.ls, c.pz, c.ws⟩) ++
      (kidsU0 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨false, c.ls, c.pz, c.ws⟩)
  else
    (kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨false, c.ls, c.pz, c.ws⟩)

theorem stepNB_eq (cell target ngoal m60 guard : ℕ) (k : ℕ) (st0 : StB) :
    noptNB cell target ngoal m60 guard st0.nb (k + 3) st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard (k + 2) st0).any
        (fun s => noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws)) := by
  cases hnb : st0.nb
  · unfold noptNB kidsLB
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    change stepMono cell target m60 guard (k + 2) (noptPair cell target ngoal m60 guard (k + 2)).2 st0.ls st0.pz st0.ws = _
    unfold stepMono
    simp only [st_eq, orB_eq, bOuter_eq, List.any_map, Function.comp_def]
  · unfold noptNB kidsLB
    simp only [hnb, ↓reduceIte]
    change stepNB1 cell target m60 guard (k + 2)
      (noptPair cell target ngoal m60 guard (k + 2)).1
      (noptPair cell target ngoal m60 guard (k + 2)).2 st0.ls st0.pz st0.ws = _
    unfold stepNB1
    simp only [st_eq, orB_eq, brec, bOuter_eq, uAux0_eq]
    congr 1
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ (k + 2)))
    · simp [List.any_append, List.any_map, Function.comp_def]
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp [List.any_map, Function.comp_def]

theorem expand_refuteNB (cell target ngoal m60 guard k : ℕ) (L : List StB)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  rw [stepNB_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptNB cell target ngoal m60 guard c.nb (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

theorem noptNB_step1 (cell target ngoal m60 guard k : ℕ) (st0 : StB)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsLB cell m60 guard (k + 2) st0).all
      (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws) = true) :
    !noptNB cell target ngoal m60 guard st0.nb (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refuteNB cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

def LaneInvNB (nb : Bool) (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAvNB (bopM M_l) (uopM M_l) (!nb) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInvNB_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1))
    {nb : Bool} {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvNB nb avM_fn lanes k pz ws)
    (htr : liveTraceNB (bopM M) (uopM M) target nb zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceNB_proj_submat hsub_l ht0_l ht1_l nb zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvNB_buildNB hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildNB_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma laneInvNB_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nb : Bool} {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvNB nb avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInvNB nb avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAvNB (bopM M_l) (uopM M_l) (!nb) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAvNB_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAvNB_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInvNB_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvNB true avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvNB false avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAvNB (bopM M_l) (uopM M_l) true u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAvNB_used_mono (reachAvNB_snoc_noop hr_av), ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAvNB_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, reachAvNB_used_mono hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsLB {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1))
    {nb : Bool} {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvNB nb avM_fn lanes (k + 3) pz ws)
    (hpor : livePorNB (bopM M) (uopM M) target nb ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨nb, ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvNB c.nb avM_fn lanes (k + 2) c.pz c.ws ∧
        livePorNB (bopM M) (uopM M) target c.nb c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePorNB_to_traceNB hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvNB_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    rcases hpor with ⟨s', ⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩ |
                     ⟨hnb, s', ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
    · have htl_tr := livePorNB_to_traceNB htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
      have htr_card := liveTrace_card (liveTraceNB_to_liveTrace htl_tr)
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
          (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
          (cws.map W.tt).toFinset = insert z rest →
          (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
          ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
        intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
        unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' (hT rfl)
          simp [h0, m60]
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvNB nb avM_fn lanes (k + 2) c.pz c.ws ∧
              livePorNB (bopM M) (uopM M) target nb c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInvNB_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = b.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h1⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInvNB nb avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvNB_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
          have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
          have h31_all : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
            intro j hj
            have hrel : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
            have h32 := hge32 j hj
            have hzc1 : laneVal nw.c j ≤ 1 := ((WWF_c_bitLane hwf_nw).2 j hj).1
            omega
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
          · exact h32c
          · have hsb := laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hbc_bl.2 j hj).1; omega)
            rw [hsb.2 l hl] at h32c; omega
          · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hac_bl.2 j hj).1; omega)
            rw [hsa.2 l hl] at h32c; omega
          · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hac_bl.2 j hj).1; omega)
            have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
              rw [hsa.2 j hj]; have := h31_all j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
            rw [hsab.2 l hl, hsa.2 l hl] at h32c; omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hmem_one : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ []) l1.reverse post) post isOr := by
          have hr_of : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r, List.append_assoc]
          rw [hr_of]
          unfold kidsBOne
          have htt_eq : (if isOr = true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            rw [hz_eq]; cases isOr <;> rfl
          have hpor' : porOk ls a.tt b.tt z = true := hpor_b
          have hpz0_eq' : Nat.sub (Nat.add pz (Nat.land a.c b.c))
              (Nat.lor (if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a)
                (if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            simp only [pz0, nw, zc, za, zb]; cases isOr <;> rfl
          have hpz0_gd' : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          simp only [htt_eq, hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0_eq', hpz0_gd', hfr]
          have hnw_eq : (⟨z, if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                (Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a)
                (if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> rfl
          have hbz_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d = true then
                Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else
                Nat.land (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                    (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> cases isOr <;> rfl
          simp only [List.mem_append, hnw_eq, hbz_eq]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
          · left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc
              (fun h => Bool.noConfusion h)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut
              rw [lor_eq, Nat.or_assoc, Nat.or_comm (ncuts d r) (wsep d b)]; exact hcut
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut
              rw [lor_eq, Nat.or_assoc, Nat.or_comm (ncuts d r) (wsep d a)]; exact hcut
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            cases isOr
            · exact Or.inl hmem_one
            · exact Or.inr hmem_one
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      unfold kidsLB; simp only [lenW_eq]
      cases hnb : nb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcut_m : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 :=
          fun _ _ hwfc hfc => ncuts0_of_mono hp hwfc (hfc ▸ (hnb ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair hcut_m
          exact ⟨⟨false, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
        · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
          exact ⟨⟨false, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
      · simp only [↓reduceIte]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf (liveTraceNB_to_liveTrace htr) hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr))
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr))
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
    · subst hnb
      have htl_tr := livePorNB_to_traceNB htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
      have htr_card := liveTrace_card (liveTraceNB_to_liveTrace htl_tr)
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInvNB_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInvNB_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut0 : ncuts false cws = m60 := ncuts0_of_mono hp hwfc (hfc ▸ htl_tr)
      have hbase_cut0 : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne0 M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
        unfold kidsUOne0
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) = wsep false nw ||| ncuts false r := by
          rw [hbase_cut0, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut0
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
            rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut0; simp only [wsep] at hcut0
            change (nw.s0 ||| ncuts false r) ||| a.s0 = m60
            rw [Nat.or_assoc, Nat.or_comm (ncuts false r) a.s0]; exact hcut0
          simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU0 M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU0 M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU0_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsLB; simp only [lenW_eq, ↓reduceIte]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨false, z, cpz, cws⟩, List.mem_append_right _ (List.mem_map.mpr ⟨⟨z, cpz, cws⟩, hmem_un, rfl⟩),
        zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptNB_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1)) :
    ∀ (k : ℕ) (nb : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvNB nb avM_fn lanes k pz ws →
      livePorNB (bopM M) (uopM M) target nb ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptNB M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) nb k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nb ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    cases nb <;> simp [noptNB, noptPair, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nb ls pz zs ws hnd _ _ hpor hle
      cases nb
      · exact reach1W0_complete hnd (livePorNB_to_traceNB hpor) hle
      · exact reach1W_complete hnd (liveTraceNB_to_liveTrace (livePorNB_to_traceNB hpor)) hle
    | succ k =>
      cases k with
      | zero =>
        intro nb ls pz zs ws hnd hwf _ hpor hle
        cases nb
        · exact reach2W0_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePorNB_to_traceNB hpor) hle
        · exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (liveTraceNB_to_liveTrace (livePorNB_to_traceNB hpor)) hle
      | succ k =>
        intro nb ls pz zs ws hnd hwf hinv hpor hle
        have hst := stepNB_eq M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ⟨nb, ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsLB hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

end NB1Kernel

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes


namespace IndependentBranch124782

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def board : Nat := 68719476735
def target : Nat := 5551942363
def rootWords : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def rootBudget : Nat := 13
def childBudget : Nat := rootBudget - 1
def rootPairs : List (Nat × Nat) := mkPairs board target (List.range 36)
def rootCuts : Nat := 2 ^ rootPairs.length - 1
def rootAvailable : Finset Nat := rootWords.toFinset
deriving instance DecidableEq for StB


namespace JointReplay

structure Encoded where
  fuel : Nat
  nb : Bool
  last : Nat
  slots : List Nat
  edges : List Nat

structure Row where
  fuel : Nat
  state : StB
  edges : List Nat

def words : Array W := #[
  ⟨63, 1152921504606846975, 6111294430908698392423269904275506172185538772879305312739498603269542505933867963641856003, 1152815948269256700, 6111294430908698392423269904275506172185538772879305312739498603269542507086578355573522428, 0, 0, 0⟩,
  ⟨4032, 1329227995784915871750885555673497600, 24445177723634793569693079617102024688742155091517221250957994413078170023735471854567424012, 1328741203098694399218733981630464000, 24445177723634793569693079617102024688742155091517221252286248823490642950422054262154854412, 0, 0, 0⟩,
  ⟨4096, 0, 32593570298179724759590772822802699584989540122022961667943992550770893364980629139423232016, 0, 32593570298179724759590772822802699584989540122022961667943992550770893364980629139423232016, 0, 0, 0⟩,
  ⟨258048, 50216813883093446110684986157665546412945939748651995758592, 32593570298179724759590772822802699584989540122022961667943992550770893364980629139423232016, 50192293206127916915526108024833042712802285003451689598976, 32593570298179724759590772822802749752762069284410682035173884551309906023610887390806671376, 0, 0, 0⟩,
  ⟨16515072, 57896044618658097661568678621250507815948676947158950690909948448244288716800, 195561421789078348557544636936816197509937240732137770007663955304625360189883774836539392096, 57726422123971639414688872928094587263248366482761011933430552865767056998400, 195561421789078406114344266221997365319004475670804480555719973667698536141041058126364672096, 0, 0, 0⟩,
  ⟨16519168, 57896044618658097661568678621250507815948676947158950690909948448244288716800, 228154992087258073317135409759618897094926780854160731675607947855396253554864403975962624112, 57698151708190563040208905312568600504464981405361355473850653602020851712000, 228154992087258130817394207482647315944058784740853924656893811419156510346223159773377331312, 0, 0, 0⟩,
  ⟨1056964608, 62165404493327285650764683306567112508213064923033472347237715091916145122610107121664, 3911228435781566971150892738736323950198744814642755400153279106092507203797675496730787841920, 58522789159998375819243085603127406217867012960625431729949088944375051991245886849024, 3911228490661740797820358726457811849886444742163716398370670218752970000631634356612454418304, 0, 0, 0⟩,
  ⟨1056968704, 62165404493327285650764683306567112508213064923033472347237715091916145122610107121664, 3943822006079746695910483511559126649783734354764778361821223098643278097162656125870211073936, 58492434032220634903980405622265408665447462527605364724805017059812209548484518346752, 3943822060899210267024467668755254587747439177446638493998480201015597124870930100229140645776, 0, 0, 0⟩,
  ⟨1090785345, 2036973810929934862938176265628359808446455836647086582171460391357307432605151592066351103, 358529273279976972355498501050829695434884941342252578347383918058479827014786920533655552176, 2026032699728919556810757856169129749964245801329544932387770183865657720756691046999555919, 360544364868504876606181840497539595126366977108264581629987998034853835023695151035588312911, 0, 0, 0⟩,
  ⟨1090785407, 2036973810929934862938176265628359808446455836647086582171460391357307433758073096673165311, 364640567710885670747921770955105201607070480115131883660123416661749369520720788497297408179, 2025846203515265886819949587826074692149208130272995926993730009874322783633170142960451404, 366655286306986267658623493865128991182922440539030788931939416290140707654229055686545145676, 0, 0, 0⟩,
  ⟨1090789313, 2036973810929934862938176265628359808446455836647086583500688387142185526577095695184986111, 382974451003611765925191580667931720123627096433769799598341912471557997038522392388222976188, 2025286714874304876847524782796909518704095117103348912133211064934393208726926500852432707, 384988050622430440815948453967897179352588830831329410839107646214284597929399149694742855491, 0, 0, 0⟩,
  ⟨1091039297, 2036973810929934862938176265628410025260338930093197267157618056903720378544900244062109695, 358529273279976972355498501050829695434884941342252578347383918058479827014786920533655552176, 2026032699728919556810757856169179697050682273954508869714466691871369086494242495627558735, 360544364868504876606181840497539644803725966960068398819655233385318844809230505280848559951, 0, 0, 0⟩,
  ⟨1107038273, 2036973810929992758982794923726021377125077087154902530848407550307998342553599836355067903, 488903554472695871393861592342040493774843101830344425019159888261563400474709437091348480240, 2022054113837698735661896740135999552407830512829600348549032636154309582453106536366505743, 490910688889441276106202590898586471502533685768848723185409545983564021297062050327726423823, 0, 0, 0⟩,
  ⟨1107292225, 2036973810929992758982794923726071593938960180601013215834565215854411288493348488350826495, 488903554472695871393861592342040493774843101830344425019159888261563400474709437091348480240, 2022054113837698735661896740136049401411559123337783650363197814145220373571677183769870095, 490910688889441276106202590898586520983727259896418979104051718673999429933359442970537393935, 0, 0, 0⟩,
  ⟨2130972737, 2037035976334428190223827030311666375558964049712009615643807629072399348750274202173472767, 4009009146676106145429665057204732048953713435008824285157111083744819883892617384149057537968, 1914690726496904014121025687629902423195304231912600608911820769914878613915210277191710799, 4010801492152765525267683281549680187424545079422937476759290917655577241771697530501267486799, 0, 0, 0⟩,
  ⟨2131226689, 2037035976334428190223827030311716592372847143158120300629965294618812294690022854169231359, 4009009146676106145429665057204732048953713435008824285157111083744819883892617384149057537968, 1914690726496904014121025687629949623965920565267706751887640037506173890321299291529836623, 4010801492152765525267683281549680231609272428996201578360256398525213419378569959877947979855, 0, 0, 0⟩,
  ⟨2181570690, 1897079694019569889367529573397161287022950844825224910168170073783130435390242816, 4171976998167004769227618921318745546878661135618939093496831046498674350717520529846173698048, 1778508594640558105150948849915689491746514084358839198445265556704732927785664512, 4171976998168664706722880467639679915005095353315409170820723499985396711757146865266354784256, 0, 0, 0⟩,
  ⟨2181570751, 1897079694019569889367529573397161287022950844825224910168170074936051938923380735, 4178088292597913467620042191223021053050846674391818398809570545101943893223454397809815554051, 1778334906506702130857662842996527179546402116447999766250358959371800023071094780, 4178088292599573057739036025595368849163442567463888252197641319724276441067261945917034362876, 0, 0, 0⟩,
  ⟨2181574594, 1897079694019569889367529573397161287022950846154452904715183685180498673326325760, 4196422175890639562797312000935847571567403290710456314747789040911752520741256001700741122060, 1777813842105134207977804822239040242946066213961143386489124589399016472726568960, 4196422175892298110787502699462435651638484209909325496329556874780015586234873535972867934220, 0, 0, 0⟩,
  ⟨2181574786, 1897079694019569889367529573397161287022950844825224910168170073783130435390242816, 4204570568465184493987209694141548246463650675740962055164775039049445244082501158985596930064, 1777582257926659575586756813013490493345916922167695560072430365165057947257503744, 4204570568466842578809043443403354230516280495440630938164285205259421934739048144444721694736, 0, 0, 0⟩,
  ⟨2197561474, 1897137590064188545819736801568459588821908297260207225467453936941554528606453760, 4367538419956083117785163558255561744388598376351076863504495001803299710907404304682713090144, 1773004682166070920091488389978665669377523050233446023910942164707212266289725440, 4367538419957731989559431511549924984366987248101010001307701686625654141299877174686686087264, 0, 0, 0⟩,
  ⟨2197565570, 1897137590064188545819736801568459588821908297260207225467453936941554528606453760, 4400131990254262842544754331078364443973587916473099825172438994354070604272384933822136322160, 1772078317181756609451725342130980640127938085703395567182908494765164935973928960, 4400131990255909861589053655751448157856281418164533793046585578262968967324973709165477726320, 0, 0, 0⟩,
  ⟨3204980866, 62165404493327285650766328760907619831161773825084528049966942808662334608286041473024, 8083205433948571740378511660055069497077405950261694493650110152591181554515196026576961539968, 54637332804447538665621494246814738716319099227534083782799706593422241107944874672128, 8083205481057832855946303340531729229799263551738119123633749668223651932697343634180669411200, 0, 0, 0⟩,
  ⟨3204984962, 62165404493327285650766328760907619831161773825084528049966942808662334608286041473024, 8115799004246751465138102432877872196662395490383717455318054145141952447880176655716384771984, 54606977676669797750358813462483719034404411023511702959141774189328531053508015128576, 8115799051295302325150412282829170360722213728030765677256932013458558017874904154446373556112, 0, 0, 0⟩,
  ⟨4363141380, 66747557836552105588758159872110094203173464855253160328730977097995947012002753595381433499648, 662056896681775659179187572963179835320100033728591408880112348687533771476169029394534400325, 66085521144243397610720915023377046300831737627311716891527767540915693013196000004314232782848, 66085541348616465291862857747607178233810110433098864863204670332522972785865415442641566466373, 0, 0, 0⟩,
  ⟨4363141439, 66747557836552105588758159872110094203173464855253160328730977097995947012003906516886040346623, 666131092969048124774136419566030172768223726243844279088605347756380133146791608036962304327, 66081447072290728638548378132000227544509634690524384931914209328256737603973715244233013362360, 66081467400998399813112732811456391058614028252039453814186046906273908329090315579616948682424, 0, 0, 0⟩,
  ⟨4363145156, 66747557836552105588758159872110094203173464855253160328732306325991731927874504480937106997248, 678353681830865521558982959374581185112594803789602889714084344962919218158659343964246016333, 66069224856432721722030767457869771275543325880162389053074850409778613646311278979910096388096, 66069245558144203376862358003004029533025781708861220667131478838528414582906712822847331795277, 0, 0, 0⟩,
  ⟨4363145476, 66747557836552105588758159872110094203173464855253160328730977097995947012002753595381433499648, 694650466979955383938778345785982534905089573850614370548056341238304664841149658533957632341, 66052928568622045833340619892362496250254914133013061214619301839644049739408590596754001362944, 66052949767671941461861858258400880832241452984623576471055682922530457131655577256660526858581, 0, 0, 0⟩,
  ⟨4378607876, 66747557836552105646654204490768191864742143476503668144679654045154897702912702043625722216448, 727244037278135108698369118608785234490079113972637332216000333789075558206130287673380864357, 66020335993000694113225585727890777255662491838541333798305233546051522402154627315100853207040, 66020358186727417688495336083622147881072919314551636784146813380737222659602682874249365061989, 0, 0, 0⟩,
  ⟨5352997124, 66747557898717510082085445522874777509740577363466225251764449445233662103918898717991540621312, 4051788207692467034176627946534660592159012206418979422346287573967706681434154459894550529989, 62695893338014695434627089520036619226502135993309228211273727378930071481503215574887650295808, 62696016985004347821345361463733121535422706829571210593129292886594187540521686891678310500293, 0, 0, 0⟩,
  ⟨8726282760, 62163507413633266134795209061078181099933251225992594285026518376019725496850883543040, 8343953996334009538455237842637491093757322271237878186993662092997348701435041059692347396096, 54392831844730349844377374766996445518850863548705516853724640899650915546745557483520, 8343954042956165814282671396597031566672032209006354058412101515420112124717146656332578820096, 0, 0, 0⟩,
  ⟨8726282815, 62163507413633266134795209061078181099933251225992594285026518376020878383172192043007, 8350065290764918236847661112541766599929507810010757492306401591600618243940974927655989252099, 54387140431960157278734978892269334872673312971793441357559136594859661900350364741628, 8350065337375691687134709535216515323389996455424132209900690021692373057639420345184526692348, 0, 0, 0⟩,
  ⟨8726286280, 62163507413633266134795209061078181099933251225993923472458722024627420914786953592832, 8368399174057644332024930922254593118446064426329395408244620087410426871458776531546914820108, 54370066193649579581807791268088002934140661241058377416217368526377063997219132145664, 8368399220634269305690823951074966593543889194677466664367451447386441899585483611198225518604, 0, 0, 0⟩,
  ⟨8726286856, 62163507413633266134795209061078181099933251225992594285026518376019725496850883543040, 8376547566632189263214828615460293793342311811359901148661606085548119594800021688831770628112, 54362477643289322827617930101785188739237260471841114207508617940758849882877958553600, 8376547613193637136160208135900944935834508189901170866351240215538837100297995957736804192272, 0, 0, 0⟩,
  ⟨8740700680, 62163507471529310699535058892902901337891883837084567235416162957714162562751300370432, 8539515418123087887012782479574307291267259511970015957001326048301974061624924834528886788192, 54210706686573383380816501598092605540032977710644596964995784066795318315091964723200, 8539515464380993788630238541672251594549569254144087541205952742877379237501398901961515864160, 0, 0, 0⟩,
  ⟨8740704776, 62163507471529310699535058892902901337891883837084567235416162957714162562751300370432, 8572108988421267611772373252397109990852249052092038918669270040852744954989905463668310020208, 54180352485104085948302308631318520441567867381917726849459828422173490665291738251264, 8572109034618465110451234449466668360586388597335889845420156504356238841622724231500486152304, 0, 0, 0⟩,
  ⟨9649029640, 62165404493327285704682931136311070938271565274786363807207458829347319141610339434496, 12255182432115576509606130581373815043956067085880633587146941199089855905232716556423135238016, 50751876448896701556015902915355615670329985737657094583166195597517933724699184857088, 12255182471453924914072247988722689738356227488269039787674766558214788270921264864211165517696, 0, 0, 0⟩,
  ⟨9649033736, 62165404493327285704682931136311070938271565274786363807207458829347319141610339434496, 12287776002413756234365721354196617743541056626002656548814885191640626798597697185562558470032, 50721521321118960640726894861576478821213119834632814611825660322965195997526548807680, 12287776041691394383276356930967476330382943330157330943294150608084488615180770039005316650896, 0, 0, 0⟩,
  ⟨10907853450, 62165404493327285704684576590651578261220274176837419509936686546093508627286273785856, 12515930994501014307682856763956236640635983406856817280490493139496023052152561589538521094144, 50509035426674774233705175407358530474210863350625404205848701617989058509605470961664, 12515931033353680667705119526682010864701466094058269804903882041256739742037169981463189231616, 0, 0, 0⟩,
  ⟨10907853503, 62165404493327285704684576590651578261220274176837419509936686546094661513606508576767, 12522042288931923006075280033860512146808168945629696585803232638099292594658495457502162950147, 50503343840216447812088486246624500665721112661745417870251002406599319116556451866620, 12522042327773206193180889953352908049405592015851647732456648868664610861762472177008558106620, 0, 0, 0⟩,
  ⟨10907856842, 62165404493327285704684576590651578261220274176838748697367652292440850527904606420992, 12540376172224649101252549843573338665324725561948334501741451133909101222176297061393088518156, 50486269080841468547238418764422411240251860595106538333861830352310051985170124865536, 12540376211031782769608201233365599603517969781231781515115779104265109634355550503828731828236, 0, 0, 0⟩,
  ⟨10907857546, 62165404493327285704684576590651578261220274176837419509936686546093508627286273785856, 12548524564799194032442447536779039340220972946978840242158437132046793945517542218677944326160, 50478680298897033318416166550110371495598859676598810415994305823905453170757343870976, 12548524603591150136909228468926795849790137676956285418518638454098719047234939932906358282256, 0, 0, 0⟩,
  ⟨10921747082, 62165404551223330269422780968135791176230197929433150495482679720741155669035618107392, 12711492416290092656240401400893052838145920647588955050498157094800648412342445364375060486240, 50326904706878911162357802384769375668564667515307265944202064423111686649144195121152, 12711492454778497518774893456185876639548880808488092151679538487722097537824662993627832621152, 0, 0, 0⟩,
  ⟨10921751178, 62165404551223330269422780968135791176230197929433150495482679720741155669035618107392, 12744085986588272380999992173715855537730910187710978012166101087351419305707425993514483718256, 50296549579072899831314046029427410500596294360399250855609037204399816215759858139136, 12744086025015966987922461566921166628449940012673368803531452303086813993765902755998581889136, 0, 0, 0⟩,
  ⟨11797045898, 62165404493327285704684576590651578261220274176837419509936686546093508627286273785856, 16427159430282581278833749502692560590834728221499572680643772245588530255950237086269308936064, 46866420093345864399024112537579453040770422467434149423321206327956417847830220079104, 16427159461850016972198192596056209075342056041820143438674651582294256365769564154643475308416, 0, 0, 0⟩,
  ⟨11797049994, 62165404493327285704684576590651578261220274176837419509936686546093508627286273785856, 16459753000580761003593340275515363290419717761621595642311716238139301149315217715408732168080, 46836064965568123483735103680331294062158418793407555633466810533872812508982092988416, 16459753032087486441402301538300994060430727624718159052289407995136235670967334106086644359056, 0, 0, 0⟩,
  ⟨17452565520, 1766793144885050029836156939526238746031101131822436140691640446649106432, 17747199027358860131597175802016069924026804596441502628195503943894751437231952566415949832712, 1297043034156617281646435596188350262025151455000112960122605393967841280, 17747199027358860131598003094939498108560261310694353089973523145672929227011506136757236408840, 0, 0, 0⟩,
  ⟨17452565567, 1766793144885050029836156939526238746031101131822436140691675631021195263, 17753310321789768829989599071920345430198990135214381933508243442498020979737886434379591688715, 1296881274476614377807527289940644377560962078389636953517752076092464628, 17753310321789768829990426041324413608924769032854736983517334265522977817504230262900755422708, 0, 0, 0⟩,
  ⟨17452568528, 1766793144885050029836156939526238747360329127607352012442526002322604032, 17755347419933405062787073495221770598923051981472008368612489942032444160573197723700805640716, 1296827354583280076527891187858075750381886527545531273880892143982084096, 17755347419933405062787900356786052109046271606908198281365893385959927871108516981986447204876, 0, 0, 0⟩,
  ⟨17452569616, 1766793144885050029836156939526238746031101131822436140691640446649106432, 17779792597657039856356766574838872623611794136563525589863447936445522330596933195555373064728, 1296180315863268461172257962867252211549474779744240924896583291024441344, 17779792597657039856357592142325714110504302495549733855540515784873188376306034721690772840984, 0, 0, 0⟩,
  ⟨17464886288, 57896044618658097661570211070023321310218141911668186353173663444696865701888, 17942760449147938480154720438952886121536741837173640398203167899199376797421836341252489224808, 42333180731175553510347626789962119060991743585365095273772020705938664062976, 17942760449147938506925037282645895480661784347074557209968513158261380991792214308432951648872, 0, 0, 0⟩,
  ⟨17464890384, 57896044618658097661570211070023321310218141911668186353173663444696865701888, 17975354019446118204914311211775688821121731377295663359871111891750147690786816970391912456824, 42304910315394477135867658426147293988786064387678804463455214815405043351552, 17975354019446118231628087223906545431286837159566930027225098755439570264523583156505133458040, 0, 0, 0⟩,
  ⟨18241094672, 62165404493329052443909568356596948665152591161779503448369537528056836763056756228096, 20615433213598675910441163810422707487505884127179523254974575288362590053350247930685194250120, 42965786173907377870943937332433579406711347759661257197644731479778532736379478081536, 20615433237364843764926867108401013795776094275449627612517586235282515484850476640387394185096, 0, 0, 0⟩,
  ⟨34905131040, 57894277771593319377671190594395791229948451074988553128975458173511142473728, 35465878680706813004029709677812187485916743345276235164931556894307578342769547082334904337410, 27133470373801648172945233739986454845372428454194745030111884248500339212288, 35465878680706813000402372653822164454136020230853353625727962727708515274017857405824440288258, 0, 0, 0⟩,
  ⟨34905131071, 57894277771593319377671190594395791229948451074988553128976611095015749320703, 35467915778850449236827184101113612654640805191533861600035803393842001523604858371656118289411, 27131703526736869788614117946944846037998242582705899894667343362989039172604, 35467915778850449233196313382994032854197850491027762446083837484265248183962934002618447313916, 0, 0, 0⟩,
  ⟨34905133024, 57894277771593319377671190594395791229948451115553372336277646099901038198784, 35490323858430447797599402757429289510605485500367752386182514888720656512793282554189471761422, 27112268209024307560971844223487149156882198015325373043006087814050155069440, 35490323858430447793929661403884585254877983352946259469998459803818030262527812082388743701518, 0, 0, 0⟩,
  ⟨34905135136, 57894277771593319377671190594395791229948451074988553128975458173511142473728, 35498472251004992728789300450634990185501732885398258126599500886858349236134527711474327569426, 27105200820765194023647381051320713927385454510373222862990585157012678508544, 35498472251004992725105424320572058855125304393643894751421958832616241833140239851988542112786, 0, 0, 0⟩,
  ⟨34913257504, 57896044618658097711783960008803088037777963173224097419114736224000158990336, 35661440102495891352587254314749003683426680586008372934939220849612203702959430857171443729506, 26964675952187909457061525733034575229484832178306617960542923963575134322688, 35661440102495891348620561600466724885765772043274435356130922033001342204930542560321553384546, 0, 0, 0⟩,
  ⟨34913261600, 57896044618658097711783960008803088037777963173224097419114736224000158990336, 35694033672794071077346845087571806383011670126130395896607164842162974596324411486310866961522, 26936405536406833082557038188854734248967712899435449237171671307561950248960, 35694033672794071073323611541727374836341786495036776356764627467809775651553017877434608469106, 0, 0, 0⟩,
  ⟨35425224736, 62165404551221563422358002684238303102608856152981923422226268220891603296121249595392, 37291118617404877590566792955889138662676157592109521018336420477150748371208462314142605330306, 27435343950169836379611166015099646020899889182051197686965973837773170423450709262336, 37291118610110160939684902292753468008637146531300443229456892428856427825863199864922774259586, 0, 0, 0⟩,
  ⟨67645734912, 66749594810363035523621098048375722562981911311088380211176585564386369319000080061650893275136, 62579654972505071538414283819781183203179917034284086402452465697480115260762807947692605470720, 4169939896139809372748569832606741663454816506051756776399379578548506057801848319534878949376, 4169939954421654760290325436618943967107638735299219744074639290190758057366424525111470094336, 0, 0, 0⟩,
  ⟨67662778433, 66749594810363035523621098048375722562981911311088380211176585564386369356777859003103448170495, 62938184245785048510769782320832012898614801975626338980799849615538595087777594868226261022896, 3811410623193738806259195973037231877051275858731234454637635169254643301691682918631749977935, 3811410681809490599667076218530754089735442382000427678898534389661512334383101702386312808271, 0, 0, 0⟩,
  ⟨67679821954, 66749594810364932603315117618265090092555308472375403162021410789296537489073863192086283517952, 62579654972505071538414283819781183203179917034284086402452465697480115260762807947692605470720, 4169939896139927885951904225732860482175991590409633175837209017782830660119455487356200517632, 4169939954419994707002974652981814074976591742727949592105472943749239091927855730318722988032, 0, 0, 0⟩,
  ⟨67713908996, 66749594810363035523621098048375722562981911311089807415313148558387304281657579805520944955392, 63241711869186847197593471392744363038500017068012677811332578046167649032238976977087139871045, 3507883000074622247128987421469862796516460197079276356369800159231633593951669436478990057472, 3507883058973056168230348187308366068551026151081423108759029806243611938484736044524175030597, 0, 0, 0⟩,
  ⟨67782083080, 66749594872526542937254364183170931624060092411021631437169179849412887695019805558501776818176, 62579654972505071538414283819781183203179917034284086402452465697480115260762807947692605470720, 4169939900023250019609963789268193518919980747867100422738893128810943361055499190595817046016, 4169939900025028640379847215146638616959786118996655810761072105689114287854000770382462744576, 0, 0, 0⟩,
  ⟨67816170122, 66749594872528440016948383753060299153633489572308654388014005074323055865093588688937167060992, 62579654972505071538414283819781183203179917034284086402452465697480115260762807947692605470720, 4169939900023368532813298182394312337641155832224976822176722568045267963373106358417138614272, 4169939900023368587092496431509508724828739126425385658791905759247595322415431975589715638272, 0, 0, 0⟩,
  ⟨67918431248, 66749594810363035523622864841520607613011747468027906449922616665518191755140771702097542381568, 63638946007195912593100983936522270939692077088249832656660645455380169295124678394723860511240, 3110648862435509971757320310464856954407450739575750393659225307420462013919490902099763396608, 3110648921703897012992759715931377235495231099373426994056479404702901567822888496825844922888, 0, 0, 0⟩,
  ⟨68191127584, 66749594810363035581515375819969041940653101905484171441125036639374922447975538235162035748864, 64669717667875846388623042127043406314067371294608808819409374219798298797792190791258120223746, 2079877202715557094904238981664125242512491746131758752445712528116757585967071277141649784832, 2079877262943924996916144270402614858439252881388154883175762636656891521750795110379384044546, 0, 0, 0⟩
]

def rowAt (encoded : Array Encoded) (i : Nat) : Row :=
  let r := encoded[i]?.getD ⟨0, false, 0, [], []⟩
  ⟨r.fuel, ⟨r.nb, r.last, 0, r.slots.map (fun w => words[w]?.getD (mkW rootPairs [] 0))⟩, r.edges⟩

def children (r : Row) : List StB :=
  kidsLB board rootCuts 0 (r.fuel - 1) r.state

def link (encoded : Array Encoded) (i k : Nat) (child : StB) : Bool :=
  decide (i < encoded.size ∧ (rowAt encoded i).fuel = k ∧ (rowAt encoded i).state = child)

def links (encoded : Array Encoded) (k : Nat) : List StB → List Nat → Bool
  | [], [] => true
  | c :: cs, i :: is => link encoded i k c && links encoded k cs is
  | _, _ => false

theorem links_cover {encoded : Array Encoded} {k : Nat} {cs : List StB} {rs : List Nat}
    (h : links encoded k cs rs = true) :
    ∀ c ∈ cs, ∃ i < encoded.size, (rowAt encoded i).fuel = k ∧ (rowAt encoded i).state = c := by
  induction cs generalizing rs with
  | nil => simp
  | cons e es ih =>
    cases rs with
    | nil => simp [links] at h
    | cons i is =>
      simp only [links, Bool.and_eq_true] at h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨i, of_decide_eq_true h.1⟩
      · exact ih h.2 c hc

def checkRow (encoded : Array Encoded) (r : Row) : Bool :=
  decide (3 ≤ r.fuel ∧ r.state.ws.map W.tt ≠ [target]) &&
    links encoded (r.fuel - 1) (children r) r.edges

def Refuted (k : Nat) (c : StB) : Prop :=
  (c.ws.map W.tt).Nodup →
  (∀ w ∈ c.ws, WWF board rootPairs [] w) →
  LaneInvNB c.nb (fun _ => rootAvailable) [] k c.pz c.ws →
  ∀ zs : List Nat, zs.length ≤ k →
    ¬ livePorNB (bopM board) (uopM board) target c.nb c.ls zs (c.ws.map W.tt).toFinset

theorem expand_refuted {r : Row} (hk : 3 ≤ r.fuel)
    (hng : r.state.ws.map W.tt ≠ [target])
    (hchild : ∀ c ∈ children r, Refuted (r.fuel - 1) c) :
    Refuted r.fuel r.state := by
  intro hnd hwf hinv zs hlen h
  have hka : r.fuel - 3 + 3 = r.fuel := by omega
  have hkn : r.fuel - 3 + 2 = r.fuel - 1 := by omega
  have hinv' : LaneInvNB r.state.nb (fun _ => rootAvailable) [] (r.fuel - 3 + 3)
      r.state.pz r.state.ws := by
    rw [hka]
    exact hinv
  obtain ⟨c, hc, tail, htail, hnd', hwf', hi', ht⟩ := step_kidsLB
    (M := board) (target := target) (avM_fn := fun _ => rootAvailable)
    (pairs := rootPairs) (lanes := []) (k := r.fuel - 3)
    (valid_mkPairs board target (List.range 36)) (by simp)
    hnd hwf hinv' h (by omega) hng
  rw [hkn] at hc htail hi'
  exact hchild c hc hnd' hwf' hi' tail htail ht

theorem all_refuted {encoded : Array Encoded}
    (checked : ∀ i < encoded.size, checkRow encoded (rowAt encoded i) = true) :
    ∀ i < encoded.size, Refuted (rowAt encoded i).fuel (rowAt encoded i).state := by
  have aux : ∀ k i, i < encoded.size → (rowAt encoded i).fuel = k →
      Refuted (rowAt encoded i).fuel (rowAt encoded i).state := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi hfuel
      have hcheck : checkRow encoded (rowAt encoded i) = true := checked i hi
      simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      apply expand_refuted hcheck.1.1 hcheck.1.2
      intro c hc
      obtain ⟨j, hj, hjfuel, hjstate⟩ := links_cover hcheck.2 c hc
      have hlt : (rowAt encoded i).fuel - 1 < k := by omega
      have hproof := ih ((rowAt encoded i).fuel - 1) hlt j hj hjfuel
      rwa [hjfuel, hjstate] at hproof
  intro i hi
  exact aux _ i hi rfl



def checkBlock (encoded : Array Encoded) (block : Nat) : Bool :=
  (List.range 12).all (fun offset =>
    let i := block * 12 + offset
    if i < encoded.size then checkRow encoded (rowAt encoded i) else true)

theorem fromBlocks {encoded : Array Encoded} {n : Nat}
    (hsize : encoded.size ≤ n * 12)
    (checked : (List.range n).all (checkBlock encoded) = true) :
    ∀ i < encoded.size, checkRow encoded (rowAt encoded i) = true := by
  intro i hi
  have hj : i / 12 < n := by omega
  have hblock := List.all_eq_true.mp checked (i / 12) (List.mem_range.mpr hj)
  unfold checkBlock at hblock
  have hmod : i % 12 < 12 := by omega
  have hcell := List.all_eq_true.mp hblock (i % 12) (List.mem_range.mpr hmod)
  have he : i / 12 * 12 + i % 12 = i := by omega
  simpa only [he, if_pos hi] using hcell


def data93 : Array Encoded := #[
  ⟨8, true, 67662778433, [61, 43, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨6, true, 67713908996, [63, 55, 47, 43, 8, 6], []⟩,
  ⟨7, true, 34905133024, [55, 47, 43, 8, 6, 60, 24], [1]⟩,
  ⟨7, true, 67713908996, [63, 47, 43, 8, 1, 6, 53], []⟩,
  ⟨8, true, 17452565567, [47, 43, 8, 1, 6, 60, 24, 53], [2, 3]⟩,
  ⟨7, true, 67713908996, [63, 55, 43, 8, 0, 6, 46], []⟩,
  ⟨8, true, 34905133024, [55, 43, 8, 0, 6, 60, 24, 46], [5]⟩,
  ⟨8, true, 67713908996, [63, 43, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨9, true, 10921751178, [43, 8, 0, 1, 6, 60, 24, 46, 53], [0, 4, 6, 7]⟩,
  ⟨9, true, 67662778433, [61, 21, 0, 1, 6, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 31, 21, 8, 1, 6, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 21, 8, 1, 6, 60, 24, 46, 53], [10]⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 21, 8, 6, 30], []⟩,
  ⟨8, true, 34905133024, [55, 47, 21, 8, 6, 60, 24, 30], [12]⟩,
  ⟨8, true, 67713908996, [63, 47, 21, 8, 1, 6, 30, 53], []⟩,
  ⟨9, true, 17452565567, [47, 21, 8, 1, 6, 60, 24, 30, 53], [13, 14]⟩,
  ⟨8, true, 67713908996, [63, 32, 21, 8, 0, 6, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 21, 8, 0, 6, 60, 24, 46, 53], [16]⟩,
  ⟨8, true, 67713908996, [63, 55, 21, 8, 0, 6, 30, 46], []⟩,
  ⟨9, true, 34905133024, [55, 21, 8, 0, 6, 60, 24, 30, 46], [18]⟩,
  ⟨8, true, 67662778433, [61, 36, 21, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 36, 21, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 9649029640, [36, 21, 8, 0, 1, 60, 24, 46, 53], [20, 21]⟩,
  ⟨9, true, 67713908996, [63, 21, 8, 0, 1, 6, 30, 46, 53], []⟩,
  ⟨10, true, 2197565570, [21, 8, 0, 1, 6, 60, 24, 30, 46, 53], [8, 9, 11, 15, 17, 19, 22, 23]⟩,
  ⟨9, true, 67662778433, [61, 35, 0, 1, 6, 16, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 35, 8, 6, 16], []⟩,
  ⟨8, true, 34905133024, [55, 47, 35, 8, 6, 60, 16, 24], [26]⟩,
  ⟨8, true, 67713908996, [63, 47, 35, 8, 1, 6, 16, 53], []⟩,
  ⟨9, true, 17452565567, [47, 35, 8, 1, 6, 60, 16, 24, 53], [27, 28]⟩,
  ⟨8, true, 67713908996, [63, 55, 35, 8, 0, 6, 16, 46], []⟩,
  ⟨9, true, 34905133024, [55, 35, 8, 0, 6, 60, 16, 24, 46], [30]⟩,
  ⟨9, true, 67713908996, [63, 35, 8, 0, 1, 6, 16, 46, 53], []⟩,
  ⟨10, true, 8740704776, [35, 8, 0, 1, 6, 60, 16, 24, 46, 53], [8, 25, 29, 31, 32]⟩,
  ⟨9, true, 67662778433, [61, 51, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨9, true, 67713908996, [63, 51, 8, 0, 1, 6, 16, 30, 53], []⟩,
  ⟨10, true, 17464890384, [51, 8, 0, 1, 6, 60, 16, 24, 30, 53], [34, 35]⟩,
  ⟨9, true, 67662778433, [61, 58, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨9, true, 67713908996, [63, 58, 8, 0, 1, 6, 16, 30, 46], []⟩,
  ⟨10, true, 34913261600, [58, 8, 0, 1, 6, 60, 16, 24, 30, 46], [37, 38]⟩,
  ⟨9, true, 34913261600, [58, 9, 1, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨7, true, 34913261600, [58, 40, 9, 6, 60, 24, 46], []⟩,
  ⟨8, true, 10907856842, [40, 9, 5, 6, 60, 24, 46, 53], [41]⟩,
  ⟨8, true, 34913261600, [58, 18, 9, 6, 60, 24, 30, 46], []⟩,
  ⟨9, true, 2181574594, [18, 9, 5, 6, 60, 24, 30, 46, 53], [42, 43]⟩,
  ⟨8, true, 34913261600, [58, 32, 9, 6, 60, 16, 24, 46], []⟩,
  ⟨9, true, 8726286280, [32, 9, 5, 6, 60, 16, 24, 46, 53], [42, 45]⟩,
  ⟨8, true, 34913261600, [58, 38, 9, 1, 6, 60, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 9, 5, 1, 6, 60, 24, 46, 53], [42, 47]⟩,
  ⟨10, true, 1090785407, [9, 5, 1, 6, 60, 16, 24, 30, 46, 53], [40, 44, 46, 48]⟩,
  ⟨9, true, 17464890384, [51, 10, 0, 6, 60, 16, 24, 30, 53], []⟩,
  ⟨7, true, 17464890384, [51, 39, 10, 6, 60, 24, 53], []⟩,
  ⟨8, true, 10907853503, [39, 10, 5, 6, 60, 24, 46, 53], [51]⟩,
  ⟨8, true, 17464890384, [51, 17, 10, 6, 60, 24, 30, 53], []⟩,
  ⟨9, true, 2181570751, [17, 10, 5, 6, 60, 24, 30, 46, 53], [52, 53]⟩,
  ⟨8, true, 17464890384, [51, 31, 10, 6, 60, 16, 24, 53], []⟩,
  ⟨9, true, 8726282815, [31, 10, 5, 6, 60, 16, 24, 46, 53], [52, 55]⟩,
  ⟨8, true, 17464890384, [51, 38, 10, 0, 6, 60, 24, 53], []⟩,
  ⟨9, true, 10907853450, [38, 10, 5, 0, 6, 60, 24, 46, 53], [52, 57]⟩,
  ⟨10, true, 1090789313, [10, 5, 0, 6, 60, 16, 24, 30, 46, 53], [50, 54, 56, 58]⟩,
  ⟨10, true, 67662778433, [61, 5, 0, 1, 6, 16, 24, 30, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 51, 39, 8, 1, 6, 53], []⟩,
  ⟨8, true, 17464890384, [51, 39, 8, 1, 6, 60, 24, 53], [61]⟩,
  ⟨8, true, 67713908996, [63, 39, 5, 8, 1, 6, 46, 53], []⟩,
  ⟨9, true, 10907853503, [39, 5, 8, 1, 6, 60, 24, 46, 53], [62, 63]⟩,
  ⟨8, true, 67713908996, [63, 35, 17, 8, 1, 6, 46, 53], []⟩,
  ⟨9, true, 8740704776, [35, 17, 8, 1, 6, 60, 24, 46, 53], [65]⟩,
  ⟨8, true, 67713908996, [63, 51, 17, 8, 1, 6, 30, 53], []⟩,
  ⟨9, true, 17464890384, [51, 17, 8, 1, 6, 60, 24, 30, 53], [67]⟩,
  ⟨8, true, 67713908996, [63, 32, 17, 5, 8, 6, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 17, 5, 8, 6, 60, 24, 46, 53], [69]⟩,
  ⟨8, true, 67713908996, [63, 36, 17, 5, 8, 1, 46, 53], []⟩,
  ⟨9, true, 9649029640, [36, 17, 5, 8, 1, 60, 24, 46, 53], [71]⟩,
  ⟨9, true, 67713908996, [63, 17, 5, 8, 1, 6, 30, 46, 53], []⟩,
  ⟨10, true, 2181570751, [17, 5, 8, 1, 6, 60, 24, 30, 46, 53], [64, 66, 68, 70, 72, 73]⟩,
  ⟨8, true, 67713908996, [63, 51, 31, 8, 1, 6, 16, 53], []⟩,
  ⟨9, true, 17464890384, [51, 31, 8, 1, 6, 60, 16, 24, 53], [75]⟩,
  ⟨9, true, 67713908996, [63, 31, 5, 8, 1, 6, 16, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 5, 8, 1, 6, 60, 16, 24, 46, 53], [64, 76, 77]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 5, 8, 6, 16, 30], []⟩,
  ⟨9, true, 34905133024, [55, 47, 5, 8, 6, 60, 16, 24, 30], [79]⟩,
  ⟨9, true, 67713908996, [63, 47, 5, 8, 1, 6, 16, 30, 53], []⟩,
  ⟨10, true, 17452565567, [47, 5, 8, 1, 6, 60, 16, 24, 30, 53], [80, 81]⟩,
  ⟨7, true, 67713908996, [63, 58, 40, 8, 0, 6, 46], []⟩,
  ⟨8, true, 34913261600, [58, 40, 8, 0, 6, 60, 24, 46], [83]⟩,
  ⟨8, true, 67713908996, [63, 40, 5, 8, 0, 6, 46, 53], []⟩,
  ⟨9, true, 10907856842, [40, 5, 8, 0, 6, 60, 24, 46, 53], [84, 85]⟩,
  ⟨8, true, 67713908996, [63, 35, 18, 8, 0, 6, 46, 53], []⟩,
  ⟨9, true, 8740704776, [35, 18, 8, 0, 6, 60, 24, 46, 53], [87]⟩,
  ⟨8, true, 67713908996, [63, 58, 18, 8, 0, 6, 30, 46], []⟩,
  ⟨9, true, 34913261600, [58, 18, 8, 0, 6, 60, 24, 30, 46], [89]⟩,
  ⟨8, true, 67713908996, [63, 31, 18, 5, 8, 6, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 18, 5, 8, 6, 60, 24, 46, 53], [91]⟩,
  ⟨8, true, 67713908996, [63, 36, 18, 5, 8, 0, 46, 53], []⟩,
  ⟨9, true, 9649029640, [36, 18, 5, 8, 0, 60, 24, 46, 53], [93]⟩,
  ⟨9, true, 67713908996, [63, 18, 5, 8, 0, 6, 30, 46, 53], []⟩,
  ⟨10, true, 2181574594, [18, 5, 8, 0, 6, 60, 24, 30, 46, 53], [86, 88, 90, 92, 94, 95]⟩,
  ⟨8, true, 67713908996, [63, 58, 32, 8, 0, 6, 16, 46], []⟩,
  ⟨9, true, 34913261600, [58, 32, 8, 0, 6, 60, 16, 24, 46], [97]⟩,
  ⟨9, true, 67713908996, [63, 32, 5, 8, 0, 6, 16, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 5, 8, 0, 6, 60, 16, 24, 46, 53], [86, 98, 99]⟩,
  ⟨9, true, 67713908996, [63, 55, 5, 8, 0, 6, 16, 30, 46], []⟩,
  ⟨10, true, 34905133024, [55, 5, 8, 0, 6, 60, 16, 24, 30, 46], [101]⟩,
  ⟨8, true, 67662778433, [61, 44, 5, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 44, 5, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 11797045898, [44, 5, 8, 0, 1, 60, 24, 46, 53], [103, 104]⟩,
  ⟨8, true, 67662778433, [61, 35, 22, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 35, 22, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 8740704776, [35, 22, 8, 0, 1, 60, 24, 46, 53], [106, 107]⟩,
  ⟨9, true, 67662778433, [61, 22, 5, 0, 1, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 31, 22, 5, 8, 1, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 22, 5, 8, 1, 60, 24, 46, 53], [110]⟩,
  ⟨8, true, 67713908996, [63, 32, 22, 5, 8, 0, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 22, 5, 8, 0, 60, 24, 46, 53], [112]⟩,
  ⟨9, true, 67713908996, [63, 22, 5, 8, 0, 1, 30, 46, 53], []⟩,
  ⟨10, true, 3204980866, [22, 5, 8, 0, 1, 60, 24, 30, 46, 53], [105, 108, 109, 111, 113, 114]⟩,
  ⟨9, true, 67662778433, [61, 36, 5, 0, 1, 16, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 36, 5, 8, 0, 1, 16, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 5, 8, 0, 1, 60, 16, 24, 46, 53], [105, 116, 117]⟩,
  ⟨10, true, 67713908996, [63, 5, 8, 0, 1, 6, 16, 30, 46, 53], []⟩,
  ⟨8, true, 67662778433, [61, 51, 38, 0, 1, 6, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 51, 38, 8, 0, 1, 6, 53], []⟩,
  ⟨9, true, 17464890384, [51, 38, 8, 0, 1, 6, 60, 24, 53], [120, 121]⟩,
  ⟨8, true, 67662778433, [61, 58, 38, 0, 1, 6, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 58, 38, 8, 0, 1, 6, 46], []⟩,
  ⟨9, true, 34913261600, [58, 38, 8, 0, 1, 6, 60, 24, 46], [123, 124]⟩,
  ⟨9, true, 67662778433, [61, 38, 5, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 38, 5, 8, 6], []⟩,
  ⟨8, true, 34905133024, [55, 47, 38, 5, 8, 6, 60, 24], [127]⟩,
  ⟨8, true, 67713908996, [63, 47, 38, 5, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452565567, [47, 38, 5, 8, 1, 6, 60, 24, 53], [128, 129]⟩,
  ⟨8, true, 67713908996, [63, 55, 38, 5, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905133024, [55, 38, 5, 8, 0, 6, 60, 24, 46], [131]⟩,
  ⟨9, true, 67713908996, [63, 38, 5, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨10, true, 10907853450, [38, 5, 8, 0, 1, 6, 60, 24, 46, 53], [8, 64, 86, 105, 122, 125, 126, 130, 132, 133]⟩,
  ⟨11, true, 16519168, [5, 8, 0, 1, 6, 60, 16, 24, 30, 46, 53], [24, 33, 36, 39, 49, 59, 60, 74, 78, 82, 96, 100, 102, 115, 118, 119, 134]⟩,
  ⟨8, true, 67662778433, [61, 45, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 45, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨9, true, 11797049994, [45, 8, 0, 1, 4, 60, 24, 46, 53], [136, 137]⟩,
  ⟨9, true, 67662778433, [61, 23, 0, 1, 4, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 31, 23, 8, 1, 4, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 23, 8, 1, 4, 60, 24, 46, 53], [140]⟩,
  ⟨8, true, 67713908996, [63, 32, 23, 8, 0, 4, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 23, 8, 0, 4, 60, 24, 46, 53], [142]⟩,
  ⟨8, true, 67662778433, [61, 34, 23, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 34, 23, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 23, 8, 0, 1, 60, 24, 46, 53], [144, 145]⟩,
  ⟨9, true, 67713908996, [63, 23, 8, 0, 1, 4, 30, 46, 53], []⟩,
  ⟨10, true, 3204984962, [23, 8, 0, 1, 4, 60, 24, 30, 46, 53], [138, 139, 141, 143, 146, 147]⟩,
  ⟨9, true, 67662778433, [61, 37, 0, 1, 4, 16, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 37, 8, 0, 1, 4, 16, 46, 53], []⟩,
  ⟨10, true, 9649033736, [37, 8, 0, 1, 4, 60, 16, 24, 46, 53], [138, 149, 150]⟩,
  ⟨7, true, 34913257504, [57, 40, 9, 7, 60, 24, 46], []⟩,
  ⟨8, true, 10907856842, [40, 9, 7, 4, 60, 24, 46, 53], [152]⟩,
  ⟨8, true, 34913257504, [57, 18, 9, 7, 60, 24, 30, 46], []⟩,
  ⟨9, true, 2181574594, [18, 9, 7, 4, 60, 24, 30, 46, 53], [153, 154]⟩,
  ⟨8, true, 34913257504, [57, 32, 9, 7, 60, 16, 24, 46], []⟩,
  ⟨9, true, 8726286280, [32, 9, 7, 4, 60, 16, 24, 46, 53], [153, 156]⟩,
  ⟨9, true, 34913257504, [57, 9, 7, 1, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34913257504, [57, 38, 9, 7, 1, 60, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 9, 7, 1, 4, 60, 24, 46, 53], [153, 159]⟩,
  ⟨10, true, 1090785407, [9, 7, 1, 4, 60, 16, 24, 30, 46, 53], [155, 157, 158, 160]⟩,
  ⟨7, true, 17464886288, [50, 39, 10, 7, 60, 24, 53], []⟩,
  ⟨8, true, 10907853503, [39, 10, 7, 4, 60, 24, 46, 53], [162]⟩,
  ⟨8, true, 17464886288, [50, 17, 10, 7, 60, 24, 30, 53], []⟩,
  ⟨9, true, 2181570751, [17, 10, 7, 4, 60, 24, 30, 46, 53], [163, 164]⟩,
  ⟨8, true, 17464886288, [50, 31, 10, 7, 60, 16, 24, 53], []⟩,
  ⟨9, true, 8726282815, [31, 10, 7, 4, 60, 16, 24, 46, 53], [163, 166]⟩,
  ⟨9, true, 17464886288, [50, 10, 7, 0, 60, 16, 24, 30, 53], []⟩,
  ⟨8, true, 17464886288, [50, 38, 10, 7, 0, 60, 24, 53], []⟩,
  ⟨9, true, 10907853450, [38, 10, 7, 0, 4, 60, 24, 46, 53], [163, 169]⟩,
  ⟨10, true, 1090789313, [10, 7, 0, 4, 60, 16, 24, 30, 46, 53], [165, 167, 168, 170]⟩,
  ⟨10, true, 67662778433, [61, 7, 0, 1, 4, 16, 24, 30, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 50, 39, 7, 8, 1, 53], []⟩,
  ⟨8, true, 17464886288, [50, 39, 7, 8, 1, 60, 24, 53], [173]⟩,
  ⟨8, true, 67713908996, [63, 39, 7, 8, 1, 4, 46, 53], []⟩,
  ⟨9, true, 10907853503, [39, 7, 8, 1, 4, 60, 24, 46, 53], [174, 175]⟩,
  ⟨8, true, 67713908996, [63, 37, 17, 8, 1, 4, 46, 53], []⟩,
  ⟨9, true, 9649033736, [37, 17, 8, 1, 4, 60, 24, 46, 53], [177]⟩,
  ⟨8, true, 67713908996, [63, 32, 17, 7, 8, 4, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 17, 7, 8, 4, 60, 24, 46, 53], [179]⟩,
  ⟨8, true, 67713908996, [63, 34, 17, 7, 8, 1, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 17, 7, 8, 1, 60, 24, 46, 53], [181]⟩,
  ⟨8, true, 67713908996, [63, 50, 17, 7, 8, 1, 30, 53], []⟩,
  ⟨9, true, 17464886288, [50, 17, 7, 8, 1, 60, 24, 30, 53], [183]⟩,
  ⟨9, true, 67713908996, [63, 17, 7, 8, 1, 4, 30, 46, 53], []⟩,
  ⟨10, true, 2181570751, [17, 7, 8, 1, 4, 60, 24, 30, 46, 53], [176, 178, 180, 182, 184, 185]⟩,
  ⟨8, true, 67713908996, [63, 50, 31, 7, 8, 1, 16, 53], []⟩,
  ⟨9, true, 17464886288, [50, 31, 7, 8, 1, 60, 16, 24, 53], [187]⟩,
  ⟨9, true, 67713908996, [63, 31, 7, 8, 1, 4, 16, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 7, 8, 1, 4, 60, 16, 24, 46, 53], [176, 188, 189]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 7, 8, 4, 16, 30], []⟩,
  ⟨9, true, 34905133024, [55, 47, 7, 8, 4, 60, 16, 24, 30], [191]⟩,
  ⟨9, true, 67713908996, [63, 47, 7, 8, 1, 4, 16, 30, 53], []⟩,
  ⟨10, true, 17452565567, [47, 7, 8, 1, 4, 60, 16, 24, 30, 53], [192, 193]⟩,
  ⟨7, true, 67713908996, [63, 57, 40, 7, 8, 0, 46], []⟩,
  ⟨8, true, 34913257504, [57, 40, 7, 8, 0, 60, 24, 46], [195]⟩,
  ⟨8, true, 67713908996, [63, 40, 7, 8, 0, 4, 46, 53], []⟩,
  ⟨9, true, 10907856842, [40, 7, 8, 0, 4, 60, 24, 46, 53], [196, 197]⟩,
  ⟨8, true, 67713908996, [63, 37, 18, 8, 0, 4, 46, 53], []⟩,
  ⟨9, true, 9649033736, [37, 18, 8, 0, 4, 60, 24, 46, 53], [199]⟩,
  ⟨8, true, 67713908996, [63, 31, 18, 7, 8, 4, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 18, 7, 8, 4, 60, 24, 46, 53], [201]⟩,
  ⟨8, true, 67713908996, [63, 34, 18, 7, 8, 0, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 18, 7, 8, 0, 60, 24, 46, 53], [203]⟩,
  ⟨8, true, 67713908996, [63, 57, 18, 7, 8, 0, 30, 46], []⟩,
  ⟨9, true, 34913257504, [57, 18, 7, 8, 0, 60, 24, 30, 46], [205]⟩,
  ⟨9, true, 67713908996, [63, 18, 7, 8, 0, 4, 30, 46, 53], []⟩,
  ⟨10, true, 2181574594, [18, 7, 8, 0, 4, 60, 24, 30, 46, 53], [198, 200, 202, 204, 206, 207]⟩,
  ⟨8, true, 67713908996, [63, 57, 32, 7, 8, 0, 16, 46], []⟩,
  ⟨9, true, 34913257504, [57, 32, 7, 8, 0, 60, 16, 24, 46], [209]⟩,
  ⟨9, true, 67713908996, [63, 32, 7, 8, 0, 4, 16, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 7, 8, 0, 4, 60, 16, 24, 46, 53], [198, 210, 211]⟩,
  ⟨9, true, 67713908996, [63, 55, 7, 8, 0, 4, 16, 30, 46], []⟩,
  ⟨10, true, 34905133024, [55, 7, 8, 0, 4, 60, 16, 24, 30, 46], [213]⟩,
  ⟨8, true, 67662778433, [61, 42, 7, 0, 1, 24, 46, 53], []⟩,
  ⟨6, true, 67713908996, [63, 55, 47, 42, 7, 8], []⟩,
  ⟨7, true, 34905133024, [55, 47, 42, 7, 8, 60, 24], [216]⟩,
  ⟨7, true, 67713908996, [63, 47, 42, 7, 8, 1, 53], []⟩,
  ⟨8, true, 17452565567, [47, 42, 7, 8, 1, 60, 24, 53], [217, 218]⟩,
  ⟨7, true, 67713908996, [63, 55, 42, 7, 8, 0, 46], []⟩,
  ⟨8, true, 34905133024, [55, 42, 7, 8, 0, 60, 24, 46], [220]⟩,
  ⟨8, true, 67713908996, [63, 42, 7, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 10921747082, [42, 7, 8, 0, 1, 60, 24, 46, 53], [215, 219, 221, 222]⟩,
  ⟨8, true, 67662778433, [61, 37, 20, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 37, 20, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 9649033736, [37, 20, 8, 0, 1, 60, 24, 46, 53], [224, 225]⟩,
  ⟨9, true, 67662778433, [61, 20, 7, 0, 1, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 31, 20, 7, 8, 1, 46, 53], []⟩,
  ⟨9, true, 8726282815, [31, 20, 7, 8, 1, 60, 24, 46, 53], [228]⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 20, 7, 8, 30], []⟩,
  ⟨8, true, 34905133024, [55, 47, 20, 7, 8, 60, 24, 30], [230]⟩,
  ⟨8, true, 67713908996, [63, 47, 20, 7, 8, 1, 30, 53], []⟩,
  ⟨9, true, 17452565567, [47, 20, 7, 8, 1, 60, 24, 30, 53], [231, 232]⟩,
  ⟨8, true, 67713908996, [63, 32, 20, 7, 8, 0, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 20, 7, 8, 0, 60, 24, 46, 53], [234]⟩,
  ⟨8, true, 67713908996, [63, 55, 20, 7, 8, 0, 30, 46], []⟩,
  ⟨9, true, 34905133024, [55, 20, 7, 8, 0, 60, 24, 30, 46], [236]⟩,
  ⟨9, true, 67713908996, [63, 20, 7, 8, 0, 1, 30, 46, 53], []⟩,
  ⟨10, true, 2197561474, [20, 7, 8, 0, 1, 60, 24, 30, 46, 53], [223, 226, 227, 229, 233, 235, 237, 238]⟩,
  ⟨9, true, 67662778433, [61, 34, 7, 0, 1, 16, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 34, 7, 8, 16], []⟩,
  ⟨8, true, 34905133024, [55, 47, 34, 7, 8, 60, 16, 24], [241]⟩,
  ⟨8, true, 67713908996, [63, 47, 34, 7, 8, 1, 16, 53], []⟩,
  ⟨9, true, 17452565567, [47, 34, 7, 8, 1, 60, 16, 24, 53], [242, 243]⟩,
  ⟨8, true, 67713908996, [63, 55, 34, 7, 8, 0, 16, 46], []⟩,
  ⟨9, true, 34905133024, [55, 34, 7, 8, 0, 60, 16, 24, 46], [245]⟩,
  ⟨9, true, 67713908996, [63, 34, 7, 8, 0, 1, 16, 46, 53], []⟩,
  ⟨10, true, 8740700680, [34, 7, 8, 0, 1, 60, 16, 24, 46, 53], [223, 240, 244, 246, 247]⟩,
  ⟨9, true, 67662778433, [61, 50, 7, 0, 1, 16, 24, 30, 53], []⟩,
  ⟨9, true, 67713908996, [63, 50, 7, 8, 0, 1, 16, 30, 53], []⟩,
  ⟨10, true, 17464886288, [50, 7, 8, 0, 1, 60, 16, 24, 30, 53], [249, 250]⟩,
  ⟨9, true, 67662778433, [61, 57, 7, 0, 1, 16, 24, 30, 46], []⟩,
  ⟨9, true, 67713908996, [63, 57, 7, 8, 0, 1, 16, 30, 46], []⟩,
  ⟨10, true, 34913257504, [57, 7, 8, 0, 1, 60, 16, 24, 30, 46], [252, 253]⟩,
  ⟨10, true, 67713908996, [63, 7, 8, 0, 1, 4, 16, 30, 46, 53], []⟩,
  ⟨9, true, 67662778433, [61, 38, 7, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 38, 7, 8, 4], []⟩,
  ⟨8, true, 34905133024, [55, 47, 38, 7, 8, 4, 60, 24], [257]⟩,
  ⟨8, true, 67713908996, [63, 47, 38, 7, 8, 1, 4, 53], []⟩,
  ⟨9, true, 17452565567, [47, 38, 7, 8, 1, 4, 60, 24, 53], [258, 259]⟩,
  ⟨8, true, 67713908996, [63, 55, 38, 7, 8, 0, 4, 46], []⟩,
  ⟨9, true, 34905133024, [55, 38, 7, 8, 0, 4, 60, 24, 46], [261]⟩,
  ⟨8, true, 67662778433, [61, 50, 38, 7, 0, 1, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 50, 38, 7, 8, 0, 1, 53], []⟩,
  ⟨9, true, 17464886288, [50, 38, 7, 8, 0, 1, 60, 24, 53], [263, 264]⟩,
  ⟨8, true, 67662778433, [61, 57, 38, 7, 0, 1, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 57, 38, 7, 8, 0, 1, 46], []⟩,
  ⟨9, true, 34913257504, [57, 38, 7, 8, 0, 1, 60, 24, 46], [266, 267]⟩,
  ⟨9, true, 67713908996, [63, 38, 7, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨10, true, 10907853450, [38, 7, 8, 0, 1, 4, 60, 24, 46, 53], [138, 176, 198, 223, 256, 260, 262, 265, 268, 269]⟩,
  ⟨11, true, 1056968704, [7, 8, 0, 1, 4, 60, 16, 24, 30, 46, 53], [148, 151, 161, 171, 172, 186, 190, 194, 208, 212, 214, 239, 248, 251, 254, 255, 270]⟩,
  ⟨9, true, 67662778433, [61, 41, 0, 1, 4, 6, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 41, 8, 4, 6], []⟩,
  ⟨8, true, 34905133024, [55, 47, 41, 8, 4, 6, 60, 24], [273]⟩,
  ⟨8, true, 67713908996, [63, 47, 41, 8, 1, 4, 6, 53], []⟩,
  ⟨9, true, 17452565567, [47, 41, 8, 1, 4, 6, 60, 24, 53], [274, 275]⟩,
  ⟨8, true, 67713908996, [63, 55, 41, 8, 0, 4, 6, 46], []⟩,
  ⟨9, true, 34905133024, [55, 41, 8, 0, 4, 6, 60, 24, 46], [277]⟩,
  ⟨8, true, 67662778433, [61, 50, 41, 0, 1, 6, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 50, 41, 8, 0, 1, 6, 53], []⟩,
  ⟨9, true, 17464886288, [50, 41, 8, 0, 1, 6, 60, 24, 53], [279, 280]⟩,
  ⟨8, true, 67662778433, [61, 57, 41, 0, 1, 6, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 57, 41, 8, 0, 1, 6, 46], []⟩,
  ⟨9, true, 34913257504, [57, 41, 8, 0, 1, 6, 60, 24, 46], [282, 283]⟩,
  ⟨9, true, 67713908996, [63, 41, 8, 0, 1, 4, 6, 46, 53], []⟩,
  ⟨10, true, 10907857546, [41, 8, 0, 1, 4, 6, 60, 24, 46, 53], [8, 138, 272, 276, 278, 281, 284, 285]⟩,
  ⟨10, true, 67662778433, [61, 19, 0, 1, 4, 6, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 50, 31, 19, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17464886288, [50, 31, 19, 8, 1, 6, 60, 24, 53], [288]⟩,
  ⟨9, true, 67713908996, [63, 31, 19, 8, 1, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 19, 8, 1, 4, 6, 60, 24, 46, 53], [289, 290]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 19, 8, 4, 6, 30], []⟩,
  ⟨9, true, 34905133024, [55, 47, 19, 8, 4, 6, 60, 24, 30], [292]⟩,
  ⟨9, true, 67713908996, [63, 47, 19, 8, 1, 4, 6, 30, 53], []⟩,
  ⟨10, true, 17452565567, [47, 19, 8, 1, 4, 6, 60, 24, 30, 53], [293, 294]⟩,
  ⟨8, true, 67713908996, [63, 57, 32, 19, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34913257504, [57, 32, 19, 8, 0, 6, 60, 24, 46], [296]⟩,
  ⟨9, true, 67713908996, [63, 32, 19, 8, 0, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 19, 8, 0, 4, 6, 60, 24, 46, 53], [297, 298]⟩,
  ⟨9, true, 67713908996, [63, 55, 19, 8, 0, 4, 6, 30, 46], []⟩,
  ⟨10, true, 34905133024, [55, 19, 8, 0, 4, 6, 60, 24, 30, 46], [300]⟩,
  ⟨9, true, 67662778433, [61, 34, 19, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 34, 19, 8, 6], []⟩,
  ⟨8, true, 34905133024, [55, 47, 34, 19, 8, 6, 60, 24], [303]⟩,
  ⟨8, true, 67713908996, [63, 47, 34, 19, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452565567, [47, 34, 19, 8, 1, 6, 60, 24, 53], [304, 305]⟩,
  ⟨8, true, 67713908996, [63, 55, 34, 19, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905133024, [55, 34, 19, 8, 0, 6, 60, 24, 46], [307]⟩,
  ⟨9, true, 67713908996, [63, 34, 19, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨10, true, 8740700680, [34, 19, 8, 0, 1, 6, 60, 24, 46, 53], [8, 302, 306, 308, 309]⟩,
  ⟨9, true, 67662778433, [61, 50, 19, 0, 1, 6, 24, 30, 53], []⟩,
  ⟨9, true, 67713908996, [63, 50, 19, 8, 0, 1, 6, 30, 53], []⟩,
  ⟨10, true, 17464886288, [50, 19, 8, 0, 1, 6, 60, 24, 30, 53], [311, 312]⟩,
  ⟨9, true, 67662778433, [61, 57, 19, 0, 1, 6, 24, 30, 46], []⟩,
  ⟨9, true, 67713908996, [63, 57, 19, 8, 0, 1, 6, 30, 46], []⟩,
  ⟨10, true, 34913257504, [57, 19, 8, 0, 1, 6, 60, 24, 30, 46], [314, 315]⟩,
  ⟨9, true, 67662778433, [61, 36, 19, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 36, 19, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 19, 8, 0, 1, 4, 60, 24, 46, 53], [138, 317, 318]⟩,
  ⟨10, true, 67713908996, [63, 19, 8, 0, 1, 4, 6, 30, 46, 53], []⟩,
  ⟨11, true, 2181574786, [19, 8, 0, 1, 4, 6, 60, 24, 30, 46, 53], [24, 148, 286, 287, 291, 295, 299, 301, 310, 313, 316, 319, 320]⟩,
  ⟨8, true, 17464886288, [50, 39, 27, 8, 1, 6, 60, 53], []⟩,
  ⟨9, true, 10907853503, [39, 27, 8, 1, 4, 6, 60, 46, 53], [322]⟩,
  ⟨9, true, 17464886288, [50, 31, 27, 8, 1, 6, 60, 16, 53], []⟩,
  ⟨10, true, 8726282815, [31, 27, 8, 1, 4, 6, 60, 16, 46, 53], [323, 324]⟩,
  ⟨9, true, 34905133024, [55, 47, 27, 8, 4, 6, 60, 16, 30], []⟩,
  ⟨10, true, 17452565567, [47, 27, 8, 1, 4, 6, 60, 16, 30, 53], [326]⟩,
  ⟨8, true, 34913257504, [57, 40, 27, 8, 0, 6, 60, 46], []⟩,
  ⟨9, true, 10907856842, [40, 27, 8, 0, 4, 6, 60, 46, 53], [328]⟩,
  ⟨9, true, 34913257504, [57, 32, 27, 8, 0, 6, 60, 16, 46], []⟩,
  ⟨10, true, 8726286280, [32, 27, 8, 0, 4, 6, 60, 16, 46, 53], [329, 330]⟩,
  ⟨10, true, 34905133024, [55, 27, 8, 0, 4, 6, 60, 16, 30, 46], []⟩,
  ⟨7, true, 34905133024, [55, 47, 42, 27, 8, 6, 60], []⟩,
  ⟨8, true, 17452565567, [47, 42, 27, 8, 1, 6, 60, 53], [333]⟩,
  ⟨8, true, 34905133024, [55, 42, 27, 8, 0, 6, 60, 46], []⟩,
  ⟨9, true, 10921747082, [42, 27, 8, 0, 1, 6, 60, 46, 53], [334, 335]⟩,
  ⟨8, true, 34905133024, [55, 47, 34, 27, 8, 6, 60, 16], []⟩,
  ⟨9, true, 17452565567, [47, 34, 27, 8, 1, 6, 60, 16, 53], [337]⟩,
  ⟨9, true, 34905133024, [55, 34, 27, 8, 0, 6, 60, 16, 46], []⟩,
  ⟨10, true, 8740700680, [34, 27, 8, 0, 1, 6, 60, 16, 46, 53], [336, 338, 339]⟩,
  ⟨10, true, 17464886288, [50, 27, 8, 0, 1, 6, 60, 16, 30, 53], []⟩,
  ⟨10, true, 34913257504, [57, 27, 8, 0, 1, 6, 60, 16, 30, 46], []⟩,
  ⟨9, true, 11797045898, [44, 27, 8, 0, 1, 4, 60, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 27, 8, 0, 1, 4, 60, 16, 46, 53], [343]⟩,
  ⟨8, true, 34905133024, [55, 47, 38, 27, 8, 4, 6, 60], []⟩,
  ⟨9, true, 17452565567, [47, 38, 27, 8, 1, 4, 6, 60, 53], [345]⟩,
  ⟨9, true, 34905133024, [55, 38, 27, 8, 0, 4, 6, 60, 46], []⟩,
  ⟨9, true, 17464886288, [50, 38, 27, 8, 0, 1, 6, 60, 53], []⟩,
  ⟨9, true, 34913257504, [57, 38, 27, 8, 0, 1, 6, 60, 46], []⟩,
  ⟨10, true, 10907853450, [38, 27, 8, 0, 1, 4, 6, 60, 46, 53], [323, 329, 336, 343, 346, 347, 348, 349]⟩,
  ⟨11, true, 4363145476, [27, 8, 0, 1, 4, 6, 60, 16, 30, 46, 53], [325, 327, 331, 332, 340, 341, 342, 344, 350]⟩,
  ⟨10, true, 67662778433, [61, 33, 0, 1, 4, 6, 16, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 33, 8, 4, 6, 16], []⟩,
  ⟨9, true, 34905133024, [55, 47, 33, 8, 4, 6, 60, 16, 24], [353]⟩,
  ⟨9, true, 67713908996, [63, 47, 33, 8, 1, 4, 6, 16, 53], []⟩,
  ⟨10, true, 17452565567, [47, 33, 8, 1, 4, 6, 60, 16, 24, 53], [354, 355]⟩,
  ⟨9, true, 67713908996, [63, 55, 33, 8, 0, 4, 6, 16, 46], []⟩,
  ⟨10, true, 34905133024, [55, 33, 8, 0, 4, 6, 60, 16, 24, 46], [357]⟩,
  ⟨9, true, 67662778433, [61, 50, 33, 0, 1, 6, 16, 24, 53], []⟩,
  ⟨9, true, 67713908996, [63, 50, 33, 8, 0, 1, 6, 16, 53], []⟩,
  ⟨10, true, 17464886288, [50, 33, 8, 0, 1, 6, 60, 16, 24, 53], [359, 360]⟩,
  ⟨9, true, 67662778433, [61, 57, 33, 0, 1, 6, 16, 24, 46], []⟩,
  ⟨9, true, 67713908996, [63, 57, 33, 8, 0, 1, 6, 16, 46], []⟩,
  ⟨10, true, 34913257504, [57, 33, 8, 0, 1, 6, 60, 16, 24, 46], [362, 363]⟩,
  ⟨10, true, 67713908996, [63, 33, 8, 0, 1, 4, 6, 16, 46, 53], []⟩,
  ⟨11, true, 8726286856, [33, 8, 0, 1, 4, 6, 60, 16, 24, 46, 53], [33, 151, 286, 352, 356, 358, 361, 364, 365]⟩,
  ⟨10, true, 67662778433, [61, 49, 0, 1, 4, 6, 16, 24, 30, 53], []⟩,
  ⟨9, true, 67713908996, [63, 55, 49, 8, 0, 4, 6, 16, 30], []⟩,
  ⟨10, true, 34905133024, [55, 49, 8, 0, 4, 6, 60, 16, 24, 30], [368]⟩,
  ⟨9, true, 67662778433, [61, 57, 49, 0, 1, 6, 16, 24, 30], []⟩,
  ⟨9, true, 67713908996, [63, 57, 49, 8, 0, 1, 6, 16, 30], []⟩,
  ⟨10, true, 34913257504, [57, 49, 8, 0, 1, 6, 60, 16, 24, 30], [370, 371]⟩,
  ⟨10, true, 67713908996, [63, 49, 8, 0, 1, 4, 6, 16, 30, 53], []⟩,
  ⟨11, true, 17452569616, [49, 8, 0, 1, 4, 6, 60, 16, 24, 30, 53], [36, 367, 369, 372, 373]⟩,
  ⟨10, true, 67662778433, [61, 56, 0, 1, 4, 6, 16, 24, 30, 46], []⟩,
  ⟨10, true, 67713908996, [63, 56, 8, 0, 1, 4, 6, 16, 30, 46], []⟩,
  ⟨11, true, 34905135136, [56, 8, 0, 1, 4, 6, 60, 16, 24, 30, 46], [39, 375, 376]⟩,
  ⟨7, true, 34913257504, [57, 40, 27, 9, 6, 60, 46], []⟩,
  ⟨8, true, 10907856842, [40, 27, 9, 4, 6, 60, 46, 53], [378]⟩,
  ⟨8, true, 34913257504, [57, 32, 27, 9, 6, 60, 16, 46], []⟩,
  ⟨9, true, 8726286280, [32, 27, 9, 4, 6, 60, 16, 46, 53], [379, 380]⟩,
  ⟨9, true, 34913257504, [57, 27, 9, 1, 6, 60, 16, 30, 46], []⟩,
  ⟨8, true, 34913257504, [57, 38, 27, 9, 1, 6, 60, 46], []⟩,
  ⟨9, true, 10907853450, [38, 27, 9, 1, 4, 6, 60, 46, 53], [379, 383]⟩,
  ⟨10, true, 4363145476, [27, 9, 1, 4, 6, 60, 16, 30, 46, 53], [381, 382, 384]⟩,
  ⟨10, true, 34905135136, [56, 9, 1, 4, 6, 60, 16, 24, 30, 46], [40]⟩,
  ⟨8, true, 34905135136, [56, 40, 9, 4, 6, 60, 24, 46], [41]⟩,
  ⟨8, true, 34913257504, [57, 40, 9, 2, 6, 60, 24, 46], [41]⟩,
  ⟨9, true, 10907856842, [40, 9, 2, 4, 6, 60, 24, 46, 53], [387, 388]⟩,
  ⟨8, true, 34913257504, [57, 27, 18, 9, 6, 60, 30, 46], []⟩,
  ⟨9, true, 4363145476, [27, 18, 9, 4, 6, 60, 30, 46, 53], [379, 390]⟩,
  ⟨9, true, 34905135136, [56, 18, 9, 4, 6, 60, 24, 30, 46], [43]⟩,
  ⟨9, true, 34913257504, [57, 18, 9, 2, 6, 60, 24, 30, 46], [43]⟩,
  ⟨10, true, 2181574594, [18, 9, 2, 4, 6, 60, 24, 30, 46, 53], [389, 391, 392, 393]⟩,
  ⟨9, true, 34905135136, [56, 32, 9, 4, 6, 60, 16, 24, 46], [45]⟩,
  ⟨9, true, 34913257504, [57, 32, 9, 2, 6, 60, 16, 24, 46], [45]⟩,
  ⟨10, true, 8726286280, [32, 9, 2, 4, 6, 60, 16, 24, 46, 53], [389, 395, 396]⟩,
  ⟨10, true, 34913257504, [57, 9, 2, 1, 6, 60, 16, 24, 30, 46], [40]⟩,
  ⟨9, true, 34905135136, [56, 38, 9, 1, 4, 6, 60, 24, 46], [47]⟩,
  ⟨9, true, 34913257504, [57, 38, 9, 2, 1, 6, 60, 24, 46], [47]⟩,
  ⟨10, true, 10907853450, [38, 9, 2, 1, 4, 6, 60, 24, 46, 53], [389, 399, 400]⟩,
  ⟨11, true, 1090785407, [9, 2, 1, 4, 6, 60, 16, 24, 30, 46, 53], [385, 386, 394, 397, 398, 401]⟩,
  ⟨7, true, 17464886288, [50, 39, 27, 10, 6, 60, 53], []⟩,
  ⟨8, true, 10907853503, [39, 27, 10, 4, 6, 60, 46, 53], [403]⟩,
  ⟨8, true, 17464886288, [50, 31, 27, 10, 6, 60, 16, 53], []⟩,
  ⟨9, true, 8726282815, [31, 27, 10, 4, 6, 60, 16, 46, 53], [404, 405]⟩,
  ⟨9, true, 17464886288, [50, 27, 10, 0, 6, 60, 16, 30, 53], []⟩,
  ⟨8, true, 17464886288, [50, 38, 27, 10, 0, 6, 60, 53], []⟩,
  ⟨9, true, 10907853450, [38, 27, 10, 0, 4, 6, 60, 46, 53], [404, 408]⟩,
  ⟨10, true, 4363145476, [27, 10, 0, 4, 6, 60, 16, 30, 46, 53], [406, 407, 409]⟩,
  ⟨10, true, 17452569616, [49, 10, 0, 4, 6, 60, 16, 24, 30, 53], [50]⟩,
  ⟨8, true, 17452569616, [49, 39, 10, 4, 6, 60, 24, 53], [51]⟩,
  ⟨8, true, 17464886288, [50, 39, 10, 2, 6, 60, 24, 53], [51]⟩,
  ⟨9, true, 10907853503, [39, 10, 2, 4, 6, 60, 24, 46, 53], [412, 413]⟩,
  ⟨8, true, 17464886288, [50, 27, 17, 10, 6, 60, 30, 53], []⟩,
  ⟨9, true, 4363145476, [27, 17, 10, 4, 6, 60, 30, 46, 53], [404, 415]⟩,
  ⟨9, true, 17452569616, [49, 17, 10, 4, 6, 60, 24, 30, 53], [53]⟩,
  ⟨9, true, 17464886288, [50, 17, 10, 2, 6, 60, 24, 30, 53], [53]⟩,
  ⟨10, true, 2181570751, [17, 10, 2, 4, 6, 60, 24, 30, 46, 53], [414, 416, 417, 418]⟩,
  ⟨9, true, 17452569616, [49, 31, 10, 4, 6, 60, 16, 24, 53], [55]⟩,
  ⟨9, true, 17464886288, [50, 31, 10, 2, 6, 60, 16, 24, 53], [55]⟩,
  ⟨10, true, 8726282815, [31, 10, 2, 4, 6, 60, 16, 24, 46, 53], [414, 420, 421]⟩,
  ⟨10, true, 17464886288, [50, 10, 2, 0, 6, 60, 16, 24, 30, 53], [50]⟩,
  ⟨9, true, 17452569616, [49, 38, 10, 0, 4, 6, 60, 24, 53], [57]⟩,
  ⟨9, true, 17464886288, [50, 38, 10, 2, 0, 6, 60, 24, 53], [57]⟩,
  ⟨10, true, 10907853450, [38, 10, 2, 0, 4, 6, 60, 24, 46, 53], [414, 424, 425]⟩,
  ⟨11, true, 1090789313, [10, 2, 0, 4, 6, 60, 16, 24, 30, 46, 53], [410, 411, 419, 422, 423, 426]⟩,
  ⟨11, true, 67662778433, [61, 2, 0, 1, 4, 6, 16, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 39, 8, 1, 4, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 39, 8, 1, 4, 6, 60, 24, 53], [62, 429]⟩,
  ⟨8, true, 67713908996, [63, 56, 39, 8, 1, 4, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 39, 8, 1, 4, 6, 60, 24, 46], [431]⟩,
  ⟨7, true, 67713908996, [63, 56, 50, 39, 8, 1, 6], []⟩,
  ⟨8, true, 34905135136, [56, 50, 39, 8, 1, 6, 60, 24], [433]⟩,
  ⟨8, true, 67713908996, [63, 50, 39, 2, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17464886288, [50, 39, 2, 8, 1, 6, 60, 24, 53], [62, 434, 435]⟩,
  ⟨9, true, 67713908996, [63, 39, 2, 8, 1, 4, 6, 46, 53], []⟩,
  ⟨10, true, 10907853503, [39, 2, 8, 1, 4, 6, 60, 24, 46, 53], [430, 432, 436, 437]⟩,
  ⟨9, true, 8726286280, [32, 27, 17, 8, 4, 6, 60, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 27, 17, 8, 1, 6, 60, 46, 53], []⟩,
  ⟨9, true, 17464886288, [50, 27, 17, 8, 1, 6, 60, 30, 53], []⟩,
  ⟨9, true, 9649029640, [36, 27, 17, 8, 1, 4, 60, 46, 53], []⟩,
  ⟨10, true, 4363145476, [27, 17, 8, 1, 4, 6, 60, 30, 46, 53], [323, 439, 440, 441, 442]⟩,
  ⟨8, true, 67713908996, [63, 50, 33, 17, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17464886288, [50, 33, 17, 8, 1, 6, 60, 24, 53], [444]⟩,
  ⟨9, true, 67713908996, [63, 33, 17, 8, 1, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726286856, [33, 17, 8, 1, 4, 6, 60, 24, 46, 53], [66, 178, 445, 446]⟩,
  ⟨9, true, 67713908996, [63, 49, 17, 8, 1, 4, 6, 30, 53], []⟩,
  ⟨10, true, 17452569616, [49, 17, 8, 1, 4, 6, 60, 24, 30, 53], [68, 448]⟩,
  ⟨9, true, 67713908996, [63, 56, 17, 8, 1, 4, 6, 30, 46], []⟩,
  ⟨10, true, 34905135136, [56, 17, 8, 1, 4, 6, 60, 24, 30, 46], [450]⟩,
  ⟨8, true, 67713908996, [63, 49, 32, 17, 8, 4, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 32, 17, 8, 4, 6, 60, 24, 53], [452]⟩,
  ⟨8, true, 67713908996, [63, 56, 32, 17, 8, 4, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 32, 17, 8, 4, 6, 60, 24, 46], [454]⟩,
  ⟨9, true, 67713908996, [63, 32, 17, 2, 8, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 17, 2, 8, 4, 6, 60, 24, 46, 53], [453, 455, 456]⟩,
  ⟨8, true, 67713908996, [63, 49, 34, 17, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 34, 17, 8, 1, 6, 60, 24, 53], [458]⟩,
  ⟨8, true, 67713908996, [63, 56, 34, 17, 8, 1, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 34, 17, 8, 1, 6, 60, 24, 46], [460]⟩,
  ⟨9, true, 67713908996, [63, 34, 17, 2, 8, 1, 6, 46, 53], []⟩,
  ⟨10, true, 8740700680, [34, 17, 2, 8, 1, 6, 60, 24, 46, 53], [66, 459, 461, 462]⟩,
  ⟨8, true, 67713908996, [63, 56, 50, 17, 8, 1, 6, 30], []⟩,
  ⟨9, true, 34905135136, [56, 50, 17, 8, 1, 6, 60, 24, 30], [464]⟩,
  ⟨9, true, 67713908996, [63, 50, 17, 2, 8, 1, 6, 30, 53], []⟩,
  ⟨10, true, 17464886288, [50, 17, 2, 8, 1, 6, 60, 24, 30, 53], [68, 465, 466]⟩,
  ⟨8, true, 67713908996, [63, 49, 36, 17, 8, 1, 4, 53], []⟩,
  ⟨9, true, 17452569616, [49, 36, 17, 8, 1, 4, 60, 24, 53], [468]⟩,
  ⟨8, true, 67713908996, [63, 56, 36, 17, 8, 1, 4, 46], []⟩,
  ⟨9, true, 34905135136, [56, 36, 17, 8, 1, 4, 60, 24, 46], [470]⟩,
  ⟨9, true, 67713908996, [63, 36, 17, 2, 8, 1, 4, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 17, 2, 8, 1, 4, 60, 24, 46, 53], [178, 469, 471, 472]⟩,
  ⟨10, true, 67713908996, [63, 17, 2, 8, 1, 4, 6, 30, 46, 53], []⟩,
  ⟨11, true, 2181570751, [17, 2, 8, 1, 4, 6, 60, 24, 30, 46, 53], [438, 443, 447, 449, 451, 457, 463, 467, 473, 474]⟩,
  ⟨9, true, 67713908996, [63, 49, 31, 8, 1, 4, 6, 16, 53], []⟩,
  ⟨10, true, 17452569616, [49, 31, 8, 1, 4, 6, 60, 16, 24, 53], [76, 476]⟩,
  ⟨9, true, 67713908996, [63, 56, 31, 8, 1, 4, 6, 16, 46], []⟩,
  ⟨10, true, 34905135136, [56, 31, 8, 1, 4, 6, 60, 16, 24, 46], [478]⟩,
  ⟨8, true, 67713908996, [63, 56, 50, 31, 8, 1, 6, 16], []⟩,
  ⟨9, true, 34905135136, [56, 50, 31, 8, 1, 6, 60, 16, 24], [480]⟩,
  ⟨9, true, 67713908996, [63, 50, 31, 2, 8, 1, 6, 16, 53], []⟩,
  ⟨10, true, 17464886288, [50, 31, 2, 8, 1, 6, 60, 16, 24, 53], [76, 481, 482]⟩,
  ⟨10, true, 67713908996, [63, 31, 2, 8, 1, 4, 6, 16, 46, 53], []⟩,
  ⟨11, true, 8726282815, [31, 2, 8, 1, 4, 6, 60, 16, 24, 46, 53], [438, 477, 479, 483, 484]⟩,
  ⟨9, true, 67713908996, [63, 56, 47, 8, 1, 4, 6, 16, 30], []⟩,
  ⟨10, true, 34905135136, [56, 47, 8, 1, 4, 6, 60, 16, 24, 30], [486]⟩,
  ⟨9, true, 67713908996, [63, 55, 47, 2, 8, 4, 6, 16, 30], []⟩,
  ⟨10, true, 34905133024, [55, 47, 2, 8, 4, 6, 60, 16, 24, 30], [488]⟩,
  ⟨10, true, 67713908996, [63, 47, 2, 8, 1, 4, 6, 16, 30, 53], []⟩,
  ⟨11, true, 17452565567, [47, 2, 8, 1, 4, 6, 60, 16, 24, 30, 53], [487, 489, 490]⟩,
  ⟨7, true, 67713908996, [63, 57, 49, 40, 8, 0, 6], []⟩,
  ⟨8, true, 34913257504, [57, 49, 40, 8, 0, 6, 60, 24], [492]⟩,
  ⟨8, true, 67713908996, [63, 49, 40, 8, 0, 4, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 40, 8, 0, 4, 6, 60, 24, 53], [493, 494]⟩,
  ⟨8, true, 67713908996, [63, 56, 40, 8, 0, 4, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 40, 8, 0, 4, 6, 60, 24, 46], [84, 496]⟩,
  ⟨8, true, 67713908996, [63, 57, 40, 2, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34913257504, [57, 40, 2, 8, 0, 6, 60, 24, 46], [84, 498]⟩,
  ⟨9, true, 67713908996, [63, 40, 2, 8, 0, 4, 6, 46, 53], []⟩,
  ⟨10, true, 10907856842, [40, 2, 8, 0, 4, 6, 60, 24, 46, 53], [495, 497, 499, 500]⟩,
  ⟨9, true, 8726282815, [31, 27, 18, 8, 4, 6, 60, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 27, 18, 8, 0, 6, 60, 46, 53], []⟩,
  ⟨9, true, 34913257504, [57, 27, 18, 8, 0, 6, 60, 30, 46], []⟩,
  ⟨9, true, 9649029640, [36, 27, 18, 8, 0, 4, 60, 46, 53], []⟩,
  ⟨10, true, 4363145476, [27, 18, 8, 0, 4, 6, 60, 30, 46, 53], [329, 502, 503, 504, 505]⟩,
  ⟨8, true, 67713908996, [63, 57, 33, 18, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34913257504, [57, 33, 18, 8, 0, 6, 60, 24, 46], [507]⟩,
  ⟨9, true, 67713908996, [63, 33, 18, 8, 0, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726286856, [33, 18, 8, 0, 4, 6, 60, 24, 46, 53], [88, 200, 508, 509]⟩,
  ⟨8, true, 67713908996, [63, 57, 49, 18, 8, 0, 6, 30], []⟩,
  ⟨9, true, 34913257504, [57, 49, 18, 8, 0, 6, 60, 24, 30], [511]⟩,
  ⟨9, true, 67713908996, [63, 49, 18, 8, 0, 4, 6, 30, 53], []⟩,
  ⟨10, true, 17452569616, [49, 18, 8, 0, 4, 6, 60, 24, 30, 53], [512, 513]⟩,
  ⟨9, true, 67713908996, [63, 56, 18, 8, 0, 4, 6, 30, 46], []⟩,
  ⟨10, true, 34905135136, [56, 18, 8, 0, 4, 6, 60, 24, 30, 46], [90, 515]⟩,
  ⟨8, true, 67713908996, [63, 49, 31, 18, 8, 4, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 31, 18, 8, 4, 6, 60, 24, 53], [517]⟩,
  ⟨8, true, 67713908996, [63, 56, 31, 18, 8, 4, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 31, 18, 8, 4, 6, 60, 24, 46], [519]⟩,
  ⟨9, true, 67713908996, [63, 31, 18, 2, 8, 4, 6, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 18, 2, 8, 4, 6, 60, 24, 46, 53], [518, 520, 521]⟩,
  ⟨8, true, 67713908996, [63, 49, 34, 18, 8, 0, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 34, 18, 8, 0, 6, 60, 24, 53], [523]⟩,
  ⟨8, true, 67713908996, [63, 56, 34, 18, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 34, 18, 8, 0, 6, 60, 24, 46], [525]⟩,
  ⟨9, true, 67713908996, [63, 34, 18, 2, 8, 0, 6, 46, 53], []⟩,
  ⟨10, true, 8740700680, [34, 18, 2, 8, 0, 6, 60, 24, 46, 53], [88, 524, 526, 527]⟩,
  ⟨9, true, 67713908996, [63, 57, 18, 2, 8, 0, 6, 30, 46], []⟩,
  ⟨10, true, 34913257504, [57, 18, 2, 8, 0, 6, 60, 24, 30, 46], [90, 529]⟩,
  ⟨8, true, 67713908996, [63, 49, 36, 18, 8, 0, 4, 53], []⟩,
  ⟨9, true, 17452569616, [49, 36, 18, 8, 0, 4, 60, 24, 53], [531]⟩,
  ⟨8, true, 67713908996, [63, 56, 36, 18, 8, 0, 4, 46], []⟩,
  ⟨9, true, 34905135136, [56, 36, 18, 8, 0, 4, 60, 24, 46], [533]⟩,
  ⟨9, true, 67713908996, [63, 36, 18, 2, 8, 0, 4, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 18, 2, 8, 0, 4, 60, 24, 46, 53], [200, 532, 534, 535]⟩,
  ⟨10, true, 67713908996, [63, 18, 2, 8, 0, 4, 6, 30, 46, 53], []⟩,
  ⟨11, true, 2181574594, [18, 2, 8, 0, 4, 6, 60, 24, 30, 46, 53], [501, 506, 510, 514, 516, 522, 528, 530, 536, 537]⟩,
  ⟨8, true, 67713908996, [63, 57, 49, 32, 8, 0, 6, 16], []⟩,
  ⟨9, true, 34913257504, [57, 49, 32, 8, 0, 6, 60, 16, 24], [539]⟩,
  ⟨9, true, 67713908996, [63, 49, 32, 8, 0, 4, 6, 16, 53], []⟩,
  ⟨10, true, 17452569616, [49, 32, 8, 0, 4, 6, 60, 16, 24, 53], [540, 541]⟩,
  ⟨9, true, 67713908996, [63, 56, 32, 8, 0, 4, 6, 16, 46], []⟩,
  ⟨10, true, 34905135136, [56, 32, 8, 0, 4, 6, 60, 16, 24, 46], [98, 543]⟩,
  ⟨9, true, 67713908996, [63, 57, 32, 2, 8, 0, 6, 16, 46], []⟩,
  ⟨10, true, 34913257504, [57, 32, 2, 8, 0, 6, 60, 16, 24, 46], [98, 545]⟩,
  ⟨10, true, 67713908996, [63, 32, 2, 8, 0, 4, 6, 16, 46, 53], []⟩,
  ⟨11, true, 8726286280, [32, 2, 8, 0, 4, 6, 60, 16, 24, 46, 53], [501, 542, 544, 546, 547]⟩,
  ⟨10, true, 67713908996, [63, 55, 2, 8, 0, 4, 6, 16, 30, 46], []⟩,
  ⟨11, true, 34905133024, [55, 2, 8, 0, 4, 6, 60, 16, 24, 30, 46], [549]⟩,
  ⟨8, true, 67662778433, [61, 49, 42, 0, 1, 6, 24, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 49, 42, 8, 0, 6], []⟩,
  ⟨8, true, 34905133024, [55, 49, 42, 8, 0, 6, 60, 24], [552]⟩,
  ⟨8, true, 67713908996, [63, 49, 42, 8, 0, 1, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 42, 8, 0, 1, 6, 60, 24, 53], [551, 553, 554]⟩,
  ⟨8, true, 67662778433, [61, 56, 42, 0, 1, 6, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 56, 42, 8, 0, 1, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 42, 8, 0, 1, 6, 60, 24, 46], [556, 557]⟩,
  ⟨9, true, 67662778433, [61, 42, 2, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 56, 47, 42, 8, 1, 6], []⟩,
  ⟨8, true, 34905135136, [56, 47, 42, 8, 1, 6, 60, 24], [560]⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 42, 2, 8, 6], []⟩,
  ⟨8, true, 34905133024, [55, 47, 42, 2, 8, 6, 60, 24], [562]⟩,
  ⟨8, true, 67713908996, [63, 47, 42, 2, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452565567, [47, 42, 2, 8, 1, 6, 60, 24, 53], [561, 563, 564]⟩,
  ⟨8, true, 67713908996, [63, 55, 42, 2, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905133024, [55, 42, 2, 8, 0, 6, 60, 24, 46], [566]⟩,
  ⟨9, true, 67713908996, [63, 42, 2, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨10, true, 10921747082, [42, 2, 8, 0, 1, 6, 60, 24, 46, 53], [8, 555, 558, 559, 565, 567, 568]⟩,
  ⟨9, true, 8726282815, [31, 27, 20, 8, 1, 6, 60, 46, 53], []⟩,
  ⟨8, true, 34905133024, [55, 47, 27, 20, 8, 6, 60, 30], []⟩,
  ⟨9, true, 17452565567, [47, 27, 20, 8, 1, 6, 60, 30, 53], [571]⟩,
  ⟨9, true, 8726286280, [32, 27, 20, 8, 0, 6, 60, 46, 53], []⟩,
  ⟨9, true, 34905133024, [55, 27, 20, 8, 0, 6, 60, 30, 46], []⟩,
  ⟨9, true, 9649029640, [36, 27, 20, 8, 0, 1, 60, 46, 53], []⟩,
  ⟨10, true, 4363145476, [27, 20, 8, 0, 1, 6, 60, 30, 46, 53], [336, 570, 572, 573, 574, 575]⟩,
  ⟨9, true, 67662778433, [61, 33, 20, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨7, true, 67713908996, [63, 55, 47, 33, 20, 8, 6], []⟩,
  ⟨8, true, 34905133024, [55, 47, 33, 20, 8, 6, 60, 24], [578]⟩,
  ⟨8, true, 67713908996, [63, 47, 33, 20, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452565567, [47, 33, 20, 8, 1, 6, 60, 24, 53], [579, 580]⟩,
  ⟨8, true, 67713908996, [63, 55, 33, 20, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905133024, [55, 33, 20, 8, 0, 6, 60, 24, 46], [582]⟩,
  ⟨9, true, 67713908996, [63, 33, 20, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨10, true, 8726286856, [33, 20, 8, 0, 1, 6, 60, 24, 46, 53], [8, 226, 577, 581, 583, 584]⟩,
  ⟨9, true, 67662778433, [61, 49, 20, 0, 1, 6, 24, 30, 53], []⟩,
  ⟨8, true, 67713908996, [63, 55, 49, 20, 8, 0, 6, 30], []⟩,
  ⟨9, true, 34905133024, [55, 49, 20, 8, 0, 6, 60, 24, 30], [587]⟩,
  ⟨9, true, 67713908996, [63, 49, 20, 8, 0, 1, 6, 30, 53], []⟩,
  ⟨10, true, 17452569616, [49, 20, 8, 0, 1, 6, 60, 24, 30, 53], [586, 588, 589]⟩,
  ⟨9, true, 67662778433, [61, 56, 20, 0, 1, 6, 24, 30, 46], []⟩,
  ⟨9, true, 67713908996, [63, 56, 20, 8, 0, 1, 6, 30, 46], []⟩,
  ⟨10, true, 34905135136, [56, 20, 8, 0, 1, 6, 60, 24, 30, 46], [591, 592]⟩,
  ⟨10, true, 67662778433, [61, 20, 2, 0, 1, 6, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 31, 20, 8, 1, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 31, 20, 8, 1, 6, 60, 24, 53], [595]⟩,
  ⟨8, true, 67713908996, [63, 56, 31, 20, 8, 1, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 31, 20, 8, 1, 6, 60, 24, 46], [597]⟩,
  ⟨9, true, 67713908996, [63, 31, 20, 2, 8, 1, 6, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 20, 2, 8, 1, 6, 60, 24, 46, 53], [596, 598, 599]⟩,
  ⟨8, true, 67713908996, [63, 56, 47, 20, 8, 1, 6, 30], []⟩,
  ⟨9, true, 34905135136, [56, 47, 20, 8, 1, 6, 60, 24, 30], [601]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 20, 2, 8, 6, 30], []⟩,
  ⟨9, true, 34905133024, [55, 47, 20, 2, 8, 6, 60, 24, 30], [603]⟩,
  ⟨9, true, 67713908996, [63, 47, 20, 2, 8, 1, 6, 30, 53], []⟩,
  ⟨10, true, 17452565567, [47, 20, 2, 8, 1, 6, 60, 24, 30, 53], [602, 604, 605]⟩,
  ⟨8, true, 67713908996, [63, 49, 32, 20, 8, 0, 6, 53], []⟩,
  ⟨9, true, 17452569616, [49, 32, 20, 8, 0, 6, 60, 24, 53], [607]⟩,
  ⟨8, true, 67713908996, [63, 56, 32, 20, 8, 0, 6, 46], []⟩,
  ⟨9, true, 34905135136, [56, 32, 20, 8, 0, 6, 60, 24, 46], [609]⟩,
  ⟨9, true, 67713908996, [63, 32, 20, 2, 8, 0, 6, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 20, 2, 8, 0, 6, 60, 24, 46, 53], [608, 610, 611]⟩,
  ⟨9, true, 67713908996, [63, 55, 20, 2, 8, 0, 6, 30, 46], []⟩,
  ⟨10, true, 34905133024, [55, 20, 2, 8, 0, 6, 60, 24, 30, 46], [613]⟩,
  ⟨8, true, 67662778433, [61, 49, 36, 20, 0, 1, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 36, 20, 8, 0, 1, 53], []⟩,
  ⟨9, true, 17452569616, [49, 36, 20, 8, 0, 1, 60, 24, 53], [615, 616]⟩,
  ⟨8, true, 67662778433, [61, 56, 36, 20, 0, 1, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 56, 36, 20, 8, 0, 1, 46], []⟩,
  ⟨9, true, 34905135136, [56, 36, 20, 8, 0, 1, 60, 24, 46], [618, 619]⟩,
  ⟨9, true, 67662778433, [61, 36, 20, 2, 0, 1, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 36, 20, 2, 8, 0, 1, 46, 53], []⟩,
  ⟨10, true, 9649029640, [36, 20, 2, 8, 0, 1, 60, 24, 46, 53], [226, 617, 620, 621, 622]⟩,
  ⟨10, true, 67713908996, [63, 20, 2, 8, 0, 1, 6, 30, 46, 53], []⟩,
  ⟨11, true, 2197561474, [20, 2, 8, 0, 1, 6, 60, 24, 30, 46, 53], [24, 569, 576, 585, 590, 593, 594, 600, 606, 612, 614, 623, 624]⟩,
  ⟨9, true, 67662778433, [61, 49, 34, 0, 1, 6, 16, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 55, 49, 34, 8, 0, 6, 16], []⟩,
  ⟨9, true, 34905133024, [55, 49, 34, 8, 0, 6, 60, 16, 24], [627]⟩,
  ⟨9, true, 67713908996, [63, 49, 34, 8, 0, 1, 6, 16, 53], []⟩,
  ⟨10, true, 17452569616, [49, 34, 8, 0, 1, 6, 60, 16, 24, 53], [626, 628, 629]⟩,
  ⟨9, true, 67662778433, [61, 56, 34, 0, 1, 6, 16, 24, 46], []⟩,
  ⟨9, true, 67713908996, [63, 56, 34, 8, 0, 1, 6, 16, 46], []⟩,
  ⟨10, true, 34905135136, [56, 34, 8, 0, 1, 6, 60, 16, 24, 46], [631, 632]⟩,
  ⟨10, true, 67662778433, [61, 34, 2, 0, 1, 6, 16, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 56, 47, 34, 8, 1, 6, 16], []⟩,
  ⟨9, true, 34905135136, [56, 47, 34, 8, 1, 6, 60, 16, 24], [635]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 34, 2, 8, 6, 16], []⟩,
  ⟨9, true, 34905133024, [55, 47, 34, 2, 8, 6, 60, 16, 24], [637]⟩,
  ⟨9, true, 67713908996, [63, 47, 34, 2, 8, 1, 6, 16, 53], []⟩,
  ⟨10, true, 17452565567, [47, 34, 2, 8, 1, 6, 60, 16, 24, 53], [636, 638, 639]⟩,
  ⟨9, true, 67713908996, [63, 55, 34, 2, 8, 0, 6, 16, 46], []⟩,
  ⟨10, true, 34905133024, [55, 34, 2, 8, 0, 6, 60, 16, 24, 46], [641]⟩,
  ⟨10, true, 67713908996, [63, 34, 2, 8, 0, 1, 6, 16, 46, 53], []⟩,
  ⟨11, true, 8740700680, [34, 2, 8, 0, 1, 6, 60, 16, 24, 46, 53], [33, 569, 630, 633, 634, 640, 642, 643]⟩,
  ⟨9, true, 67662778433, [61, 56, 50, 0, 1, 6, 16, 24, 30], []⟩,
  ⟨9, true, 67713908996, [63, 56, 50, 8, 0, 1, 6, 16, 30], []⟩,
  ⟨10, true, 34905135136, [56, 50, 8, 0, 1, 6, 60, 16, 24, 30], [645, 646]⟩,
  ⟨10, true, 67662778433, [61, 50, 2, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨10, true, 67713908996, [63, 50, 2, 8, 0, 1, 6, 16, 30, 53], []⟩,
  ⟨11, true, 17464886288, [50, 2, 8, 0, 1, 6, 60, 16, 24, 30, 53], [36, 647, 648, 649]⟩,
  ⟨10, true, 67662778433, [61, 57, 2, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨10, true, 67713908996, [63, 57, 2, 8, 0, 1, 6, 16, 30, 46], []⟩,
  ⟨11, true, 34913257504, [57, 2, 8, 0, 1, 6, 60, 16, 24, 30, 46], [39, 651, 652]⟩,
  ⟨8, true, 67662778433, [61, 49, 44, 0, 1, 4, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 44, 8, 0, 1, 4, 53], []⟩,
  ⟨9, true, 17452569616, [49, 44, 8, 0, 1, 4, 60, 24, 53], [654, 655]⟩,
  ⟨8, true, 67662778433, [61, 56, 44, 0, 1, 4, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 56, 44, 8, 0, 1, 4, 46], []⟩,
  ⟨9, true, 34905135136, [56, 44, 8, 0, 1, 4, 60, 24, 46], [657, 658]⟩,
  ⟨9, true, 67662778433, [61, 44, 2, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 44, 2, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨10, true, 11797045898, [44, 2, 8, 0, 1, 4, 60, 24, 46, 53], [138, 656, 659, 660, 661]⟩,
  ⟨9, true, 8726282815, [31, 27, 22, 8, 1, 4, 60, 46, 53], []⟩,
  ⟨9, true, 8726286280, [32, 27, 22, 8, 0, 4, 60, 46, 53], []⟩,
  ⟨9, true, 8740700680, [34, 27, 22, 8, 0, 1, 60, 46, 53], []⟩,
  ⟨10, true, 4363145476, [27, 22, 8, 0, 1, 4, 60, 30, 46, 53], [343, 663, 664, 665]⟩,
  ⟨9, true, 67662778433, [61, 33, 22, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 33, 22, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨10, true, 8726286856, [33, 22, 8, 0, 1, 4, 60, 24, 46, 53], [138, 108, 667, 668]⟩,
  ⟨9, true, 67662778433, [61, 49, 22, 0, 1, 4, 24, 30, 53], []⟩,
  ⟨9, true, 67713908996, [63, 49, 22, 8, 0, 1, 4, 30, 53], []⟩,
  ⟨10, true, 17452569616, [49, 22, 8, 0, 1, 4, 60, 24, 30, 53], [670, 671]⟩,
  ⟨9, true, 67662778433, [61, 56, 22, 0, 1, 4, 24, 30, 46], []⟩,
  ⟨9, true, 67713908996, [63, 56, 22, 8, 0, 1, 4, 30, 46], []⟩,
  ⟨10, true, 34905135136, [56, 22, 8, 0, 1, 4, 60, 24, 30, 46], [673, 674]⟩,
  ⟨10, true, 67662778433, [61, 22, 2, 0, 1, 4, 24, 30, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 31, 22, 8, 1, 4, 53], []⟩,
  ⟨9, true, 17452569616, [49, 31, 22, 8, 1, 4, 60, 24, 53], [677]⟩,
  ⟨8, true, 67713908996, [63, 56, 31, 22, 8, 1, 4, 46], []⟩,
  ⟨9, true, 34905135136, [56, 31, 22, 8, 1, 4, 60, 24, 46], [679]⟩,
  ⟨9, true, 67713908996, [63, 31, 22, 2, 8, 1, 4, 46, 53], []⟩,
  ⟨10, true, 8726282815, [31, 22, 2, 8, 1, 4, 60, 24, 46, 53], [678, 680, 681]⟩,
  ⟨8, true, 67713908996, [63, 49, 32, 22, 8, 0, 4, 53], []⟩,
  ⟨9, true, 17452569616, [49, 32, 22, 8, 0, 4, 60, 24, 53], [683]⟩,
  ⟨8, true, 67713908996, [63, 56, 32, 22, 8, 0, 4, 46], []⟩,
  ⟨9, true, 34905135136, [56, 32, 22, 8, 0, 4, 60, 24, 46], [685]⟩,
  ⟨9, true, 67713908996, [63, 32, 22, 2, 8, 0, 4, 46, 53], []⟩,
  ⟨10, true, 8726286280, [32, 22, 2, 8, 0, 4, 60, 24, 46, 53], [684, 686, 687]⟩,
  ⟨8, true, 67662778433, [61, 49, 34, 22, 0, 1, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 49, 34, 22, 8, 0, 1, 53], []⟩,
  ⟨9, true, 17452569616, [49, 34, 22, 8, 0, 1, 60, 24, 53], [689, 690]⟩,
  ⟨8, true, 67662778433, [61, 56, 34, 22, 0, 1, 24, 46], []⟩,
  ⟨8, true, 67713908996, [63, 56, 34, 22, 8, 0, 1, 46], []⟩,
  ⟨9, true, 34905135136, [56, 34, 22, 8, 0, 1, 60, 24, 46], [692, 693]⟩,
  ⟨9, true, 67662778433, [61, 34, 22, 2, 0, 1, 24, 46, 53], []⟩,
  ⟨9, true, 67713908996, [63, 34, 22, 2, 8, 0, 1, 46, 53], []⟩,
  ⟨10, true, 8740700680, [34, 22, 2, 8, 0, 1, 60, 24, 46, 53], [108, 691, 694, 695, 696]⟩,
  ⟨10, true, 67713908996, [63, 22, 2, 8, 0, 1, 4, 30, 46, 53], []⟩,
  ⟨11, true, 3204980866, [22, 2, 8, 0, 1, 4, 60, 24, 30, 46, 53], [148, 662, 666, 669, 672, 675, 676, 682, 688, 697, 698]⟩,
  ⟨9, true, 67662778433, [61, 49, 36, 0, 1, 4, 16, 24, 53], []⟩,
  ⟨9, true, 67713908996, [63, 49, 36, 8, 0, 1, 4, 16, 53], []⟩,
  ⟨10, true, 17452569616, [49, 36, 8, 0, 1, 4, 60, 16, 24, 53], [700, 701]⟩,
  ⟨9, true, 67662778433, [61, 56, 36, 0, 1, 4, 16, 24, 46], []⟩,
  ⟨9, true, 67713908996, [63, 56, 36, 8, 0, 1, 4, 16, 46], []⟩,
  ⟨10, true, 34905135136, [56, 36, 8, 0, 1, 4, 60, 16, 24, 46], [703, 704]⟩,
  ⟨10, true, 67662778433, [61, 36, 2, 0, 1, 4, 16, 24, 46, 53], []⟩,
  ⟨10, true, 67713908996, [63, 36, 2, 8, 0, 1, 4, 16, 46, 53], []⟩,
  ⟨11, true, 9649029640, [36, 2, 8, 0, 1, 4, 60, 16, 24, 46, 53], [151, 662, 702, 705, 706, 707]⟩,
  ⟨11, true, 67713908996, [63, 2, 8, 0, 1, 4, 6, 16, 30, 46, 53], []⟩,
  ⟨9, true, 67662778433, [61, 49, 38, 0, 1, 4, 6, 24, 53], []⟩,
  ⟨8, true, 67713908996, [63, 55, 49, 38, 8, 0, 4, 6], []⟩,
  ⟨9, true, 34905133024, [55, 49, 38, 8, 0, 4, 6, 60, 24], [711]⟩,
  ⟨8, true, 67662778433, [61, 57, 49, 38, 0, 1, 6, 24], []⟩,
  ⟨8, true, 67713908996, [63, 57, 49, 38, 8, 0, 1, 6], []⟩,
  ⟨9, true, 34913257504, [57, 49, 38, 8, 0, 1, 6, 60, 24], [713, 714]⟩,
  ⟨9, true, 67713908996, [63, 49, 38, 8, 0, 1, 4, 6, 53], []⟩,
  ⟨10, true, 17452569616, [49, 38, 8, 0, 1, 4, 6, 60, 24, 53], [122, 710, 712, 715, 716]⟩,
  ⟨9, true, 67662778433, [61, 56, 38, 0, 1, 4, 6, 24, 46], []⟩,
  ⟨9, true, 67713908996, [63, 56, 38, 8, 0, 1, 4, 6, 46], []⟩,
  ⟨10, true, 34905135136, [56, 38, 8, 0, 1, 4, 6, 60, 24, 46], [125, 718, 719]⟩,
  ⟨10, true, 67662778433, [61, 38, 2, 0, 1, 4, 6, 24, 46, 53], []⟩,
  ⟨8, true, 67713908996, [63, 56, 47, 38, 8, 1, 4, 6], []⟩,
  ⟨9, true, 34905135136, [56, 47, 38, 8, 1, 4, 6, 60, 24], [722]⟩,
  ⟨8, true, 67713908996, [63, 55, 47, 38, 2, 8, 4, 6], []⟩,
  ⟨9, true, 34905133024, [55, 47, 38, 2, 8, 4, 6, 60, 24], [724]⟩,
  ⟨9, true, 67713908996, [63, 47, 38, 2, 8, 1, 4, 6, 53], []⟩,
  ⟨10, true, 17452565567, [47, 38, 2, 8, 1, 4, 6, 60, 24, 53], [723, 725, 726]⟩,
  ⟨9, true, 67713908996, [63, 55, 38, 2, 8, 0, 4, 6, 46], []⟩,
  ⟨10, true, 34905133024, [55, 38, 2, 8, 0, 4, 6, 60, 24, 46], [728]⟩,
  ⟨8, true, 67662778433, [61, 56, 50, 38, 0, 1, 6, 24], []⟩,
  ⟨8, true, 67713908996, [63, 56, 50, 38, 8, 0, 1, 6], []⟩,
  ⟨9, true, 34905135136, [56, 50, 38, 8, 0, 1, 6, 60, 24], [730, 731]⟩,
  ⟨9, true, 67662778433, [61, 50, 38, 2, 0, 1, 6, 24, 53], []⟩,
  ⟨9, true, 67713908996, [63, 50, 38, 2, 8, 0, 1, 6, 53], []⟩,
  ⟨10, true, 17464886288, [50, 38, 2, 8, 0, 1, 6, 60, 24, 53], [122, 732, 733, 734]⟩,
  ⟨9, true, 67662778433, [61, 57, 38, 2, 0, 1, 6, 24, 46], []⟩,
  ⟨9, true, 67713908996, [63, 57, 38, 2, 8, 0, 1, 6, 46], []⟩,
  ⟨10, true, 34913257504, [57, 38, 2, 8, 0, 1, 6, 60, 24, 46], [125, 736, 737]⟩,
  ⟨10, true, 67713908996, [63, 38, 2, 8, 0, 1, 4, 6, 46, 53], []⟩,
  ⟨11, true, 10907853450, [38, 2, 8, 0, 1, 4, 6, 60, 24, 46, 53], [286, 438, 501, 569, 662, 717, 720, 721, 727, 729, 735, 738, 739]⟩,
  ⟨12, true, 4096, [2, 8, 0, 1, 4, 6, 60, 16, 24, 30, 46, 53], [135, 271, 321, 351, 366, 374, 377, 402, 427, 428, 475, 485, 491, 538, 548, 550, 625, 644, 650, 653, 699, 708, 709, 740]⟩
]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_0 : checkBlock data93 0 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_1 : checkBlock data93 1 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_2 : checkBlock data93 2 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_3 : checkBlock data93 3 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_4 : checkBlock data93 4 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_5 : checkBlock data93 5 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_6 : checkBlock data93 6 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_7 : checkBlock data93 7 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_8 : checkBlock data93 8 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_9 : checkBlock data93 9 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_10 : checkBlock data93 10 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_11 : checkBlock data93 11 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_12 : checkBlock data93 12 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_13 : checkBlock data93 13 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_14 : checkBlock data93 14 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_15 : checkBlock data93 15 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_16 : checkBlock data93 16 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_17 : checkBlock data93 17 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_18 : checkBlock data93 18 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_19 : checkBlock data93 19 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_20 : checkBlock data93 20 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_21 : checkBlock data93 21 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_22 : checkBlock data93 22 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_23 : checkBlock data93 23 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_24 : checkBlock data93 24 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_25 : checkBlock data93 25 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_26 : checkBlock data93 26 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_27 : checkBlock data93 27 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_28 : checkBlock data93 28 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_29 : checkBlock data93 29 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_30 : checkBlock data93 30 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_31 : checkBlock data93 31 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_32 : checkBlock data93 32 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_33 : checkBlock data93 33 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_34 : checkBlock data93 34 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_35 : checkBlock data93 35 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_36 : checkBlock data93 36 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_37 : checkBlock data93 37 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_38 : checkBlock data93 38 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_39 : checkBlock data93 39 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_40 : checkBlock data93 40 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_41 : checkBlock data93 41 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_42 : checkBlock data93 42 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_43 : checkBlock data93 43 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_44 : checkBlock data93 44 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_45 : checkBlock data93 45 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_46 : checkBlock data93 46 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_47 : checkBlock data93 47 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_48 : checkBlock data93 48 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_49 : checkBlock data93 49 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_50 : checkBlock data93 50 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_51 : checkBlock data93 51 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_52 : checkBlock data93 52 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_53 : checkBlock data93 53 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_54 : checkBlock data93 54 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_55 : checkBlock data93 55 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_56 : checkBlock data93 56 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_57 : checkBlock data93 57 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_58 : checkBlock data93 58 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_59 : checkBlock data93 59 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_60 : checkBlock data93 60 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block93_61 : checkBlock data93 61 = true := by
  decide +kernel

private theorem checked93 : ∀ i < data93.size, checkRow data93 (rowAt data93 i) = true := by
  apply fromBlocks (n := 62) (by decide +kernel)
  change (checkBlock data93 0 && (checkBlock data93 1 && (checkBlock data93 2 && (checkBlock data93 3 && (checkBlock data93 4 && (checkBlock data93 5 && (checkBlock data93 6 && (checkBlock data93 7 && (checkBlock data93 8 && (checkBlock data93 9 && (checkBlock data93 10 && (checkBlock data93 11 && (checkBlock data93 12 && (checkBlock data93 13 && (checkBlock data93 14 && (checkBlock data93 15 && (checkBlock data93 16 && (checkBlock data93 17 && (checkBlock data93 18 && (checkBlock data93 19 && (checkBlock data93 20 && (checkBlock data93 21 && (checkBlock data93 22 && (checkBlock data93 23 && (checkBlock data93 24 && (checkBlock data93 25 && (checkBlock data93 26 && (checkBlock data93 27 && (checkBlock data93 28 && (checkBlock data93 29 && (checkBlock data93 30 && (checkBlock data93 31 && (checkBlock data93 32 && (checkBlock data93 33 && (checkBlock data93 34 && (checkBlock data93 35 && (checkBlock data93 36 && (checkBlock data93 37 && (checkBlock data93 38 && (checkBlock data93 39 && (checkBlock data93 40 && (checkBlock data93 41 && (checkBlock data93 42 && (checkBlock data93 43 && (checkBlock data93 44 && (checkBlock data93 45 && (checkBlock data93 46 && (checkBlock data93 47 && (checkBlock data93 48 && (checkBlock data93 49 && (checkBlock data93 50 && (checkBlock data93 51 && (checkBlock data93 52 && (checkBlock data93 53 && (checkBlock data93 54 && (checkBlock data93 55 && (checkBlock data93 56 && (checkBlock data93 57 && (checkBlock data93 58 && (checkBlock data93 59 && (checkBlock data93 60 && (checkBlock data93 61 && true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  simp only [block93_0, block93_1, block93_2, block93_3, block93_4, block93_5, block93_6, block93_7, block93_8, block93_9, block93_10, block93_11, block93_12, block93_13, block93_14, block93_15, block93_16, block93_17, block93_18, block93_19, block93_20, block93_21, block93_22, block93_23, block93_24, block93_25, block93_26, block93_27, block93_28, block93_29, block93_30, block93_31, block93_32, block93_33, block93_34, block93_35, block93_36, block93_37, block93_38, block93_39, block93_40, block93_41, block93_42, block93_43, block93_44, block93_45, block93_46, block93_47, block93_48, block93_49, block93_50, block93_51, block93_52, block93_53, block93_54, block93_55, block93_56, block93_57, block93_58, block93_59, block93_60, block93_61, Bool.true_and]

def state93 : StB :=
  ⟨true, 4096, 0, [4096, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040].map (mkW rootPairs [])⟩

theorem branch93 :
∀ zs : List Nat, zs.length ≤ 12 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
    (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
    5551942363 true 4096 zs ([4096, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by
  have hb : (rowAt data93 741).fuel = 12 := by decide +kernel
  have hs : (rowAt data93 741).state = state93 := by decide +kernel
  have hh := all_refuted checked93 741 (by decide +kernel)
  rw [hb, hs] at hh
  have wf : ∀ w ∈ state93.ws, WWF board rootPairs [] w := by
    intro w hw
    exact checkW_WWF (List.all_eq_true.mp
      (show state93.ws.all (checkW board rootPairs []) = true from by decide +kernel) w hw)
  have hinput : (state93.ws.map W.tt).toFinset = ([4096, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by
    decide +kernel
  intro zs hk
  rw [← hinput]
  exact hh (by decide +kernel) wf (by simp [LaneInvNB, state93]) zs hk


def data98 : Array Encoded := #[
  ⟨6, true, 67816170122, [65, 25, 15, 13, 1, 46, 53], []⟩,
  ⟨7, true, 67679821954, [62, 25, 15, 13, 1, 30, 46, 53], [0]⟩,
  ⟨7, true, 67782083080, [64, 25, 15, 13, 1, 16, 46, 53], [0]⟩,
  ⟨7, true, 67918431248, [66, 25, 15, 13, 1, 16, 30, 53], []⟩,
  ⟨6, true, 67918431248, [66, 38, 25, 15, 13, 1, 53], []⟩,
  ⟨7, true, 10907853450, [38, 25, 15, 13, 1, 60, 46, 53], [0, 4]⟩,
  ⟨8, true, 4363141439, [25, 15, 13, 1, 60, 16, 30, 46, 53], [1, 2, 3, 5]⟩,
  ⟨8, true, 34905131071, [54, 15, 13, 1, 60, 16, 24, 30, 46], []⟩,
  ⟨6, true, 67816170122, [65, 26, 15, 13, 0, 46, 53], []⟩,
  ⟨7, true, 67679821954, [62, 26, 15, 13, 0, 30, 46, 53], [8]⟩,
  ⟨7, true, 67782083080, [64, 26, 15, 13, 0, 16, 46, 53], [8]⟩,
  ⟨7, true, 68191127584, [67, 26, 15, 13, 0, 16, 30, 46], []⟩,
  ⟨6, true, 68191127584, [67, 38, 26, 15, 13, 0, 46], []⟩,
  ⟨7, true, 10907853450, [38, 26, 15, 13, 0, 60, 46, 53], [8, 12]⟩,
  ⟨8, true, 4363145156, [26, 15, 13, 0, 60, 16, 30, 46, 53], [9, 10, 11, 13]⟩,
  ⟨7, true, 34905131071, [54, 48, 15, 13, 60, 16, 24, 30], []⟩,
  ⟨8, true, 17452568528, [48, 15, 13, 0, 60, 16, 24, 30, 53], [15]⟩,
  ⟨7, true, 67816170122, [65, 15, 13, 0, 1, 24, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 15, 13, 0, 1, 24, 30, 46, 53], [17]⟩,
  ⟨8, true, 67782083080, [64, 15, 13, 0, 1, 16, 24, 46, 53], [17]⟩,
  ⟨8, true, 67918431248, [66, 15, 13, 0, 1, 16, 24, 30, 53], []⟩,
  ⟨8, true, 68191127584, [67, 15, 13, 0, 1, 16, 24, 30, 46], []⟩,
  ⟨7, true, 34905131071, [54, 38, 15, 13, 1, 60, 24, 46], []⟩,
  ⟨6, true, 34905131071, [54, 48, 38, 15, 13, 60, 24], []⟩,
  ⟨7, true, 17452568528, [48, 38, 15, 13, 0, 60, 24, 53], [23]⟩,
  ⟨7, true, 67918431248, [66, 38, 15, 13, 0, 1, 24, 53], []⟩,
  ⟨7, true, 68191127584, [67, 38, 15, 13, 0, 1, 24, 46], []⟩,
  ⟨8, true, 10907853450, [38, 15, 13, 0, 1, 60, 24, 46, 53], [17, 22, 24, 25, 26]⟩,
  ⟨9, true, 2131226689, [15, 13, 0, 1, 60, 16, 24, 30, 46, 53], [6, 7, 14, 16, 18, 19, 20, 21, 27]⟩,
  ⟨7, true, 67816170122, [65, 25, 14, 13, 3, 1, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 25, 14, 13, 3, 1, 30, 46, 53], [29]⟩,
  ⟨8, true, 67782083080, [64, 25, 14, 13, 3, 1, 16, 46, 53], [29]⟩,
  ⟨8, true, 67918431248, [66, 25, 14, 13, 3, 1, 16, 30, 53], []⟩,
  ⟨7, true, 67918431248, [66, 38, 25, 14, 13, 3, 1, 53], []⟩,
  ⟨8, true, 10907853450, [38, 25, 14, 13, 3, 1, 60, 46, 53], [29, 33]⟩,
  ⟨9, true, 4363141439, [25, 14, 13, 3, 1, 60, 16, 30, 46, 53], [30, 31, 32, 34]⟩,
  ⟨9, true, 34905131071, [54, 14, 13, 3, 1, 60, 16, 24, 30, 46], []⟩,
  ⟨7, true, 67816170122, [65, 26, 14, 13, 3, 0, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 26, 14, 13, 3, 0, 30, 46, 53], [37]⟩,
  ⟨8, true, 67782083080, [64, 26, 14, 13, 3, 0, 16, 46, 53], [37]⟩,
  ⟨8, true, 68191127584, [67, 26, 14, 13, 3, 0, 16, 30, 46], []⟩,
  ⟨7, true, 68191127584, [67, 38, 26, 14, 13, 3, 0, 46], []⟩,
  ⟨8, true, 10907853450, [38, 26, 14, 13, 3, 0, 60, 46, 53], [37, 41]⟩,
  ⟨9, true, 4363145156, [26, 14, 13, 3, 0, 60, 16, 30, 46, 53], [38, 39, 40, 42]⟩,
  ⟨8, true, 34905131071, [54, 48, 14, 13, 3, 60, 16, 24, 30], []⟩,
  ⟨9, true, 17452568528, [48, 14, 13, 3, 0, 60, 16, 24, 30, 53], [44]⟩,
  ⟨8, true, 67816170122, [65, 14, 13, 3, 0, 1, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 14, 13, 3, 0, 1, 24, 30, 46, 53], [46]⟩,
  ⟨9, true, 67782083080, [64, 14, 13, 3, 0, 1, 16, 24, 46, 53], [46]⟩,
  ⟨9, true, 67918431248, [66, 14, 13, 3, 0, 1, 16, 24, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 14, 13, 3, 0, 1, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 38, 14, 13, 3, 1, 60, 24, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 14, 13, 3, 60, 24], []⟩,
  ⟨8, true, 17452568528, [48, 38, 14, 13, 3, 0, 60, 24, 53], [52]⟩,
  ⟨8, true, 67918431248, [66, 38, 14, 13, 3, 0, 1, 24, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 14, 13, 3, 0, 1, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 14, 13, 3, 0, 1, 60, 24, 46, 53], [46, 51, 53, 54, 55]⟩,
  ⟨10, true, 2130972737, [14, 13, 3, 0, 1, 60, 16, 24, 30, 46, 53], [28, 35, 36, 43, 45, 47, 48, 49, 50, 56]⟩,
  ⟨8, true, 67816170122, [65, 25, 13, 3, 8, 1, 6, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 25, 13, 3, 8, 1, 6, 30, 46, 53], [58]⟩,
  ⟨9, true, 67782083080, [64, 25, 13, 3, 8, 1, 6, 16, 46, 53], [58]⟩,
  ⟨9, true, 67918431248, [66, 25, 13, 3, 8, 1, 6, 16, 30, 53], []⟩,
  ⟨8, true, 67918431248, [66, 38, 25, 13, 3, 8, 1, 6, 53], []⟩,
  ⟨9, true, 10907853450, [38, 25, 13, 3, 8, 1, 6, 60, 46, 53], [58, 62]⟩,
  ⟨10, true, 4363141439, [25, 13, 3, 8, 1, 6, 60, 16, 30, 46, 53], [59, 60, 61, 63]⟩,
  ⟨10, true, 34905131071, [54, 13, 3, 8, 1, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 67816170122, [65, 26, 13, 3, 8, 0, 6, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 26, 13, 3, 8, 0, 6, 30, 46, 53], [66]⟩,
  ⟨9, true, 67782083080, [64, 26, 13, 3, 8, 0, 6, 16, 46, 53], [66]⟩,
  ⟨9, true, 68191127584, [67, 26, 13, 3, 8, 0, 6, 16, 30, 46], []⟩,
  ⟨8, true, 68191127584, [67, 38, 26, 13, 3, 8, 0, 6, 46], []⟩,
  ⟨9, true, 10907853450, [38, 26, 13, 3, 8, 0, 6, 60, 46, 53], [66, 70]⟩,
  ⟨10, true, 4363145156, [26, 13, 3, 8, 0, 6, 60, 16, 30, 46, 53], [67, 68, 69, 71]⟩,
  ⟨9, true, 34905131071, [54, 48, 13, 3, 8, 6, 60, 16, 24, 30], []⟩,
  ⟨10, true, 17452568528, [48, 13, 3, 8, 0, 6, 60, 16, 24, 30, 53], [73]⟩,
  ⟨9, true, 34905131071, [54, 29, 13, 3, 8, 1, 60, 16, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 29, 13, 3, 8, 60, 16, 30], []⟩,
  ⟨9, true, 17452568528, [48, 29, 13, 3, 8, 0, 60, 16, 30, 53], [76]⟩,
  ⟨8, true, 67816170122, [65, 29, 13, 3, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 29, 13, 3, 8, 0, 1, 30, 46, 53], [78]⟩,
  ⟨9, true, 67782083080, [64, 29, 13, 3, 8, 0, 1, 16, 46, 53], [78]⟩,
  ⟨8, true, 34905131071, [54, 38, 29, 13, 3, 8, 1, 60, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 29, 13, 3, 8, 60], []⟩,
  ⟨8, true, 17452568528, [48, 38, 29, 13, 3, 8, 0, 60, 53], [82]⟩,
  ⟨9, true, 10907853450, [38, 29, 13, 3, 8, 0, 1, 60, 46, 53], [78, 81, 83]⟩,
  ⟨10, true, 5352997124, [29, 13, 3, 8, 0, 1, 60, 16, 30, 46, 53], [75, 77, 79, 80, 84]⟩,
  ⟨9, true, 67816170122, [65, 13, 3, 8, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 13, 3, 8, 0, 1, 6, 24, 30, 46, 53], [86]⟩,
  ⟨10, true, 67782083080, [64, 13, 3, 8, 0, 1, 6, 16, 24, 46, 53], [86]⟩,
  ⟨10, true, 67918431248, [66, 13, 3, 8, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨10, true, 68191127584, [67, 13, 3, 8, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨9, true, 34905131071, [54, 38, 13, 3, 8, 1, 6, 60, 24, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 38, 13, 3, 8, 6, 60, 24], []⟩,
  ⟨9, true, 17452568528, [48, 38, 13, 3, 8, 0, 6, 60, 24, 53], [92]⟩,
  ⟨9, true, 67918431248, [66, 38, 13, 3, 8, 0, 1, 6, 24, 53], []⟩,
  ⟨9, true, 68191127584, [67, 38, 13, 3, 8, 0, 1, 6, 24, 46], []⟩,
  ⟨10, true, 10907853450, [38, 13, 3, 8, 0, 1, 6, 60, 24, 46, 53], [86, 91, 93, 94, 95]⟩,
  ⟨11, true, 1107292225, [13, 3, 8, 0, 1, 6, 60, 16, 24, 30, 46, 53], [57, 64, 65, 72, 74, 85, 87, 88, 89, 90, 96]⟩,
  ⟨8, true, 67816170122, [65, 25, 15, 3, 8, 1, 4, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 25, 15, 3, 8, 1, 4, 30, 46, 53], [98]⟩,
  ⟨9, true, 67782083080, [64, 25, 15, 3, 8, 1, 4, 16, 46, 53], [98]⟩,
  ⟨9, true, 67918431248, [66, 25, 15, 3, 8, 1, 4, 16, 30, 53], []⟩,
  ⟨8, true, 67918431248, [66, 38, 25, 15, 3, 8, 1, 4, 53], []⟩,
  ⟨9, true, 10907853450, [38, 25, 15, 3, 8, 1, 4, 60, 46, 53], [98, 102]⟩,
  ⟨10, true, 4363141439, [25, 15, 3, 8, 1, 4, 60, 16, 30, 46, 53], [99, 100, 101, 103]⟩,
  ⟨10, true, 34905131071, [54, 15, 3, 8, 1, 4, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 67816170122, [65, 26, 15, 3, 8, 0, 4, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 26, 15, 3, 8, 0, 4, 30, 46, 53], [106]⟩,
  ⟨9, true, 67782083080, [64, 26, 15, 3, 8, 0, 4, 16, 46, 53], [106]⟩,
  ⟨9, true, 68191127584, [67, 26, 15, 3, 8, 0, 4, 16, 30, 46], []⟩,
  ⟨8, true, 68191127584, [67, 38, 26, 15, 3, 8, 0, 4, 46], []⟩,
  ⟨9, true, 10907853450, [38, 26, 15, 3, 8, 0, 4, 60, 46, 53], [106, 110]⟩,
  ⟨10, true, 4363145156, [26, 15, 3, 8, 0, 4, 60, 16, 30, 46, 53], [107, 108, 109, 111]⟩,
  ⟨9, true, 34905131071, [54, 48, 15, 3, 8, 4, 60, 16, 24, 30], []⟩,
  ⟨10, true, 17452568528, [48, 15, 3, 8, 0, 4, 60, 16, 24, 30, 53], [113]⟩,
  ⟨8, true, 67816170122, [65, 28, 15, 3, 8, 0, 1, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 28, 15, 3, 8, 0, 1, 30, 46, 53], [115]⟩,
  ⟨9, true, 67782083080, [64, 28, 15, 3, 8, 0, 1, 16, 46, 53], [115]⟩,
  ⟨9, true, 67918431248, [66, 28, 15, 3, 8, 0, 1, 16, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 28, 15, 3, 8, 0, 1, 16, 30, 46], []⟩,
  ⟨8, true, 67918431248, [66, 38, 28, 15, 3, 8, 0, 1, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 28, 15, 3, 8, 0, 1, 46], []⟩,
  ⟨9, true, 10907853450, [38, 28, 15, 3, 8, 0, 1, 60, 46, 53], [115, 120, 121]⟩,
  ⟨10, true, 4378607876, [28, 15, 3, 8, 0, 1, 60, 16, 30, 46, 53], [116, 117, 118, 119, 122]⟩,
  ⟨9, true, 67816170122, [65, 15, 3, 8, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 15, 3, 8, 0, 1, 4, 24, 30, 46, 53], [124]⟩,
  ⟨10, true, 67782083080, [64, 15, 3, 8, 0, 1, 4, 16, 24, 46, 53], [124]⟩,
  ⟨10, true, 67918431248, [66, 15, 3, 8, 0, 1, 4, 16, 24, 30, 53], []⟩,
  ⟨10, true, 68191127584, [67, 15, 3, 8, 0, 1, 4, 16, 24, 30, 46], []⟩,
  ⟨9, true, 34905131071, [54, 38, 15, 3, 8, 1, 4, 60, 24, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 38, 15, 3, 8, 4, 60, 24], []⟩,
  ⟨9, true, 17452568528, [48, 38, 15, 3, 8, 0, 4, 60, 24, 53], [130]⟩,
  ⟨9, true, 67918431248, [66, 38, 15, 3, 8, 0, 1, 4, 24, 53], []⟩,
  ⟨9, true, 68191127584, [67, 38, 15, 3, 8, 0, 1, 4, 24, 46], []⟩,
  ⟨10, true, 10907853450, [38, 15, 3, 8, 0, 1, 4, 60, 24, 46, 53], [124, 129, 131, 132, 133]⟩,
  ⟨11, true, 2131226689, [15, 3, 8, 0, 1, 4, 60, 16, 24, 30, 46, 53], [104, 105, 112, 114, 123, 125, 126, 127, 128, 134]⟩,
  ⟨9, true, 34905131071, [54, 13, 3, 1, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 13, 3, 6, 60, 16, 24, 30], []⟩,
  ⟨9, true, 17452568528, [48, 13, 3, 0, 6, 60, 16, 24, 30, 53], [137]⟩,
  ⟨8, true, 34905131071, [54, 29, 13, 3, 1, 60, 16, 30, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 29, 13, 3, 60, 16, 30], []⟩,
  ⟨8, true, 17452568528, [48, 29, 13, 3, 0, 60, 16, 30, 53], [140]⟩,
  ⟨7, true, 67816170122, [65, 29, 13, 3, 0, 1, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 29, 13, 3, 0, 1, 30, 46, 53], [142]⟩,
  ⟨8, true, 67782083080, [64, 29, 13, 3, 0, 1, 16, 46, 53], [142]⟩,
  ⟨7, true, 34905131071, [54, 38, 29, 13, 3, 1, 60, 46], []⟩,
  ⟨6, true, 34905131071, [54, 48, 38, 29, 13, 3, 60], []⟩,
  ⟨7, true, 17452568528, [48, 38, 29, 13, 3, 0, 60, 53], [146]⟩,
  ⟨8, true, 10907853450, [38, 29, 13, 3, 0, 1, 60, 46, 53], [142, 145, 147]⟩,
  ⟨9, true, 5352997124, [29, 13, 3, 0, 1, 60, 16, 30, 46, 53], [139, 141, 143, 144, 148]⟩,
  ⟨8, true, 67816170122, [65, 13, 3, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 13, 3, 0, 1, 6, 24, 30, 46, 53], [150]⟩,
  ⟨9, true, 67782083080, [64, 13, 3, 0, 1, 6, 16, 24, 46, 53], [150]⟩,
  ⟨9, true, 67918431248, [66, 13, 3, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 13, 3, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 38, 13, 3, 1, 6, 60, 24, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 13, 3, 6, 60, 24], []⟩,
  ⟨8, true, 17452568528, [48, 38, 13, 3, 0, 6, 60, 24, 53], [156]⟩,
  ⟨8, true, 67918431248, [66, 38, 13, 3, 0, 1, 6, 24, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 13, 3, 0, 1, 6, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 13, 3, 0, 1, 6, 60, 24, 46, 53], [150, 155, 157, 158, 159]⟩,
  ⟨10, true, 1107292225, [13, 3, 0, 1, 6, 60, 16, 24, 30, 46, 53], [136, 138, 149, 151, 152, 153, 154, 160]⟩,
  ⟨7, true, 67816170122, [65, 25, 13, 11, 1, 6, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 25, 13, 11, 1, 6, 30, 46, 53], [162]⟩,
  ⟨8, true, 67782083080, [64, 25, 13, 11, 1, 6, 16, 46, 53], [162]⟩,
  ⟨8, true, 67918431248, [66, 25, 13, 11, 1, 6, 16, 30, 53], []⟩,
  ⟨7, true, 67918431248, [66, 38, 25, 13, 11, 1, 6, 53], []⟩,
  ⟨8, true, 10907853450, [38, 25, 13, 11, 1, 6, 60, 46, 53], [162, 166]⟩,
  ⟨9, true, 4363141439, [25, 13, 11, 1, 6, 60, 16, 30, 46, 53], [163, 164, 165, 167]⟩,
  ⟨9, true, 34905131071, [54, 13, 11, 1, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨7, true, 67816170122, [65, 26, 13, 11, 0, 6, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 26, 13, 11, 0, 6, 30, 46, 53], [170]⟩,
  ⟨8, true, 67782083080, [64, 26, 13, 11, 0, 6, 16, 46, 53], [170]⟩,
  ⟨8, true, 68191127584, [67, 26, 13, 11, 0, 6, 16, 30, 46], []⟩,
  ⟨7, true, 68191127584, [67, 38, 26, 13, 11, 0, 6, 46], []⟩,
  ⟨8, true, 10907853450, [38, 26, 13, 11, 0, 6, 60, 46, 53], [170, 174]⟩,
  ⟨9, true, 4363145156, [26, 13, 11, 0, 6, 60, 16, 30, 46, 53], [171, 172, 173, 175]⟩,
  ⟨8, true, 34905131071, [54, 48, 13, 11, 6, 60, 16, 24, 30], []⟩,
  ⟨9, true, 17452568528, [48, 13, 11, 0, 6, 60, 16, 24, 30, 53], [177]⟩,
  ⟨8, true, 67816170122, [65, 13, 11, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 13, 11, 0, 1, 6, 24, 30, 46, 53], [179]⟩,
  ⟨9, true, 67782083080, [64, 13, 11, 0, 1, 6, 16, 24, 46, 53], [179]⟩,
  ⟨9, true, 67918431248, [66, 13, 11, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 13, 11, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 38, 13, 11, 1, 6, 60, 24, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 13, 11, 6, 60, 24], []⟩,
  ⟨8, true, 17452568528, [48, 38, 13, 11, 0, 6, 60, 24, 53], [185]⟩,
  ⟨8, true, 67918431248, [66, 38, 13, 11, 0, 1, 6, 24, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 13, 11, 0, 1, 6, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 13, 11, 0, 1, 6, 60, 24, 46, 53], [179, 184, 186, 187, 188]⟩,
  ⟨10, true, 1107292225, [13, 11, 0, 1, 6, 60, 16, 24, 30, 46, 53], [28, 168, 169, 176, 178, 180, 181, 182, 183, 189]⟩,
  ⟨7, true, 67816170122, [65, 25, 15, 12, 3, 1, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 25, 15, 12, 3, 1, 30, 46, 53], [191]⟩,
  ⟨8, true, 67782083080, [64, 25, 15, 12, 3, 1, 16, 46, 53], [191]⟩,
  ⟨8, true, 67918431248, [66, 25, 15, 12, 3, 1, 16, 30, 53], []⟩,
  ⟨7, true, 67918431248, [66, 38, 25, 15, 12, 3, 1, 53], []⟩,
  ⟨8, true, 10907853450, [38, 25, 15, 12, 3, 1, 60, 46, 53], [191, 195]⟩,
  ⟨9, true, 4363141439, [25, 15, 12, 3, 1, 60, 16, 30, 46, 53], [192, 193, 194, 196]⟩,
  ⟨9, true, 34905131071, [54, 15, 12, 3, 1, 60, 16, 24, 30, 46], []⟩,
  ⟨7, true, 67816170122, [65, 26, 15, 12, 3, 0, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 26, 15, 12, 3, 0, 30, 46, 53], [199]⟩,
  ⟨8, true, 67782083080, [64, 26, 15, 12, 3, 0, 16, 46, 53], [199]⟩,
  ⟨8, true, 68191127584, [67, 26, 15, 12, 3, 0, 16, 30, 46], []⟩,
  ⟨7, true, 68191127584, [67, 38, 26, 15, 12, 3, 0, 46], []⟩,
  ⟨8, true, 10907853450, [38, 26, 15, 12, 3, 0, 60, 46, 53], [199, 203]⟩,
  ⟨9, true, 4363145156, [26, 15, 12, 3, 0, 60, 16, 30, 46, 53], [200, 201, 202, 204]⟩,
  ⟨8, true, 34905131071, [54, 48, 15, 12, 3, 60, 16, 24, 30], []⟩,
  ⟨9, true, 17452568528, [48, 15, 12, 3, 0, 60, 16, 24, 30, 53], [206]⟩,
  ⟨8, true, 67816170122, [65, 15, 12, 3, 0, 1, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 15, 12, 3, 0, 1, 24, 30, 46, 53], [208]⟩,
  ⟨9, true, 67782083080, [64, 15, 12, 3, 0, 1, 16, 24, 46, 53], [208]⟩,
  ⟨9, true, 67918431248, [66, 15, 12, 3, 0, 1, 16, 24, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 15, 12, 3, 0, 1, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 38, 15, 12, 3, 1, 60, 24, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 15, 12, 3, 60, 24], []⟩,
  ⟨8, true, 17452568528, [48, 38, 15, 12, 3, 0, 60, 24, 53], [214]⟩,
  ⟨8, true, 67918431248, [66, 38, 15, 12, 3, 0, 1, 24, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 15, 12, 3, 0, 1, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 15, 12, 3, 0, 1, 60, 24, 46, 53], [208, 213, 215, 216, 217]⟩,
  ⟨10, true, 2131226689, [15, 12, 3, 0, 1, 60, 16, 24, 30, 46, 53], [197, 198, 205, 207, 209, 210, 211, 212, 218]⟩,
  ⟨8, true, 67816170122, [65, 25, 12, 11, 3, 1, 6, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 25, 12, 11, 3, 1, 6, 30, 46, 53], [220]⟩,
  ⟨9, true, 67782083080, [64, 25, 12, 11, 3, 1, 6, 16, 46, 53], [220]⟩,
  ⟨9, true, 67918431248, [66, 25, 12, 11, 3, 1, 6, 16, 30, 53], []⟩,
  ⟨8, true, 67918431248, [66, 38, 25, 12, 11, 3, 1, 6, 53], []⟩,
  ⟨9, true, 10907853450, [38, 25, 12, 11, 3, 1, 6, 60, 46, 53], [220, 224]⟩,
  ⟨10, true, 4363141439, [25, 12, 11, 3, 1, 6, 60, 16, 30, 46, 53], [221, 222, 223, 225]⟩,
  ⟨10, true, 34905131071, [54, 12, 11, 3, 1, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 67816170122, [65, 26, 12, 11, 3, 0, 6, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 26, 12, 11, 3, 0, 6, 30, 46, 53], [228]⟩,
  ⟨9, true, 67782083080, [64, 26, 12, 11, 3, 0, 6, 16, 46, 53], [228]⟩,
  ⟨9, true, 68191127584, [67, 26, 12, 11, 3, 0, 6, 16, 30, 46], []⟩,
  ⟨8, true, 68191127584, [67, 38, 26, 12, 11, 3, 0, 6, 46], []⟩,
  ⟨9, true, 10907853450, [38, 26, 12, 11, 3, 0, 6, 60, 46, 53], [228, 232]⟩,
  ⟨10, true, 4363145156, [26, 12, 11, 3, 0, 6, 60, 16, 30, 46, 53], [229, 230, 231, 233]⟩,
  ⟨9, true, 34905131071, [54, 48, 12, 11, 3, 6, 60, 16, 24, 30], []⟩,
  ⟨10, true, 17452568528, [48, 12, 11, 3, 0, 6, 60, 16, 24, 30, 53], [235]⟩,
  ⟨9, true, 34905131071, [54, 29, 12, 11, 3, 1, 60, 16, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 29, 12, 11, 3, 60, 16, 30], []⟩,
  ⟨9, true, 17452568528, [48, 29, 12, 11, 3, 0, 60, 16, 30, 53], [238]⟩,
  ⟨8, true, 67816170122, [65, 29, 12, 11, 3, 0, 1, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 29, 12, 11, 3, 0, 1, 30, 46, 53], [240]⟩,
  ⟨9, true, 67782083080, [64, 29, 12, 11, 3, 0, 1, 16, 46, 53], [240]⟩,
  ⟨8, true, 34905131071, [54, 38, 29, 12, 11, 3, 1, 60, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 29, 12, 11, 3, 60], []⟩,
  ⟨8, true, 17452568528, [48, 38, 29, 12, 11, 3, 0, 60, 53], [244]⟩,
  ⟨9, true, 10907853450, [38, 29, 12, 11, 3, 0, 1, 60, 46, 53], [240, 243, 245]⟩,
  ⟨10, true, 5352997124, [29, 12, 11, 3, 0, 1, 60, 16, 30, 46, 53], [237, 239, 241, 242, 246]⟩,
  ⟨9, true, 67816170122, [65, 12, 11, 3, 0, 1, 6, 24, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 12, 11, 3, 0, 1, 6, 24, 30, 46, 53], [248]⟩,
  ⟨10, true, 67782083080, [64, 12, 11, 3, 0, 1, 6, 16, 24, 46, 53], [248]⟩,
  ⟨10, true, 67918431248, [66, 12, 11, 3, 0, 1, 6, 16, 24, 30, 53], []⟩,
  ⟨10, true, 68191127584, [67, 12, 11, 3, 0, 1, 6, 16, 24, 30, 46], []⟩,
  ⟨9, true, 34905131071, [54, 38, 12, 11, 3, 1, 6, 60, 24, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 38, 12, 11, 3, 6, 60, 24], []⟩,
  ⟨9, true, 17452568528, [48, 38, 12, 11, 3, 0, 6, 60, 24, 53], [254]⟩,
  ⟨9, true, 67918431248, [66, 38, 12, 11, 3, 0, 1, 6, 24, 53], []⟩,
  ⟨9, true, 68191127584, [67, 38, 12, 11, 3, 0, 1, 6, 24, 46], []⟩,
  ⟨10, true, 10907853450, [38, 12, 11, 3, 0, 1, 6, 60, 24, 46, 53], [248, 253, 255, 256, 257]⟩,
  ⟨11, true, 1107038273, [12, 11, 3, 0, 1, 6, 60, 16, 24, 30, 46, 53], [161, 190, 219, 226, 227, 234, 236, 247, 249, 250, 251, 252, 258]⟩,
  ⟨7, true, 67816170122, [65, 28, 15, 3, 0, 1, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 28, 15, 3, 0, 1, 30, 46, 53], [260]⟩,
  ⟨8, true, 67782083080, [64, 28, 15, 3, 0, 1, 16, 46, 53], [260]⟩,
  ⟨8, true, 10907853450, [38, 28, 15, 3, 0, 1, 60, 46, 53], [260]⟩,
  ⟨9, true, 4378607876, [28, 15, 3, 0, 1, 60, 16, 30, 46, 53], [261, 262, 263]⟩,
  ⟨8, true, 67816170122, [65, 15, 3, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 15, 3, 0, 1, 4, 24, 30, 46, 53], [265]⟩,
  ⟨9, true, 67782083080, [64, 15, 3, 0, 1, 4, 16, 24, 46, 53], [265]⟩,
  ⟨9, true, 10907853450, [38, 15, 3, 0, 1, 4, 60, 24, 46, 53], [265]⟩,
  ⟨10, true, 2131226689, [15, 3, 0, 1, 4, 60, 16, 24, 30, 46, 53], [264, 266, 267, 268]⟩,
  ⟨7, true, 67816170122, [65, 25, 15, 11, 1, 4, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 25, 15, 11, 1, 4, 30, 46, 53], [270]⟩,
  ⟨8, true, 67782083080, [64, 25, 15, 11, 1, 4, 16, 46, 53], [270]⟩,
  ⟨8, true, 67918431248, [66, 25, 15, 11, 1, 4, 16, 30, 53], []⟩,
  ⟨7, true, 67918431248, [66, 38, 25, 15, 11, 1, 4, 53], []⟩,
  ⟨8, true, 10907853450, [38, 25, 15, 11, 1, 4, 60, 46, 53], [270, 274]⟩,
  ⟨9, true, 4363141439, [25, 15, 11, 1, 4, 60, 16, 30, 46, 53], [271, 272, 273, 275]⟩,
  ⟨9, true, 34905131071, [54, 15, 11, 1, 4, 60, 16, 24, 30, 46], []⟩,
  ⟨7, true, 67816170122, [65, 26, 15, 11, 0, 4, 46, 53], []⟩,
  ⟨8, true, 67679821954, [62, 26, 15, 11, 0, 4, 30, 46, 53], [278]⟩,
  ⟨8, true, 67782083080, [64, 26, 15, 11, 0, 4, 16, 46, 53], [278]⟩,
  ⟨8, true, 68191127584, [67, 26, 15, 11, 0, 4, 16, 30, 46], []⟩,
  ⟨7, true, 68191127584, [67, 38, 26, 15, 11, 0, 4, 46], []⟩,
  ⟨8, true, 10907853450, [38, 26, 15, 11, 0, 4, 60, 46, 53], [278, 282]⟩,
  ⟨9, true, 4363145156, [26, 15, 11, 0, 4, 60, 16, 30, 46, 53], [279, 280, 281, 283]⟩,
  ⟨8, true, 34905131071, [54, 48, 15, 11, 4, 60, 16, 24, 30], []⟩,
  ⟨9, true, 17452568528, [48, 15, 11, 0, 4, 60, 16, 24, 30, 53], [285]⟩,
  ⟨8, true, 67816170122, [65, 15, 11, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 15, 11, 0, 1, 4, 24, 30, 46, 53], [287]⟩,
  ⟨9, true, 67782083080, [64, 15, 11, 0, 1, 4, 16, 24, 46, 53], [287]⟩,
  ⟨9, true, 67918431248, [66, 15, 11, 0, 1, 4, 16, 24, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 15, 11, 0, 1, 4, 16, 24, 30, 46], []⟩,
  ⟨8, true, 34905131071, [54, 38, 15, 11, 1, 4, 60, 24, 46], []⟩,
  ⟨7, true, 34905131071, [54, 48, 38, 15, 11, 4, 60, 24], []⟩,
  ⟨8, true, 17452568528, [48, 38, 15, 11, 0, 4, 60, 24, 53], [293]⟩,
  ⟨8, true, 67918431248, [66, 38, 15, 11, 0, 1, 4, 24, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 15, 11, 0, 1, 4, 24, 46], []⟩,
  ⟨9, true, 10907853450, [38, 15, 11, 0, 1, 4, 60, 24, 46, 53], [287, 292, 294, 295, 296]⟩,
  ⟨10, true, 2131226689, [15, 11, 0, 1, 4, 60, 16, 24, 30, 46, 53], [276, 277, 284, 286, 288, 289, 290, 291, 297]⟩,
  ⟨8, true, 67816170122, [65, 25, 14, 11, 3, 1, 4, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 25, 14, 11, 3, 1, 4, 30, 46, 53], [299]⟩,
  ⟨9, true, 67782083080, [64, 25, 14, 11, 3, 1, 4, 16, 46, 53], [299]⟩,
  ⟨9, true, 67918431248, [66, 25, 14, 11, 3, 1, 4, 16, 30, 53], []⟩,
  ⟨8, true, 67918431248, [66, 38, 25, 14, 11, 3, 1, 4, 53], []⟩,
  ⟨9, true, 10907853450, [38, 25, 14, 11, 3, 1, 4, 60, 46, 53], [299, 303]⟩,
  ⟨10, true, 4363141439, [25, 14, 11, 3, 1, 4, 60, 16, 30, 46, 53], [300, 301, 302, 304]⟩,
  ⟨10, true, 34905131071, [54, 14, 11, 3, 1, 4, 60, 16, 24, 30, 46], []⟩,
  ⟨8, true, 67816170122, [65, 26, 14, 11, 3, 0, 4, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 26, 14, 11, 3, 0, 4, 30, 46, 53], [307]⟩,
  ⟨9, true, 67782083080, [64, 26, 14, 11, 3, 0, 4, 16, 46, 53], [307]⟩,
  ⟨9, true, 68191127584, [67, 26, 14, 11, 3, 0, 4, 16, 30, 46], []⟩,
  ⟨8, true, 68191127584, [67, 38, 26, 14, 11, 3, 0, 4, 46], []⟩,
  ⟨9, true, 10907853450, [38, 26, 14, 11, 3, 0, 4, 60, 46, 53], [307, 311]⟩,
  ⟨10, true, 4363145156, [26, 14, 11, 3, 0, 4, 60, 16, 30, 46, 53], [308, 309, 310, 312]⟩,
  ⟨9, true, 34905131071, [54, 48, 14, 11, 3, 4, 60, 16, 24, 30], []⟩,
  ⟨10, true, 17452568528, [48, 14, 11, 3, 0, 4, 60, 16, 24, 30, 53], [314]⟩,
  ⟨8, true, 67816170122, [65, 28, 14, 11, 3, 0, 1, 46, 53], []⟩,
  ⟨9, true, 67679821954, [62, 28, 14, 11, 3, 0, 1, 30, 46, 53], [316]⟩,
  ⟨9, true, 67782083080, [64, 28, 14, 11, 3, 0, 1, 16, 46, 53], [316]⟩,
  ⟨9, true, 67918431248, [66, 28, 14, 11, 3, 0, 1, 16, 30, 53], []⟩,
  ⟨9, true, 68191127584, [67, 28, 14, 11, 3, 0, 1, 16, 30, 46], []⟩,
  ⟨8, true, 67918431248, [66, 38, 28, 14, 11, 3, 0, 1, 53], []⟩,
  ⟨8, true, 68191127584, [67, 38, 28, 14, 11, 3, 0, 1, 46], []⟩,
  ⟨9, true, 10907853450, [38, 28, 14, 11, 3, 0, 1, 60, 46, 53], [316, 321, 322]⟩,
  ⟨10, true, 4378607876, [28, 14, 11, 3, 0, 1, 60, 16, 30, 46, 53], [317, 318, 319, 320, 323]⟩,
  ⟨9, true, 67816170122, [65, 14, 11, 3, 0, 1, 4, 24, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 14, 11, 3, 0, 1, 4, 24, 30, 46, 53], [325]⟩,
  ⟨10, true, 67782083080, [64, 14, 11, 3, 0, 1, 4, 16, 24, 46, 53], [325]⟩,
  ⟨10, true, 67918431248, [66, 14, 11, 3, 0, 1, 4, 16, 24, 30, 53], []⟩,
  ⟨10, true, 68191127584, [67, 14, 11, 3, 0, 1, 4, 16, 24, 30, 46], []⟩,
  ⟨9, true, 34905131071, [54, 38, 14, 11, 3, 1, 4, 60, 24, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 38, 14, 11, 3, 4, 60, 24], []⟩,
  ⟨9, true, 17452568528, [48, 38, 14, 11, 3, 0, 4, 60, 24, 53], [331]⟩,
  ⟨9, true, 67918431248, [66, 38, 14, 11, 3, 0, 1, 4, 24, 53], []⟩,
  ⟨9, true, 68191127584, [67, 38, 14, 11, 3, 0, 1, 4, 24, 46], []⟩,
  ⟨10, true, 10907853450, [38, 14, 11, 3, 0, 1, 4, 60, 24, 46, 53], [325, 330, 332, 333, 334]⟩,
  ⟨11, true, 2130972737, [14, 11, 3, 0, 1, 4, 60, 16, 24, 30, 46, 53], [269, 298, 305, 306, 313, 315, 324, 326, 327, 328, 329, 335]⟩,
  ⟨9, true, 67918431248, [66, 59, 25, 11, 3, 8, 1, 4, 16, 30], []⟩,
  ⟨10, true, 35425224736, [59, 25, 11, 3, 8, 1, 4, 60, 16, 30, 46], [337]⟩,
  ⟨9, true, 67816170122, [65, 25, 11, 3, 8, 1, 4, 6, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 25, 11, 3, 8, 1, 4, 6, 30, 46, 53], [339]⟩,
  ⟨10, true, 67782083080, [64, 25, 11, 3, 8, 1, 4, 6, 16, 46, 53], [339]⟩,
  ⟨10, true, 67918431248, [66, 25, 11, 3, 8, 1, 4, 6, 16, 30, 53], []⟩,
  ⟨8, true, 67918431248, [66, 59, 38, 25, 11, 3, 8, 1, 4], []⟩,
  ⟨9, true, 35425224736, [59, 38, 25, 11, 3, 8, 1, 4, 60, 46], [343]⟩,
  ⟨9, true, 67918431248, [66, 38, 25, 11, 3, 8, 1, 4, 6, 53], []⟩,
  ⟨10, true, 10907853450, [38, 25, 11, 3, 8, 1, 4, 6, 60, 46, 53], [339, 344, 345]⟩,
  ⟨11, true, 4363141439, [25, 11, 3, 8, 1, 4, 6, 60, 16, 30, 46, 53], [338, 340, 341, 342, 346]⟩,
  ⟨11, true, 34905131071, [54, 11, 3, 8, 1, 4, 6, 60, 16, 24, 30, 46], []⟩,
  ⟨9, true, 68191127584, [67, 52, 26, 11, 3, 8, 0, 4, 16, 30], []⟩,
  ⟨10, true, 18241094672, [52, 26, 11, 3, 8, 0, 4, 60, 16, 30, 53], [349]⟩,
  ⟨9, true, 67816170122, [65, 26, 11, 3, 8, 0, 4, 6, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 26, 11, 3, 8, 0, 4, 6, 30, 46, 53], [351]⟩,
  ⟨10, true, 67782083080, [64, 26, 11, 3, 8, 0, 4, 6, 16, 46, 53], [351]⟩,
  ⟨10, true, 68191127584, [67, 26, 11, 3, 8, 0, 4, 6, 16, 30, 46], []⟩,
  ⟨8, true, 68191127584, [67, 52, 38, 26, 11, 3, 8, 0, 4], []⟩,
  ⟨9, true, 18241094672, [52, 38, 26, 11, 3, 8, 0, 4, 60, 53], [355]⟩,
  ⟨9, true, 68191127584, [67, 38, 26, 11, 3, 8, 0, 4, 6, 46], []⟩,
  ⟨10, true, 10907853450, [38, 26, 11, 3, 8, 0, 4, 6, 60, 46, 53], [351, 356, 357]⟩,
  ⟨11, true, 4363145156, [26, 11, 3, 8, 0, 4, 6, 60, 16, 30, 46, 53], [350, 352, 353, 354, 358]⟩,
  ⟨10, true, 34905131071, [54, 48, 11, 3, 8, 4, 6, 60, 16, 24, 30], []⟩,
  ⟨11, true, 17452568528, [48, 11, 3, 8, 0, 4, 6, 60, 16, 24, 30, 53], [360]⟩,
  ⟨9, true, 67816170122, [65, 28, 11, 3, 8, 0, 1, 6, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 28, 11, 3, 8, 0, 1, 6, 30, 46, 53], [362]⟩,
  ⟨10, true, 67782083080, [64, 28, 11, 3, 8, 0, 1, 6, 16, 46, 53], [362]⟩,
  ⟨10, true, 67918431248, [66, 28, 11, 3, 8, 0, 1, 6, 16, 30, 53], []⟩,
  ⟨10, true, 68191127584, [67, 28, 11, 3, 8, 0, 1, 6, 16, 30, 46], []⟩,
  ⟨9, true, 67918431248, [66, 38, 28, 11, 3, 8, 0, 1, 6, 53], []⟩,
  ⟨9, true, 68191127584, [67, 38, 28, 11, 3, 8, 0, 1, 6, 46], []⟩,
  ⟨10, true, 10907853450, [38, 28, 11, 3, 8, 0, 1, 6, 60, 46, 53], [362, 367, 368]⟩,
  ⟨11, true, 4378607876, [28, 11, 3, 8, 0, 1, 6, 60, 16, 30, 46, 53], [363, 364, 365, 366, 369]⟩,
  ⟨10, true, 34905131071, [54, 29, 11, 3, 8, 1, 4, 60, 16, 30, 46], []⟩,
  ⟨9, true, 34905131071, [54, 48, 29, 11, 3, 8, 4, 60, 16, 30], []⟩,
  ⟨10, true, 17452568528, [48, 29, 11, 3, 8, 0, 4, 60, 16, 30, 53], [372]⟩,
  ⟨9, true, 67816170122, [65, 29, 11, 3, 8, 0, 1, 4, 46, 53], []⟩,
  ⟨10, true, 67679821954, [62, 29, 11, 3, 8, 0, 1, 4, 30, 46, 53], [374]⟩,
  ⟨10, true, 67782083080, [64, 29, 11, 3, 8, 0, 1, 4, 16, 46, 53], [374]⟩,
  ⟨9, true, 34905131071, [54, 38, 29, 11, 3, 8, 1, 4, 60, 46], []⟩,
  ⟨8, true, 34905131071, [54, 48, 38, 29, 11, 3, 8, 4, 60], []⟩,
  ⟨9, true, 17452568528, [48, 38, 29, 11, 3, 8, 0, 4, 60, 53], [378]⟩,
  ⟨10, true, 10907853450, [38, 29, 11, 3, 8, 0, 1, 4, 60, 46, 53], [374, 377, 379]⟩,
  ⟨11, true, 5352997124, [29, 11, 3, 8, 0, 1, 4, 60, 16, 30, 46, 53], [371, 373, 375, 376, 380]⟩,
  ⟨10, true, 68191127584, [67, 52, 11, 3, 8, 0, 1, 4, 16, 24, 30], []⟩,
  ⟨11, true, 18241094672, [52, 11, 3, 8, 0, 1, 4, 60, 16, 24, 30, 53], [382]⟩,
  ⟨10, true, 67918431248, [66, 59, 11, 3, 8, 0, 1, 4, 16, 24, 30], []⟩,
  ⟨11, true, 35425224736, [59, 11, 3, 8, 0, 1, 4, 60, 16, 24, 30, 46], [384]⟩,
  ⟨10, true, 67816170122, [65, 11, 3, 8, 0, 1, 4, 6, 24, 46, 53], []⟩,
  ⟨11, true, 67679821954, [62, 11, 3, 8, 0, 1, 4, 6, 24, 30, 46, 53], [386]⟩,
  ⟨11, true, 67782083080, [64, 11, 3, 8, 0, 1, 4, 6, 16, 24, 46, 53], [386]⟩,
  ⟨11, true, 67918431248, [66, 11, 3, 8, 0, 1, 4, 6, 16, 24, 30, 53], []⟩,
  ⟨11, true, 68191127584, [67, 11, 3, 8, 0, 1, 4, 6, 16, 24, 30, 46], []⟩,
  ⟨10, true, 34905131071, [54, 38, 11, 3, 8, 1, 4, 6, 60, 24, 46], []⟩,
  ⟨9, true, 34905131071, [54, 48, 38, 11, 3, 8, 4, 6, 60, 24], []⟩,
  ⟨10, true, 17452568528, [48, 38, 11, 3, 8, 0, 4, 6, 60, 24, 53], [392]⟩,
  ⟨9, true, 68191127584, [67, 52, 38, 11, 3, 8, 0, 1, 4, 24], []⟩,
  ⟨10, true, 18241094672, [52, 38, 11, 3, 8, 0, 1, 4, 60, 24, 53], [394]⟩,
  ⟨9, true, 67918431248, [66, 59, 38, 11, 3, 8, 0, 1, 4, 24], []⟩,
  ⟨10, true, 35425224736, [59, 38, 11, 3, 8, 0, 1, 4, 60, 24, 46], [396]⟩,
  ⟨10, true, 67918431248, [66, 38, 11, 3, 8, 0, 1, 4, 6, 24, 53], []⟩,
  ⟨10, true, 68191127584, [67, 38, 11, 3, 8, 0, 1, 4, 6, 24, 46], []⟩,
  ⟨11, true, 10907853450, [38, 11, 3, 8, 0, 1, 4, 6, 60, 24, 46, 53], [386, 391, 393, 395, 397, 398, 399]⟩,
  ⟨12, true, 1091039297, [11, 3, 8, 0, 1, 4, 6, 60, 16, 24, 30, 46, 53], [97, 135, 259, 336, 347, 348, 359, 361, 370, 381, 383, 385, 387, 388, 389, 390, 400]⟩
]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_0 : checkBlock data98 0 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_1 : checkBlock data98 1 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_2 : checkBlock data98 2 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_3 : checkBlock data98 3 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_4 : checkBlock data98 4 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_5 : checkBlock data98 5 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_6 : checkBlock data98 6 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_7 : checkBlock data98 7 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_8 : checkBlock data98 8 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_9 : checkBlock data98 9 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_10 : checkBlock data98 10 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_11 : checkBlock data98 11 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_12 : checkBlock data98 12 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_13 : checkBlock data98 13 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_14 : checkBlock data98 14 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_15 : checkBlock data98 15 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_16 : checkBlock data98 16 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_17 : checkBlock data98 17 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_18 : checkBlock data98 18 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_19 : checkBlock data98 19 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_20 : checkBlock data98 20 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_21 : checkBlock data98 21 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_22 : checkBlock data98 22 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_23 : checkBlock data98 23 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_24 : checkBlock data98 24 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_25 : checkBlock data98 25 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_26 : checkBlock data98 26 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_27 : checkBlock data98 27 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_28 : checkBlock data98 28 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_29 : checkBlock data98 29 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_30 : checkBlock data98 30 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_31 : checkBlock data98 31 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_32 : checkBlock data98 32 = true := by
  decide +kernel
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem block98_33 : checkBlock data98 33 = true := by
  decide +kernel

private theorem checked98 : ∀ i < data98.size, checkRow data98 (rowAt data98 i) = true := by
  apply fromBlocks (n := 34) (by decide +kernel)
  change (checkBlock data98 0 && (checkBlock data98 1 && (checkBlock data98 2 && (checkBlock data98 3 && (checkBlock data98 4 && (checkBlock data98 5 && (checkBlock data98 6 && (checkBlock data98 7 && (checkBlock data98 8 && (checkBlock data98 9 && (checkBlock data98 10 && (checkBlock data98 11 && (checkBlock data98 12 && (checkBlock data98 13 && (checkBlock data98 14 && (checkBlock data98 15 && (checkBlock data98 16 && (checkBlock data98 17 && (checkBlock data98 18 && (checkBlock data98 19 && (checkBlock data98 20 && (checkBlock data98 21 && (checkBlock data98 22 && (checkBlock data98 23 && (checkBlock data98 24 && (checkBlock data98 25 && (checkBlock data98 26 && (checkBlock data98 27 && (checkBlock data98 28 && (checkBlock data98 29 && (checkBlock data98 30 && (checkBlock data98 31 && (checkBlock data98 32 && (checkBlock data98 33 && true)))))))))))))))))))))))))))))))))) = true
  simp only [block98_0, block98_1, block98_2, block98_3, block98_4, block98_5, block98_6, block98_7, block98_8, block98_9, block98_10, block98_11, block98_12, block98_13, block98_14, block98_15, block98_16, block98_17, block98_18, block98_19, block98_20, block98_21, block98_22, block98_23, block98_24, block98_25, block98_26, block98_27, block98_28, block98_29, block98_30, block98_31, block98_32, block98_33, Bool.true_and]

def state98 : StB :=
  ⟨true, 1091039297, 0, [1091039297, 258048, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040].map (mkW rootPairs [])⟩

theorem branch98 :
∀ zs : List Nat, zs.length ≤ 12 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
    (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
    5551942363 true 1091039297 zs ([1091039297, 258048, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by
  have hb : (rowAt data98 401).fuel = 12 := by decide +kernel
  have hs : (rowAt data98 401).state = state98 := by decide +kernel
  have hh := all_refuted checked98 401 (by decide +kernel)
  rw [hb, hs] at hh
  have wf : ∀ w ∈ state98.ws, WWF board rootPairs [] w := by
    intro w hw
    exact checkW_WWF (List.all_eq_true.mp
      (show state98.ws.all (checkW board rootPairs []) = true from by decide +kernel) w hw)
  have hinput : (state98.ws.map W.tt).toFinset = ([1091039297, 258048, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by
    decide +kernel
  intro zs hk
  rw [← hinput]
  exact hh (by decide +kernel) wf (by simp [LaneInvNB, state98]) zs hk

end JointReplay
end IndependentBranch124782
end PEqualNP.Outside.V_meta_124744__k14_aux


theorem PEqualNP.Outside.Root4095ReplayJoint9398 :
(∀ zs : List Nat, zs.length ≤ 12 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
    (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
    5551942363 true 4096 zs ([4096, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset) ∧
(∀ zs : List Nat, zs.length ≤ 12 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
    (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
    5551942363 true 1091039297 zs ([1091039297, 258048, 1090785345, 63, 4032, 16515072, 1056964608, 67645734912, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Nat).toFinset) := ⟨PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.branch93, PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.branch98⟩

#print axioms PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.branch93
#print axioms PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.branch98
#print axioms PEqualNP.Outside.Root4095ReplayJoint9398
