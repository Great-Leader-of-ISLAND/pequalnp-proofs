import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Co61200Chunks

open scoped BigOperators

variable {α γ : Type*} [DecidableEq α] [Fintype α]

def Separated (P : Finset (Finset α)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

def Closed (key : α → γ) (A : Finset α) : Prop :=
  ∀ u v, key u = key v → u ∈ A → v ∈ A

private theorem close_union (key : α → γ) {A B : Finset α}
    (hA : Closed key A) (hB : Closed key B) : Closed key (A ∪ B) := by
  intro u v eq hu
  rcases Finset.mem_union.mp hu with inA | inB
  · exact Finset.mem_union_left _ (hA u v eq inA)
  · exact Finset.mem_union_right _ (hB u v eq inB)

private theorem apart_insert {C : Finset (Finset α)} {B : Finset α}
    (old : Separated C) (fresh : ∀ A ∈ C, Disjoint B A) : Separated (insert B C) := by
  intro U hU V hV different
  by_cases hUB : U = B
  · subst U
    exact fresh V ((Finset.mem_insert.mp hV).resolve_left (Ne.symm different))
  · have hUC : U ∈ C := (Finset.mem_insert.mp hU).resolve_left hUB
    by_cases hVB : V = B
    · subst V
      exact (fresh U hUC).symm
    · exact old U hUC V ((Finset.mem_insert.mp hV).resolve_left hVB) different

private theorem fresh_insert {C : Finset (Finset α)} {B : Finset α}
    (has : B.Nonempty) (fresh : ∀ A ∈ C, Disjoint B A) : B ∉ C := by
  intro member
  obtain ⟨u,hu⟩ := has
  exact Finset.disjoint_left.mp (fresh B member) hu hu

private theorem bundle (key : α → γ) (P : Finset (Finset α))
    (parts : ∀ A ∈ P, 1 ≤ A.card ∧ A.card ≤ 2 ∧ Closed key A)
    (apart : Separated P) :
    ∃ C : Finset (Finset α), ∃ T : Finset α,
      (∀ U ∈ C, U.card = 2 ∧ Closed key U) ∧ Separated C ∧
      (∀ U ∈ C, Disjoint U T) ∧ T.card ≤ 1 ∧ Closed key T ∧
      (C.biUnion id ∪ T = P.biUnion id) ∧
      2 * C.card + T.card = ∑ U ∈ P, U.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ?_, ?_, ?_, by simp, ?_, by simp, by simp⟩
    · simp
    · simp [Separated]
    · simp
    · simp [Closed]
  | @insert A P notOld ih =>
    have input := parts A (Finset.mem_insert_self _ _)
    have small U (hU : U ∈ P) := parts U (Finset.mem_insert_of_mem hU)
    have oldApart : Separated P := fun U hU V hV ne =>
      apart U (Finset.mem_insert_of_mem hU) V (Finset.mem_insert_of_mem hV) ne
    obtain ⟨C,T, valid, separated, tailApart, tailSmall, tailClosed, cover, total⟩ := ih small oldApart
    have inputApart : Disjoint A (P.biUnion id) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨U,hU,huU⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp
        (apart A (Finset.mem_insert_self _ _) U (Finset.mem_insert_of_mem hU)
          (fun eq => notOld (eq ▸ hU))) hu huU
    rw [← cover, Finset.disjoint_union_right] at inputApart
    have newApart (U : Finset α) (hU : U ∈ C) : Disjoint A U :=
      inputApart.1.mono_right (fun _ hu => Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
    have covered : (insert A P).biUnion id = A ∪ (C.biUnion id ∪ T) := by
      simp [Finset.biUnion_insert, ← cover]
    rcases (show A.card = 2 ∨ A.card = 1 by omega) with size | size
    · have new : A ∉ C := fresh_insert (Finset.card_pos.mp (by omega)) newApart
      refine ⟨insert A C, T, ?_, apart_insert separated newApart, ?_, tailSmall,
        tailClosed, ?_, ?_⟩
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact ⟨size, input.2.2⟩
        · exact valid U hU
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact inputApart.2
        · exact tailApart U hU
      · simp [covered, Finset.biUnion_insert, Finset.union_assoc]
      · rw [Finset.card_insert_of_notMem new, Finset.sum_insert notOld]
        omega
    · by_cases emptyTail : T.card = 0
      · have eqEmpty := Finset.card_eq_zero.mp emptyTail
        refine ⟨C,A,valid,separated,fun U hU => (newApart U hU).symm,by omega,input.2.2,?_,?_⟩
        · simp [covered, eqEmpty, Finset.union_comm]
        · rw [Finset.sum_insert notOld]
          omega
      · let B := A ∪ T
        have sizeB : B.card = 2 := by
          rw [Finset.card_union_of_disjoint inputApart.2]
          omega
        have fresh (U : Finset α) (hU : U ∈ C) : Disjoint B U :=
          Finset.disjoint_union_left.mpr ⟨newApart U hU, (tailApart U hU).symm⟩
        have new : B ∉ C := fresh_insert (Finset.card_pos.mp (by omega)) fresh
        refine ⟨insert B C, ∅, ?_, apart_insert separated fresh, by simp, by simp,
          by simp [Closed], ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU
          · exact ⟨sizeB, close_union key input.2.2 tailClosed⟩
          · exact valid U hU
        · simp [covered, Finset.biUnion_insert, B, Finset.union_left_comm, Finset.union_assoc,
            Finset.union_comm]
        · rw [Finset.card_insert_of_notMem new, Finset.sum_insert notOld]
          simp only [Finset.card_empty, add_zero]
          omega

theorem from_fibers [DecidableEq γ] (key : α → γ)
    (small : ∀ u, (Finset.univ.filter (fun v => key v = key u)).card ≤ 2) :
    ∃ C : Finset (Finset α), ∃ T : Finset α,
      (∀ U ∈ C, U.card = 2 ∧ Closed key U) ∧ Separated C ∧
      (∀ U ∈ C, Disjoint U T) ∧ Closed key T ∧
      C.card = Fintype.card α / 2 ∧ T.card = Fintype.card α % 2 := by
  classical
  let fiber (u : α) := Finset.univ.filter (fun v => key v = key u)
  let P := Finset.univ.image fiber
  have all (u : α) : u ∈ fiber u := by simp [fiber]
  have parts (A : Finset α) (hA : A ∈ P) : 1 ≤ A.card ∧ A.card ≤ 2 ∧ Closed key A := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨Finset.card_pos.mpr ⟨u,all u⟩,small u,?_⟩
    intro v w eq hv
    have old : key v = key u := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans old⟩
  have sep : Separated P := by
    intro A hA B hB ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro w hu hv
    have h : key u = key v := ((Finset.mem_filter.mp hu).2).symm.trans (Finset.mem_filter.mp hv).2
    exact ne (by simp [fiber,h])
  have cover : P.biUnion id = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.mpr ⟨fiber u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,all u⟩
  have cardEq : Fintype.card α = ∑ U ∈ P, U.card := by
    rw [← Finset.card_univ, ← cover, Finset.card_biUnion]
    · rfl
    · intro U hu V hv ne
      exact sep U hu V hv ne
  obtain ⟨C,T,good,separated,tailApart,smallTail,tailClosed,_,total⟩ := bundle key P parts sep
  refine ⟨C,T,good,separated,tailApart,tailClosed,?_,?_⟩ <;> omega

theorem selected_card {C W : Finset (Finset α)} {T : Finset α} (hW : W ⊆ C)
    (good : ∀ U ∈ C, U.card = 2) (sep : Separated C)
    (tailApart : ∀ U ∈ C, Disjoint U T) :
    (W.biUnion id ∪ T).card = 2 * W.card + T.card := by
  classical
  have apart : Disjoint (W.biUnion id) T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    obtain ⟨U,hU,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (tailApart U (hW hU)) hp ht
  rw [Finset.card_union_of_disjoint apart, Finset.card_biUnion]
  · have count : (∑ U ∈ W, U.card) = ∑ _U ∈ W, 2 :=
      Finset.sum_congr rfl fun U hU => good U (hW hU)
    simp [count, Nat.mul_comm]
  · exact fun _ ha _ hb ne => sep _ (hW ha) _ (hW hb) ne

theorem selected_closed {key : α → γ} {C W : Finset (Finset α)} {T : Finset α}
    (hW : W ⊆ C) (hC : ∀ U ∈ C, Closed key U) (hT : Closed key T) :
    Closed key (W.biUnion id ∪ T) := by
  apply close_union key _ hT
  intro u v eq hu
  obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨U,hU,hC U (hW hU) u v eq hu⟩

theorem recover_members {C W Z : Finset (Finset α)} {T : Finset α}
    (subW : W ⊆ C) (subZ : Z ⊆ C) (good : ∀ U ∈ C, 0 < U.card)
    (sep : Separated C) (tailApart : ∀ U ∈ C, Disjoint U T)
    (eq : W.biUnion id ∪ T = Z.biUnion id ∪ T) : W = Z := by
  have included (M N : Finset (Finset α)) (hm : M ⊆ C) (hn : N ⊆ C)
      (cover : M.biUnion id ∪ T = N.biUnion id ∪ T) : M ⊆ N := by
    intro U hU
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (good U (hm hU))
    have active : u ∈ M.biUnion id ∪ T := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
    rw [cover] at active
    have out : u ∉ T := fun ht => Finset.disjoint_left.mp (tailApart U (hm hU)) hu ht
    obtain ⟨V,hV,hv⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp active).resolve_right out)
    have same : U = V := by
      by_contra different
      exact Finset.disjoint_left.mp (sep U (hm hU) V (hn hV) different) hu hv
    exact same ▸ hV
  exact Finset.Subset.antisymm (included W Z subW subZ eq) (included Z W subZ subW eq.symm)

end Co61200Chunks
