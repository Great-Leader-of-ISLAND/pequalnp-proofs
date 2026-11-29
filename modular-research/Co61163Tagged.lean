import PEqualNP.Co61155Exact
import PEqualNP.Co61163Modulo

namespace Co61163Tagged

open Co61155Model Co61155Cut Co61155Factor Co61163Modulo

def lift (n t : ℕ) : Fin n ↪ Fin (n+t) :=
  ⟨Fin.castLE (Nat.le_add_right n t), fun i j h => Fin.ext (congrArg (fun x : Fin (n+t) => x.val) h)⟩

@[simp] theorem lift_val {n t : ℕ} (i : Fin n) : (lift n t i).val = i.val := rfl

def liftSet {n : ℕ} (t : ℕ) (S : Shore n) : Shore (n+t) := S.map (lift n t)

def head (n t : ℕ) : Shore (n+t) := liftSet t (Finset.univ : Shore n)

@[simp] theorem card_lift {n : ℕ} (t : ℕ) (S : Shore n) : (liftSet t S).card = S.card := by
  simp [liftSet]

@[simp] theorem card_head (n t : ℕ) : (head n t).card = n := by simp [head]

@[simp] theorem head_iff {n t : ℕ} (i : Fin (n+t)) : i ∈ head n t ↔ i.val < n := by
  unfold head liftSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,eq⟩
    have hv : j.val = i.val := congrArg (fun x : Fin (n+t) => x.val) eq
    exact hv ▸ j.isLt
  · intro h
    exact ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem lift_inside {n : ℕ} (t : ℕ) (U : Shore n) : liftSet t U ⊆ head n t := by
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem lifts_all {n t : ℕ} (U : Shore (n+t)) (inside : U ⊆ head n t) :
    ∃ S : Shore n, liftSet t S = U := by
  classical
  refine ⟨Finset.univ.filter (fun i => lift n t i ∈ U),?_⟩
  ext x
  rw [liftSet,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hx
    have hn := (head_iff x).mp (inside hx)
    let j : Fin n := ⟨x.val,hn⟩
    have eq : lift n t j = x := Fin.ext rfl
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hx⟩,eq⟩

def liftPair (n t : ℕ) : Fin n × Fin n ↪ Fin (n+t) × Fin (n+t) :=
  ⟨fun z => (lift n t z.1,lift n t z.2), fun a b eq =>
    Prod.ext ((lift n t).injective (congrArg Prod.fst eq)) ((lift n t).injective (congrArg Prod.snd eq))⟩

def allowed {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  (head n t ×ˢ head n t) \ D.map (liftPair n t)

private theorem no_forbidden {n t : ℕ} (D : Board n) (i j : Fin (n+t)) :
    (i,j) ∉ D.map (liftPair n t) ↔ ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val := by
  classical
  constructor
  · intro outside a ha
    by_cases equal : i.val = a.1.val
    · right
      intro eq
      exact outside (Finset.mem_map.mpr ⟨a,ha,Prod.ext (Fin.ext equal.symm) (Fin.ext eq.symm)⟩)
    · exact Or.inl equal
  · intro h contrary
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp contrary
    have hL : a.1.val = i.val := congrArg (fun q : Fin (n+t) × Fin (n+t) => q.1.val) eq
    have hR : a.2.val = j.val := congrArg (fun q : Fin (n+t) × Fin (n+t) => q.2.val) eq
    exact (h a ha).elim (fun h => h hL.symm) (fun h => h hR.symm)

private theorem entry_fit {n t : ℕ} (D : Board n) (Y : Board (n+t)) (i j : Fin (n+t)) :
    (i,j) ∈ entries (allowed t D) Y (head n t) (head n t) ↔
     if i.val < n ∧ j.val < n then
       ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val
     else (i,j) ∈ Y := by
  classical
  by_cases h : i.val < n ∧ j.val < n
  · simpa only [entries,allowed,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_product,head_iff,h,if_pos,true_and,and_true,not_true_eq_false,
      and_false,or_false] using no_forbidden D i j
  · simp only [entries,allowed,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_product,head_iff,h,if_neg,false_and,and_false,not_false_eq_true,
      and_true,false_or]

noncomputable def deskPerms {n t : ℕ} (D : Board n) (Y : Board (n+t)) : Finset (Equiv.Perm (Fin (n+t))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun π => ∀ i : Fin (n+t),
    if i.val < n ∧ (π i).val < n then
      ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
    else (i,π i) ∈ Y)

theorem query_count {n t : ℕ} (D : Board n) (Y : Board (n+t)) :
    (deskPerms D Y).card = (entire (allowed t D) Y (head n t) (head n t)).card := by
  have perms : deskPerms D Y = Co61155Exact.permSet (entries (allowed t D) Y (head n t) (head n t)) := by
    ext π
    simp only [deskPerms, Finset.mem_filter, Finset.mem_univ, true_and, Co61155Exact.mem_permSet, entry_fit]
    constructor <;> intro h i <;> specialize h i <;>
      by_cases hi : i.val < n ∧ (π i).val < n
    all_goals first | simpa only [if_pos hi] using h | simpa only [if_neg hi] using h
  rw [perms]
  exact Co61155Exact.perm_count _

private theorem tagged_allowed {n t : ℕ} (D : Board n) (i j : Fin n) :
    (lift n t i,lift n t j) ∈ allowed t D ↔ (i,j) ∈ cleanBoard D := by
  have inL : lift n t i ∈ head n t := (head_iff _).mpr i.isLt
  have inR : lift n t j ∈ head n t := (head_iff _).mpr j.isLt
  have matchCell : (lift n t i,lift n t j) ∈ D.map (liftPair n t) ↔ (i,j) ∈ D := by
    change liftPair n t (i,j) ∈ D.map (liftPair n t) ↔ (i,j) ∈ D
    exact Finset.mem_map' (liftPair n t)
  simp only [allowed,cleanBoard,Finset.mem_sdiff,Finset.mem_product,inL,inR,Finset.mem_univ,
    matchCell,true_and]

noncomputable def tagEquiv {n : ℕ} (t : ℕ) (U : Shore n) : ↥U ≃ ↥(liftSet t U) := by
  let f (i : ↥U) : ↥(liftSet t U) := ⟨lift n t i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    have valEq : lift n t a.val = lift n t b.val := congrArg (fun i : ↥(liftSet t U) => i.val) e
    exact Subtype.ext ((lift n t).injective valEq)
  · intro j
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp j.property
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩

@[simp] theorem tagEquiv_val {n : ℕ} (t : ℕ) (U : Shore n) (i : ↥U) :
    (tagEquiv t U i).val = lift n t i.val := rfl

theorem piece_count {n t : ℕ} (D : Board n) (U V : Shore n) :
    (pieces (allowed t D) (liftSet t U) (liftSet t V)).card = (pieces (cleanBoard D) U V).card := by
  classical
  let eU := tagEquiv t U
  let eV := tagEquiv t V
  let cast := Equiv.equivCongr eU eV
  have step (f : ↥U ≃ ↥V) (i : ↥U) : cast f (eU i) = eV (f i) := by
    simp [cast,Equiv.equivCongr]
  have fits (f : ↥U ≃ ↥V) : Fits (cleanBoard D) U V f ↔
      Fits (allowed t D) (liftSet t U) (liftSet t V) (cast f) := by
    constructor
    · intro h p
      obtain ⟨i,rfl⟩ := eU.surjective p
      rw [step]
      exact (tagged_allowed D i.val (f i).val).mpr (h i)
    · intro h i
      have hi := h (eU i)
      rw [step] at hi
      exact (tagged_allowed D i.val (f i).val).mp hi
  let equiv := ((graphEquiv (cleanBoard D) U V).symm.trans (cast.subtypeEquiv fits)).trans
      (graphEquiv (allowed t D) (liftSet t U) (liftSet t V))
  simpa only [Fintype.card_coe] using (Fintype.card_congr equiv).symm

theorem modular_bridge {n t : ℕ} (M : ℕ) (D E : Board n) :
    (∀ Y, Nat.ModEq M (deskPerms (t := t) D Y).card (deskPerms E Y).card) ↔
     ∀ U V : Shore n, U.card = V.card → n-t ≤ U.card →
       Nat.ModEq M (pieces (cleanBoard D) U V).card (pieces (cleanBoard E) U V).card := by
  classical
  simp only [query_count]
  rw [compare_mod (head n t) (head n t)]
  constructor
  · intro h U V same room
    have bound : (head n t).card + (head n t).card - (n+t) ≤ (liftSet t U).card := by
      simp only [card_head,card_lift]
      omega
    have high := h (liftSet t U) (liftSet t V)
      ⟨lift_inside t U,lift_inside t V,by simpa only [card_lift] using same,bound⟩
    simpa only [piece_count] using high
  · intro h U V good
    obtain ⟨U',rfl⟩ := lifts_all U good.1
    obtain ⟨V',rfl⟩ := lifts_all V good.2.1
    have same : U'.card = V'.card := by simpa only [card_lift] using good.2.2.1
    have room := good.2.2.2
    simp only [card_head,card_lift] at room
    simpa only [piece_count] using h U' V' same (by omega)

end Co61163Tagged
