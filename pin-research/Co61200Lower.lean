import PEqualNP.Co61200Chunks
import PEqualNP.Co61200Count
import PEqualNP.Co61200Flip

namespace Co61200Lower

open scoped BigOperators
open Co61200Chunks Co61200Count Co61200Flip

variable {c m k q : ℕ}

private noncomputable def chooseComponents (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) (M : Finset (Fin k))
    (C : Finset (Fin c)) : Bool := by
  classical
  exact decide (∃ u ∈ M, component view a b f (port u) = C)

private noncomputable def restore (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    (a b : Fin q) (g : Fin k → Bool) (f : Fin c → Fin q) : Fin c → Fin q :=
  flip view a b f (chooseComponents view port a b f (changed port a b g f))

private theorem changed_after (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    {a b : Fin q} (hne : a ≠ b) (g : Fin k → Bool) (f : Fin c → Fin q)
    (base : f ∈ assignments view port a b g 0) (M : Finset (Fin k))
    (stable : Closed (fun u => component view a b f (port u)) M) :
    changed port a b g (flip view a b f (chooseComponents view port a b f M)) = M := by
  classical
  ext u
  simp only [changed, Finset.mem_filter, Finset.mem_univ, true_and]
  have col := base_eq base u
  by_cases hu : u ∈ M
  · have yes : chooseComponents view port a b f M (component view a b f (port u)) = true := by
      change decide (∃ v ∈ M, component view a b f (port v) = component view a b f (port u)) = true
      exact decide_eq_true ⟨u,hu,rfl⟩
    cases h : g u <;> simp [Co61200Flip.flip,yes,col,wanted,h,hne,Ne.symm hne,hu]
  · have no : chooseComponents view port a b f M (component view a b f (port u)) = false := by
      change decide (∃ v ∈ M, component view a b f (port v) = component view a b f (port u)) = false
      exact decide_eq_false fun ⟨v,hv,eq⟩ => hu (stable v u eq hv)
    simp [Co61200Flip.flip,no,col,hu]

private theorem restored (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    {a b : Fin q} (hne : a ≠ b) (g : Fin k → Bool) (f : Fin c → Fin q)
    (base : f ∈ assignments view port a b g 0) (M : Finset (Fin k))
    (stable : Closed (fun u => component view a b f (port u)) M) :
    restore view port a b g (flip view a b f (chooseComponents view port a b f M)) = f := by
  classical
  let pick := chooseComponents view port a b f M
  have delta := changed_after view port hne g f base M stable
  have pickEq : chooseComponents view port a b (flip view a b f pick) M = pick := by
    funext C
    simp only [pick, chooseComponents, component_flip]
  unfold restore
  change flip view a b (flip view a b f pick) (chooseComponents view port a b (flip view a b f pick)
    (changed port a b g (flip view a b f pick))) = f
  rw [show changed port a b g (flip view a b f pick) = M from delta, pickEq]
  exact flip_involutive view a b f pick

private theorem masks (key : Fin k → Finset (Fin c)) (d : ℕ) (parity : d % 2 ≤ k % 2)
    (small : ∀ u, (Finset.univ.filter (fun v => key v = key u)).card ≤ 2) :
    ∃ mask : Fin (coefficient k d) → Finset (Fin k), Function.Injective mask ∧
      ∀ i, (mask i).card = d ∧ Closed key (mask i) := by
  classical
  obtain ⟨C,T,valid,sep,apart,closedTail,cardC,cardT⟩ := from_fibers key small
  let U := if d % 2 = 0 then (∅ : Finset (Fin k)) else T
  have tailCard : U.card = d % 2 := by
    by_cases zero : d % 2 = 0
    · simp [U,zero]
    · have ct : T.card = k % 2 := by simpa using cardT
      simp only [U,zero,if_false]
      omega
  have tailSub : U ⊆ T := by
    by_cases zero : d % 2 = 0 <;> simp [U,zero]
  have tailClosed : Closed key U := by
    by_cases zero : d % 2 = 0
    · simp [U,zero,Closed]
    · simpa [U,zero] using closedTail
  have tailApart (A : Finset (Fin k)) (ha : A ∈ C) : Disjoint A U :=
    (apart A ha).mono_right tailSub
  let P := C.powersetCard (d / 2)
  have size : P.card = coefficient k d := by
    have cc : C.card = k / 2 := by simpa using cardC
    simp [P,coefficient,parity,Finset.card_powersetCard,cc]
  let enumerate : Fin (coefficient k d) ≃ ↥P := (Finset.equivFinOfCardEq size).symm
  let picked (i : Fin (coefficient k d)) : Finset (Finset (Fin k)) := (enumerate i).val
  let mask (i : Fin (coefficient k d)) := (picked i).biUnion id ∪ U
  have subset (i : Fin (coefficient k d)) : picked i ⊆ C :=
    (Finset.mem_powersetCard.mp (enumerate i).property).1
  refine ⟨mask, ?_, ?_⟩
  · intro i j eq
    apply enumerate.injective
    apply Subtype.ext
    exact recover_members (subset i) (subset j) (fun A hA => by rw [(valid A hA).1]; decide)
      sep tailApart eq
  · intro i
    refine ⟨?_,selected_closed (subset i) (fun A hA => (valid A hA).2) tailClosed⟩
    have ct := (Finset.mem_powersetCard.mp (enumerate i).property).2
    change (picked i).card = d / 2 at ct
    change ((picked i).biUnion id ∪ U).card = d
    rw [selected_card (subset i) (fun A hA => (valid A hA).1) sep tailApart,ct,tailCard]
    omega

set_option maxHeartbeats 800000 in
theorem lower (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    (injPort : Function.Injective port)
    (cap : ∀ p, (Finset.univ.filter (fun j : Fin m => p ∈ view j)).card ≤ 2)
    (capPort : ∀ u, (Finset.univ.filter (fun j : Fin m => port u ∈ view j)).card ≤ 1)
    (w : Fin c → Fin q → ℕ) {a b : Fin q} (ab : a ≠ b) (balanced : ∀ p, w p a = w p b)
    (g : Fin k → Bool) (d : ℕ) :
    (∑ f ∈ assignments view port a b g 0, weight w f) * coefficient k d ≤
      ∑ f ∈ assignments view port a b g d, weight w f := by
  classical
  by_cases parity : d % 2 ≤ k % 2
  · let S := assignments view port a b g 0
    let D := assignments view port a b g d
    let n := coefficient k d
    have construction (f : Fin c → Fin q) (hf : f ∈ S) :
        ∃ fn : Fin n → (Fin c → Fin q), Function.Injective fn ∧
          ∀ i, fn i ∈ D ∧ weight w (fn i) = weight w f ∧ restore view port a b g (fn i) = f := by
      have legal : Co61200Count.Legal view f := (mem_assignments.mp hf).1
      let key (u : Fin k) := component view a b f (port u)
      have small (u : Fin k) : (Finset.univ.filter (fun v => key v = key u)).card ≤ 2 :=
        component_ports_le_two view port a b f legal injPort cap capPort (key u)
      obtain ⟨mask,maskInj,valid⟩ := masks key d parity small
      let fn (i : Fin n) := flip view a b f (chooseComponents view port a b f (mask i))
      have delta (i : Fin n) : changed port a b g (fn i) = mask i :=
        changed_after view port ab g f hf _ (valid i).2
      refine ⟨fn, ?_, ?_⟩
      · intro i j eq
        apply maskInj
        rw [← delta i, ← delta j, eq]
      · intro i
        let pick := chooseComponents view port a b f (mask i)
        refine ⟨mem_assignments.mpr ⟨flip_legal view a b f pick legal,?_,?_⟩,
          weight_preserved w (flip_weight view a b f pick w balanced),
          restored view port ab g f hf _ (valid i).2⟩
        · intro u
          exact (flip_two view a b f pick (port u)).mpr ((mem_assignments.mp hf).2.1 u)
        · rw [delta i, (valid i).1]
    choose fn inj properties using construction
    let encode (x : (Fin c → Fin q) × Fin n) := if hx : x.1 ∈ S then fn x.1 hx x.2 else x.1
    refine from_map (weight w) encode ?_ ?_ ?_
    · intro x hx
      have hS := (Finset.mem_product.mp (show x ∈ S ×ˢ Finset.univ from hx)).1
      simpa [encode,hS] using (properties x.1 hS x.2).1
    · intro x hx y hy eq
      have xS := (Finset.mem_product.mp (show x ∈ S ×ˢ Finset.univ from hx)).1
      have yS := (Finset.mem_product.mp (show y ∈ S ×ˢ Finset.univ from hy)).1
      have hxy : fn x.1 xS x.2 = fn y.1 yS y.2 := by simpa [encode,xS,yS] using eq
      have fst : x.1 = y.1 := (properties x.1 xS x.2).2.2.symm.trans
        ((congrArg (restore view port a b g) hxy).trans (properties y.1 yS y.2).2.2)
      obtain ⟨x,ix⟩ := x
      obtain ⟨y,iy⟩ := y
      change x = y at fst
      subst y
      exact Prod.ext rfl (inj x xS hxy)
    · intro x hx
      have hS : x.1 ∈ S := (Finset.mem_product.mp hx).1
      have atX : encode x = fn x.1 hS x.2 := dif_pos hS
      rw [atX]
      exact (properties x.1 hS x.2).2.1
  · simp [coefficient,parity]

end Co61200Lower
