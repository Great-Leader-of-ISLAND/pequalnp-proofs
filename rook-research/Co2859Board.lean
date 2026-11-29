import PEqualNP.Defs

namespace Co2859Board

abbrev I := Fin 4
abbrev Word := I → Fin 5
abbrev Move := I × I

def board (d : Word) : Finset Move :=
  Finset.univ.filter fun a => d a.1 = a.2.castSucc

abbrev word := board

@[simp] theorem mem_board (d : Word) (a : Move) : a ∈ board d ↔ d a.1 = a.2.castSucc := by
  simp [board]

def RookWord (d : Word) : Prop := ∀ i j, d i = d j → d i ≠ 4 → i = j

theorem rook_of_word (d : Word) (good : RookWord d) :
    ∀ a ∈ board d, ∀ b ∈ board d, a.1 = b.1 ∨ a.2 = b.2 → a = b := by
  intro a ha b hb overlap
  have hA := (mem_board d a).mp ha
  have hB := (mem_board d b).mp hb
  rcases overlap with row | col
  · apply Prod.ext row
    apply Fin.ext
    exact congrArg (fun x : Fin 5 => x.val) (hA.symm.trans ((congrArg d row).trans hB))
  · refine Prod.ext ?_ col
    apply good a.1 b.1 ((hA.trans (congrArg (fun j : I => j.castSucc) col)).trans hB.symm)
    intro eq
    have bad : a.2.val = 4 := congrArg Fin.val (hA.symm.trans eq)
    exact (Nat.ne_of_lt a.2.isLt) bad

private theorem decode_column : ∀ a b : Fin 5,
    (∀ j : I, a = j.castSucc ↔ b = j.castSucc) → a = b := by decide

theorem board_injective : Function.Injective board := by
  intro d e eq
  funext i
  apply decode_column
  intro j
  have h : (i,j) ∈ board d ↔ (i,j) ∈ board e := by rw [eq]
  exact (mem_board d (i,j)).symm.trans (h.trans (mem_board e (i,j)))

abbrev PermWord := I → I

def permList : List PermWord :=
  [![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1],
   ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0],
   ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0],
   ![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

set_option maxRecDepth 12000 in
private theorem perm_nodup : permList.Nodup := by decide

private theorem four_entries {α : Type*} (f : I → α) : ![f 0,f 1,f 2,f 3] = f := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 12000 in
private theorem perm_rows : ∀ a b c d : I,
    let f : PermWord := ![a,b,c,d]
    f ∈ permList ↔ (∀ i j, f i = f j → i = j) := by decide

private theorem perm_complete (f : PermWord) :
    f ∈ permList ↔ (∀ i j, f i = f j → i = j) := by
  simpa only [four_entries f] using perm_rows (f 0) (f 1) (f 2) (f 3)

def Accepts (d : Word) (z : Move) (f : PermWord) : Prop :=
  f z.1 = z.2 ∧ ∀ i, i ≠ z.1 → d i ≠ (f i).castSucc

instance (d : Word) (z : Move) (f : PermWord) : Decidable (Accepts d z f) := by
  unfold Accepts
  infer_instance

def cnt (d : Word) (z : Move) : ℕ :=
  (permList.filter fun f => decide (Accepts d z f)).length

noncomputable def officialSet (D : Finset Move) (z : Move) : Finset (Equiv.Perm I) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun π : Equiv.Perm I =>
    π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2

private theorem official_iff (d : Word) (z : Move) (p : Equiv.Perm I) :
    p ∈ officialSet (board d) z ↔ Accepts d z p := by
  classical
  simp only [officialSet, Finset.mem_filter, Finset.mem_univ, true_and, Accepts]
  constructor
  · rintro ⟨pos,safe⟩
    refine ⟨pos,?_⟩
    intro i other hit
    exact safe (i,p i) ((mem_board d _).mpr hit) other rfl
  · rintro ⟨pos,safe⟩
    refine ⟨pos,?_⟩
    intro a ha other hit
    apply safe a.1 other
    rw [hit]
    exact (mem_board d a).mp ha

theorem cnt_eq_official (d : Word) (z : Move) :
    cnt d z = (officialSet (board d) z).card := by
  classical
  let L := permList.filter fun f => decide (Accepts d z f)
  have nd : L.Nodup := perm_nodup.filter _
  have e : cnt d z = L.toFinset.card := (List.toFinset_card_of_nodup nd).symm
  rw [e]
  symm
  apply Finset.card_bij (fun (p : Equiv.Perm I) _ => (p : PermWord))
  · intro p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨(perm_complete _).mpr (fun _ _ h => p.injective h),
      decide_eq_true ((official_iff d z p).mp hp)⟩
  · intro p hp q hq eq
    exact Equiv.ext (congrFun eq)
  · intro f hf
    obtain ⟨present,allowed⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf)
    have inj : Function.Injective f := fun _ _ h => (perm_complete f).mp present _ _ h
    let p : Equiv.Perm I := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    exact ⟨p,(official_iff d z p).mpr (of_decide_eq_true allowed),rfl⟩

def mapCol (c : Equiv.Perm I) (j : Fin 5) : Fin 5 :=
  if h : j.val < 4 then (c ⟨j.val,h⟩).castSucc else 4

@[simp] theorem mapCol_castSucc (c : Equiv.Perm I) (j : I) :
    mapCol c j.castSucc = (c j).castSucc := by simp [mapCol, j.isLt]

@[simp] theorem mapCol_four (c : Equiv.Perm I) : mapCol c 4 = 4 := by simp [mapCol]

@[simp] theorem mapCol_cancel (c : Equiv.Perm I) (j : Fin 5) :
    mapCol c.symm (mapCol c j) = j := by
  by_cases h : j.val < 4
  · let i : I := ⟨j.val,h⟩
    have hi : j = i.castSucc := Fin.ext rfl
    rw [hi, mapCol_castSucc, mapCol_castSucc, c.symm_apply_apply]
  · have hj : j = 4 := Fin.ext (by have := j.isLt; change j.val = 4; omega)
    simp [hj]

theorem mapCol_injective (c : Equiv.Perm I) : Function.Injective (mapCol c) :=
  Function.LeftInverse.injective (mapCol_cancel c)

def rename (r c : Equiv.Perm I) (d : Word) : Word := fun i => mapCol c (d (r.symm i))

@[simp] theorem rename_apply (r c : Equiv.Perm I) (d : Word) (i : I) :
    rename r c d (r i) = mapCol c (d i) := by simp [rename]

@[simp] theorem rename_cancel (r c : Equiv.Perm I) (d : Word) :
    rename r.symm c.symm (rename r c d) = d := by
  funext i
  simp [rename]

theorem rename_injective (r c : Equiv.Perm I) : Function.Injective (rename r c) :=
  Function.LeftInverse.injective (rename_cancel r c)

theorem rook_rename (r c : Equiv.Perm I) (d : Word) (good : RookWord d) :
    RookWord (rename r c d) := by
  intro i j eq used
  apply r.symm.injective
  apply good _ _ (mapCol_injective c eq)
  intro empty
  exact used (by simp [rename, empty])

private def transport (r c p : Equiv.Perm I) : Equiv.Perm I := (r.symm.trans p).trans c

private theorem transport_accepts (r c : Equiv.Perm I) (d : Word) (i j : I) (p : Equiv.Perm I)
    (ok : Accepts d (i,j) p) : Accepts (rename r c d) (r i,c j) (transport r c p) := by
  rcases ok with ⟨pos,safe⟩
  constructor
  · change c (p (r.symm (r i))) = c j
    rw [r.symm_apply_apply]
    exact congrArg c pos
  · intro k other hit
    have different : r.symm k ≠ i := by
      intro same
      exact other ((r.apply_symm_apply k).symm.trans (congrArg r same))
    apply safe (r.symm k) different
    apply mapCol_injective c
    simpa only [rename, transport, Equiv.trans_apply, mapCol_castSucc] using hit

private theorem transport_cancel (r c p : Equiv.Perm I) :
    transport r.symm c.symm (transport r c p) = p := by
  ext i
  simp [transport]

theorem cnt_rename (r c : Equiv.Perm I) (d : Word) (i j : I) :
    cnt (rename r c d) (r i,c j) = cnt d (i,j) := by
  classical
  rw [cnt_eq_official, cnt_eq_official]
  symm
  apply Finset.card_bij (fun (p : Equiv.Perm I) _ => transport r c p)
  · intro p hp
    exact (official_iff _ _ _).mpr (transport_accepts r c d i j p ((official_iff _ _ _).mp hp))
  · intro p hp q hq eq
    simpa only [transport_cancel] using congrArg (transport r.symm c.symm) eq
  · intro p hp
    let q := transport r.symm c.symm p
    have ok := transport_accepts r.symm c.symm (rename r c d) (r i) (c j) p
      ((official_iff _ _ _).mp hp)
    refine ⟨q,(official_iff _ _ _).mpr (by simpa [q] using ok),?_⟩
    simpa only [q,Equiv.symm_symm] using (transport_cancel r.symm c.symm p)

instance (d : Word) : Decidable (RookWord d) := by unfold RookWord; infer_instance

end Co2859Board
