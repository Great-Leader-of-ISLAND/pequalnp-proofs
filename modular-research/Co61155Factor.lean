import PEqualNP.Co61155Join

namespace Co61155Factor

open Co61155Model Co61155Cut Co61155Join Finset

noncomputable def keySet {n : ℕ} (A B : Shore n) : Finset (Shore n × Shore n) := by
  classical
  exact (A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ A.card+B.card-n ≤ p.1.card)

theorem mem_keySet {n : ℕ} (A B : Shore n) (p : Shore n × Shore n) :
    p ∈ keySet A B ↔ Admissible A B p.1 p.2 := by
  classical
  simp only [keySet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Admissible, and_assoc]

noncomputable def entire {n : ℕ} (X Y : Board n) (A B : Shore n) : Finset (Board n) :=
  pieces (entries X Y A B) Finset.univ Finset.univ

noncomputable def outerPieces {n : ℕ} (Y : Board n) (A B : Shore n) (p : Shore n × Shore n) : Finset (Board n) :=
  pieces (Y \ (A ×ˢ B)) (complSet p.1) (complSet p.2)

private noncomputable def group {n : ℕ} (X Y : Board n) (A B : Shore n) (p : Shore n × Shore n) :
    Finset (Board n) := by
  classical
  exact (entire X Y A B).filter (fun W => keys W A B = p)

private theorem group_card {n : ℕ} (X Y : Board n) (A B : Shore n) (p : Shore n × Shore n)
    (good : Admissible A B p.1 p.2) :
    (group X Y A B p).card = (pieces X p.1 p.2).card * (outerPieces Y A B p).card := by
  classical
  let I := pieces X p.1 p.2
  let E := outerPieces Y A B p
  let box := A ×ˢ B
  suffices (group X Y A B p).card = (I ×ˢ E).card by
    simpa only [Finset.card_product] using this
  apply Finset.card_bij' (fun W _ => (W ∩ box,W \ box)) (fun z _ => z.1 ∪ z.2)
  · intro W hW
    obtain ⟨wf,key⟩ := Finset.mem_filter.mp hW
    have parts := divide X Y W A B wf
    dsimp only at parts
    rw [key] at parts
    exact Finset.mem_product.mpr ⟨parts.2.1,parts.2.2⟩
  · intro z hz
    obtain ⟨hi,he⟩ := Finset.mem_product.mp hz
    obtain ⟨wf,_,_,key⟩ := join X Y z.1 z.2 A B p.1 p.2 good.1 good.2.1 hi he
    exact Finset.mem_filter.mpr ⟨wf,key⟩
  · intro W _
    ext z
    by_cases h : z ∈ box <;> simp [h]
  · intro z hz
    obtain ⟨hi,he⟩ := Finset.mem_product.mp hz
    obtain ⟨_,hI,hE,_⟩ := join X Y z.1 z.2 A B p.1 p.2 good.1 good.2.1 hi he
    exact Prod.ext hI hE

theorem factor {n : ℕ} (X Y : Board n) (A B : Shore n) :
    (entire X Y A B).card = ∑ p ∈ keySet A B, (pieces X p.1 p.2).card * (outerPieces Y A B p).card := by
  classical
  let W := entire X Y A B
  let Q := keySet A B
  have maps (z : Board n) (hz : z ∈ W) : keys z A B ∈ Q :=
    (mem_keySet _ _ _).mpr (divide X Y z A B hz).1
  calc
    _ = ∑ z ∈ W, (1 : ℕ) := by simp [W]
    _ = ∑ p ∈ Q, ∑ z ∈ W with keys z A B = p, (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ p ∈ Q, (group X Y A B p).card := by
      apply Finset.sum_congr rfl
      intro p _
      have same : W.filter (fun z => keys z A B = p) = group X Y A B p := by
        ext z
        simp only [group,W,Finset.mem_filter]
      rw [same]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact group_card X Y A B p ((mem_keySet _ _ _).mp hp)

theorem positive {n : ℕ} (X Y : Board n) (A B : Shore n) :
    0 < (entire X Y A B).card ↔ ∃ p ∈ keySet A B,
      0 < (pieces X p.1 p.2).card ∧ 0 < (outerPieces Y A B p).card := by
  constructor
  · intro h
    obtain ⟨W,hw⟩ := Finset.card_pos.mp h
    have parts := divide X Y W A B hw
    exact ⟨keys W A B,(mem_keySet _ _ _).mpr parts.1,
      Finset.card_pos.mpr ⟨_,parts.2.1⟩,Finset.card_pos.mpr ⟨_,parts.2.2⟩⟩
  · rintro ⟨p,hp,hi,he⟩
    obtain ⟨I,iI⟩ := Finset.card_pos.mp hi
    obtain ⟨E,iE⟩ := Finset.card_pos.mp he
    have good := (mem_keySet _ _ _).mp hp
    exact Finset.card_pos.mpr ⟨I ∪ E,(join X Y I E A B p.1 p.2 good.1 good.2.1 iI iE).1⟩

end Co61155Factor
