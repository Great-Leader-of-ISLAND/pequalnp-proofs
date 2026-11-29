import PEqualNP.Co61155Model

namespace Co61155Cut

open Co61155Model Finset

theorem same_line {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W : Finset α) {b : β}
    (unit : (W.filter (fun x => key x = b)).card = 1)
    {x y : α} (hx : x ∈ W) (hy : y ∈ W) (kx : key x = b) (ky : key y = b) : x = y := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp unit
  have xz := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hx,kx⟩)
  have yz := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hy,ky⟩)
  exact xz.trans yz.symm

private theorem keep_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W R : Finset α) (sub : R ⊆ W)
    (unit : ∀ b, (W.filter (fun x => key x = b)).card = 1)
    (b : β) (seen : b ∈ R.image key) : (R.filter (fun x => key x = b)).card = 1 := by
  obtain ⟨z,hz,kz⟩ := Finset.mem_image.mp seen
  apply Finset.card_eq_one.mpr
  refine ⟨z,?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,kx⟩
    exact same_line key W (unit b) (sub hx) (sub hz) kx kz
  · rintro rfl
    exact ⟨hz,kz⟩

theorem side_partition {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (key : α → β) (W B : Finset α)
    (unit : ∀ b, (W.filter (fun x => key x = b)).card = 1) :
    (W \ B).image key = Finset.univ \ (W ∩ B).image key := by
  ext b
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hy
    obtain ⟨x,xx,kx⟩ := Finset.mem_image.mp hx
    obtain ⟨y,yy,ky⟩ := Finset.mem_image.mp hy
    have eq : x = y := same_line key W (unit b) (Finset.mem_sdiff.mp xx).1 (Finset.mem_inter.mp yy).1 kx ky
    exact (Finset.mem_sdiff.mp xx).2 (eq.symm ▸ (Finset.mem_inter.mp yy).2)
  · intro h
    obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (unit b)
    have hx : x ∈ W.filter (fun y => key y = b) := eq.symm ▸ Finset.mem_singleton_self x
    obtain ⟨inW,kx⟩ := Finset.mem_filter.mp hx
    have noB : x ∉ B := fun inB => (Finset.mem_sdiff.mp h).2
      (Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨inW,inB⟩,kx⟩)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨inW,noB⟩,kx⟩

def keys {n : ℕ} (W : Board n) (A B : Shore n) : Shore n × Shore n :=
  let M := W ∩ (A ×ˢ B)
  (M.image Prod.fst, M.image Prod.snd)

def entries {n : ℕ} (X Y : Board n) (A B : Shore n) : Board n :=
  (X ∩ (A ×ˢ B)) ∪ (Y \ (A ×ˢ B))

def Admissible {n : ℕ} (A B U V : Shore n) : Prop :=
  U ⊆ A ∧ V ⊆ B ∧ U.card = V.card ∧ A.card + B.card - n ≤ U.card

theorem divide {n : ℕ} (X Y W : Board n) (A B : Shore n)
    (full : W ∈ pieces (entries X Y A B) Finset.univ Finset.univ) :
    let pair := keys W A B
    Admissible A B pair.1 pair.2 ∧
    W ∩ (A ×ˢ B) ∈ pieces X pair.1 pair.2 ∧
    W \ (A ×ˢ B) ∈ pieces (Y \ (A ×ˢ B)) (complSet pair.1) (complSet pair.2) := by
  classical
  let box := A ×ˢ B
  let M := W ∩ box
  let E := W \ box
  let U := M.image Prod.fst
  let V := M.image Prod.snd
  obtain ⟨_,allowed,rows,cols⟩ := (mem_pieces _ _ _ _).mp full
  have r (i : Fin n) := rows i (Finset.mem_univ i)
  have c (j : Fin n) := cols j (Finset.mem_univ j)
  have lin (z : Fin n × Fin n) (hz : z ∈ M) : z ∈ X := by
    obtain ⟨hw,hb⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_union.mp (allowed hw) with hx | hy
    · exact (Finset.mem_inter.mp hx).1
    · exact ((Finset.mem_sdiff.mp hy).2 hb).elim
  have ein (z : Fin n × Fin n) (hz : z ∈ E) : z ∈ Y \ box := by
    obtain ⟨hw,hb⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp (allowed hw) with hx | hy
    · exact (hb (Finset.mem_inter.mp hx).2).elim
    · exact hy
  have inner : M ∈ pieces X U V := by
    refine (mem_pieces _ _ _ _).mpr ⟨?_,lin,?_,?_⟩
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    · exact keep_one Prod.fst W M Finset.inter_subset_left r
    · exact keep_one Prod.snd W M Finset.inter_subset_left c
  have imageR : E.image Prod.fst = complSet U := side_partition Prod.fst W box r
  have imageC : E.image Prod.snd = complSet V := side_partition Prod.snd W box c
  have outer : E ∈ pieces (Y \ box) (complSet U) (complSet V) := by
    rw [← imageR, ← imageC]
    refine (mem_pieces _ _ _ _).mpr ⟨?_,ein,?_,?_⟩
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    · exact keep_one Prod.fst W E Finset.sdiff_subset r
    · exact keep_one Prod.snd W E Finset.sdiff_subset c
  have uA : U ⊆ A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hz).2).1
  have vB : V ⊆ B := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hz).2).2
  have same : U.card = V.card := by
    obtain ⟨grid,_,rr,cc⟩ := (mem_pieces _ _ _ _).mp inner
    obtain ⟨e,_⟩ := graph_realize grid rr cc
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have room : A.card+B.card-n ≤ U.card := by
    obtain ⟨grid,_,rr,cc⟩ := (mem_pieces _ _ _ _).mp outer
    obtain ⟨e,eE⟩ := graph_realize grid rr cc
    let embedSource (x : ↥(A \ U)) : ↥(complSet U) :=
      ⟨x.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp x.property).2⟩⟩
    have target (x : ↥(A \ U)) : (e (embedSource x)).val ∈ complSet B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro bad
      have inE : (x.val, (e (embedSource x)).val) ∈ E :=
        eE ▸ (mem_graph e _).mpr ⟨embedSource x,rfl⟩
      exact (Finset.mem_sdiff.mp inE).2
        (Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp x.property).1,bad⟩)
    let embedTarget (x : ↥(A \ U)) : ↥(complSet B) := ⟨(e (embedSource x)).val,target x⟩
    have inj : Function.Injective embedTarget := by
      intro i j eq
      have hv : (e (embedSource i)).val = (e (embedSource j)).val :=
        congrArg (fun v : ↥(complSet B) => v.val) eq
      have h : embedSource i = embedSource j := e.injective (Subtype.ext hv)
      have ht : i.val = j.val := congrArg (fun v : ↥(complSet U) => v.val) h
      exact Subtype.ext ht
    have capacity : (A \ U).card ≤ (complSet B).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embedTarget inj
    rw [Finset.card_sdiff_of_subset uA, complSet, Finset.card_sdiff_of_subset (Finset.subset_univ B)] at capacity
    have an : U.card ≤ A.card := Finset.card_le_card uA
    have bn : B.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ B)
    simp only [Finset.card_univ, Fintype.card_fin] at capacity
    omega
  exact ⟨⟨uA,vB,same,room⟩,inner,outer⟩

end Co61155Cut
