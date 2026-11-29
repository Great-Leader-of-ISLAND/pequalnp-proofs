import PEqualNP.Defs

namespace Co61155Model

open Finset

abbrev Shore (n : ℕ) := Finset (Fin n)
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

def complSet {n : ℕ} (A : Shore n) : Shore n := Finset.univ \ A

def Fits {n : ℕ} (X : Board n) (U V : Shore n) (e : ↥U ≃ ↥V) : Prop :=
  ∀ i : ↥U, (i.val, (e i).val) ∈ X

def graph {n : ℕ} (U V : Shore n) (e : ↥U ≃ ↥V) : Board n :=
  (Finset.univ : Finset ↥U).map
    ⟨fun i => (i.val,(e i).val), fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)⟩

@[simp] theorem mem_graph {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (z : Fin n × Fin n) :
    z ∈ graph U V e ↔ ∃ i : ↥U, (i.val, (e i).val) = z := by
  unfold graph
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_univ _,hi⟩

theorem graph_grid {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) : graph U V e ⊆ U ×ˢ V := by
  intro z hz
  obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
  exact Finset.mem_product.mpr ⟨i.property,(e i).property⟩

theorem graph_fits {n : ℕ} {X : Board n} {U V : Shore n} (e : ↥U ≃ ↥V) :
    graph U V e ⊆ X ↔ Fits X U V e := by
  constructor
  · intro h i
    exact h ((mem_graph e _).mpr ⟨i,rfl⟩)
  · intro h z hz
    obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
    exact h i

theorem graph_rows {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (i : Fin n) (hi : i ∈ U) :
    ((graph U V e).filter (fun z => z.1 = i)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨(i,(e ⟨i,hi⟩).val), ?_⟩
  ext z
  rw [Finset.mem_filter, Finset.mem_singleton, mem_graph]
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    have eq : j = (⟨i,hi⟩ : ↥U) := Subtype.ext hj
    rw [eq]
  · rintro rfl
    exact ⟨⟨⟨i,hi⟩,rfl⟩,rfl⟩

theorem graph_cols {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (j : Fin n) (hj : j ∈ V) :
    ((graph U V e).filter (fun z => z.2 = j)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨((e.symm ⟨j,hj⟩).val,j), ?_⟩
  ext z
  rw [Finset.mem_filter, Finset.mem_singleton, mem_graph]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    have eq : e i = (⟨j,hj⟩ : ↥V) := Subtype.ext hi
    have ei : i = e.symm ⟨j,hj⟩ := e.injective (eq.trans (e.apply_symm_apply _).symm)
    exact Prod.ext (congrArg Subtype.val ei) hi
  · rintro rfl
    exact ⟨⟨e.symm ⟨j,hj⟩, by simp⟩,rfl⟩

noncomputable def pieces {n : ℕ} (X : Board n) (U V : Shore n) : Finset (Board n) :=
  let good : Board n → Prop := fun W => W ⊆ X ∧
    (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
    (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1)
  @Finset.filter _ good (fun W => Classical.propDecidable (good W)) (U ×ˢ V).powerset

theorem mem_pieces {n : ℕ} (X : Board n) (U V : Shore n) (W : Board n) :
    W ∈ pieces X U V ↔ W ⊆ U ×ˢ V ∧ W ⊆ X ∧
      (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
      (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1) := by
  simp only [pieces, Finset.mem_filter, Finset.mem_powerset]

private theorem row_data {n : ℕ} {U V : Shore n} {W : Board n} (grid : W ⊆ U ×ˢ V)
    (rows : ∀ i ∈ U, (W.filter (fun z => z.1 = i)).card = 1) (i : ↥U) :
    ∃ z : Fin n × Fin n, z ∈ W ∧ z.1 = i.val ∧ z.2 ∈ V ∧
      ∀ x ∈ W, x.1 = i.val → x = z := by
  obtain ⟨z,eq⟩ := Finset.card_eq_one.mp (rows i.val i.property)
  have hz : z ∈ W.filter (fun x => x.1 = i.val) := eq.symm ▸ Finset.mem_singleton_self z
  obtain ⟨inside,src⟩ := Finset.mem_filter.mp hz
  refine ⟨z,inside,src,(Finset.mem_product.mp (grid inside)).2,?_⟩
  intro x hx hrow
  exact Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨hx,hrow⟩)

theorem graph_realize {n : ℕ} {U V : Shore n} {W : Board n} (grid : W ⊆ U ×ˢ V)
    (rows : ∀ i ∈ U, (W.filter (fun z => z.1 = i)).card = 1)
    (cols : ∀ j ∈ V, (W.filter (fun z => z.2 = j)).card = 1) :
    ∃ e : ↥U ≃ ↥V, graph U V e = W := by
  classical
  choose z hz src dst unique using row_data grid rows
  let f (i : ↥U) : ↥V := ⟨(z i).2,dst i⟩
  have column (j : ↥V) : ∃ x, x ∈ W ∧ x.2 = j.val ∧ ∀ y ∈ W, y.2 = j.val → y = x := by
    obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (cols j.val j.property)
    have hx : x ∈ W.filter (fun y => y.2 = j.val) := eq.symm ▸ Finset.mem_singleton_self x
    refine ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,?_⟩
    intro y hy hc
    exact Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨hy,hc⟩)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨x,_,_,one⟩ := column (f j)
    have h₁ : z i = x := one (z i) (hz i) (congrArg Subtype.val eq)
    have h₂ : z j = x := one (z j) (hz j) rfl
    exact Subtype.ext ((src i).symm.trans ((congrArg Prod.fst (h₁.trans h₂.symm)).trans (src j)))
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨x,hx,hy,_⟩ := column j
    let i : ↥U := ⟨x.1,(Finset.mem_product.mp (grid hx)).1⟩
    have eq : x = z i := unique i x hx rfl
    refine ⟨i,Subtype.ext ?_⟩
    exact (congrArg Prod.snd eq).symm.trans hy
  let e : ↥U ≃ ↥V := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨e,?_⟩
  ext x
  rw [mem_graph]
  constructor
  · rintro ⟨i,rfl⟩
    have eq : (i.val,(e i).val) = z i := Prod.ext (src i).symm rfl
    exact eq.symm ▸ hz i
  · intro hx
    let i : ↥U := ⟨x.1,(Finset.mem_product.mp (grid hx)).1⟩
    have eq : (i.val,(e i).val) = z i := Prod.ext (src i).symm rfl
    exact ⟨i,eq.trans (unique i x hx rfl).symm⟩

theorem graph_injective {n : ℕ} (U V : Shore n) : Function.Injective (graph U V) := by
  intro e f eq
  apply Equiv.ext
  intro i
  have hi : (i.val,(e i).val) ∈ graph U V f := eq ▸ (mem_graph e _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := (mem_graph f _).mp hi
  have ij : j = i := Subtype.ext (congrArg Prod.fst hj)
  subst j
  exact Subtype.ext (congrArg Prod.snd hj.symm)

noncomputable def graphEquiv {n : ℕ} (X : Board n) (U V : Shore n) :
    {e : ↥U ≃ ↥V // Fits X U V e} ≃ ↥(pieces X U V) := by
  classical
  let go (p : {e : ↥U ≃ ↥V // Fits X U V e}) : ↥(pieces X U V) :=
    ⟨graph U V p.val,(mem_pieces X U V _).mpr ⟨graph_grid p.val,(graph_fits p.val).mpr p.property,
      graph_rows p.val,graph_cols p.val⟩⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · intro a b eq
    exact Subtype.ext (graph_injective U V (congrArg Subtype.val eq))
  · intro W
    obtain ⟨grid,inX,rows,cols⟩ := (mem_pieces X U V W.val).mp W.property
    obtain ⟨e,eq⟩ := graph_realize grid rows cols
    exact ⟨⟨e,(graph_fits e).mp (eq.symm ▸ inX)⟩,Subtype.ext eq⟩

end Co61155Model
