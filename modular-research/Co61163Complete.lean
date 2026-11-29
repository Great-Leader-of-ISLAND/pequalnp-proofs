import PEqualNP.Co61155Model

namespace Co61163Complete

open Finset Co61155Model

noncomputable def extensions {n : ℕ} (D S : Board n) (A B : Shore n) :
    Finset (↥A ≃ ↥B) := by
  classical
  exact univ.filter (fun e => S ⊆ graph A B e ∩ D)

@[simp] theorem mem_extensions {n : ℕ} {D S : Board n} {A B : Shore n}
    (e : ↥A ≃ ↥B) : e ∈ extensions D S A B ↔ S ⊆ graph A B e ∩ D := by
  classical
  simp [extensions]

-- The two permutation counts below adapt PEqualNP/Gct/Helpers/PermCount.lean.
private theorem card_perm_fix {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = x)).card =
      (Fintype.card α - s.card).factorial := by
  classical
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun a : α => a ∉ s)
  have to_sub : (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = x)).card =
      Fintype.card {f : Equiv.Perm α // ∀ a, ¬ (a ∉ s) → f a = a} := by
    rw [Fintype.card_subtype]
    congr 1
    ext σ
    simp
  rw [to_sub, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_coe]

private theorem card_perm_agree {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α) (hf : Set.InjOn f s) :
    (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = f x)).card =
      (Fintype.card α - s.card).factorial := by
  classical
  let e : {x // x ∈ s} ≃ {x // x ∈ s.image f} :=
    Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f x.2⟩)
      ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨x,hx,hxy⟩ := mem_image.mp y.2
        exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩⟩
  let τ : Equiv.Perm α := e.extendSubtype
  have hτ : ∀ x ∈ s, τ x = f x := fun x hx => by
    simp only [τ, Equiv.extendSubtype_apply_of_mem e x hx]
    rfl
  rw [← card_perm_fix s]
  refine card_bij' (fun σ _ => τ⁻¹ * σ) (fun ρ _ => τ * ρ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro x hx
    rw [Equiv.Perm.mul_apply, hσ x hx, ← hτ x hx]
    simp
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    intro x hx
    rw [Equiv.Perm.mul_apply, hρ x hx, hτ x hx]
  · intro σ _
    simp
  · intro ρ _
    simp

private theorem contained_iff {n : ℕ} {A B U V : Shore n}
    (uA : U ⊆ A) (e : ↥U ≃ ↥V) (q : ↥A ≃ ↥B) :
    graph U V e ⊆ graph A B q ↔
      ∀ i : ↥U, (q ⟨i.val,uA i.property⟩).val = (e i).val := by
  constructor
  · intro h i
    have hm := h ((mem_graph e (i.val,(e i).val)).mpr ⟨i,rfl⟩)
    obtain ⟨j,eq⟩ := (mem_graph q _).mp hm
    have jEq : j = (⟨i.val,uA i.property⟩ : ↥A) := Subtype.ext (congrArg Prod.fst eq)
    rw [← jEq]
    exact congrArg Prod.snd eq
  · intro h z hz
    obtain ⟨i,rfl⟩ := (mem_graph e _).mp hz
    exact (mem_graph q _).mpr ⟨⟨i.val,uA i.property⟩,Prod.ext rfl (h i)⟩

theorem extensions_card {n : ℕ} {D S : Board n} {A B U V : Shore n}
    (same : A.card = B.card) (uA : U ⊆ A) (vB : V ⊆ B)
    (hS : S ∈ pieces D U V) : (extensions D S A B).card = (A.card-U.card).factorial := by
  classical
  obtain ⟨grid,inD,rows,cols⟩ := (mem_pieces D U V S).mp hS
  obtain ⟨e,rfl⟩ := graph_realize grid rows cols
  let bToA : ↥B ≃ ↥A := Fintype.equivOfCardEq (by simpa using same.symm)
  let rowsIn : Finset ↥A := univ.filter (fun x => x.val ∈ U)
  let f (x : ↥A) : ↥A := if h : x.val ∈ U then
      bToA ⟨(e ⟨x.val,h⟩).val,vB (e ⟨x.val,h⟩).property⟩ else x
  have hf : Set.InjOn f rowsIn := by
    intro x hx y hy eq
    have hx' : x.val ∈ U := (mem_filter.mp hx).2
    have hy' : y.val ∈ U := (mem_filter.mp hy).2
    simp only [f,dite_eq_left hx',dite_eq_left hy'] at eq
    have ep : e ⟨x.val,hx'⟩ = e ⟨y.val,hy'⟩ :=
      Subtype.ext (congrArg (fun j : ↥B => j.val) (bToA.injective eq))
    exact Subtype.ext (congrArg (fun j : ↥U => j.val) (e.injective ep))
  have rowcard : rowsIn.card = U.card := by
    let bij : ↥U ≃ ↥rowsIn :=
      { toFun := fun i => ⟨⟨i.val,uA i.property⟩,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
        invFun := fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩
        left_inv := fun i => Subtype.ext rfl
        right_inv := fun i => Subtype.ext (Subtype.ext rfl) }
    simpa using (Fintype.card_congr bij).symm
  have correspondence (q : ↥A ≃ ↥B) :
     q ∈ extensions D (graph U V e) A B ↔ ∀ x ∈ rowsIn, q.trans bToA x = f x := by
    rw [mem_extensions]
    have decompose : graph U V e ⊆ graph A B q ∩ D ↔ graph U V e ⊆ graph A B q := by
      constructor
      · intro h z hz
        exact (mem_inter.mp (h hz)).1
      · intro h z hz
        exact mem_inter.mpr ⟨h hz,inD hz⟩
    rw [decompose,contained_iff uA]
    constructor
    · intro h x hx
      have hx' : x.val ∈ U := (mem_filter.mp hx).2
      have hxValue : (q x).val = (e ⟨x.val,hx'⟩).val := h ⟨x.val,hx'⟩
      simp only [Equiv.trans_apply,f,dite_eq_left hx']
      exact congrArg bToA (Subtype.ext hxValue)
    · intro h i
      let x : ↥A := ⟨i.val,uA i.property⟩
      have hx : x ∈ rowsIn := mem_filter.mpr ⟨mem_univ _,i.property⟩
      have hxU : x.val ∈ U := i.property
      have eq := h x hx
      simp only [Equiv.trans_apply,f,dite_eq_left hxU] at eq
      exact congrArg (fun j : ↥B => j.val) (bToA.injective eq)
  have eqCard : (extensions D (graph U V e) A B).card =
       (univ.filter (fun σ : Equiv.Perm ↥A => ∀ x ∈ rowsIn, σ x = f x)).card := by
    refine card_bij' (fun q _ => q.trans bToA) (fun σ _ => σ.trans bToA.symm) ?_ ?_ ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨mem_univ _,(correspondence q).mp hq⟩
    · intro σ hσ
      apply (correspondence (σ.trans bToA.symm)).mpr
      intro x hx
      simpa using (mem_filter.mp hσ).2 x hx
    · intro q _
      apply Equiv.ext
      intro x
      simp
    · intro σ _
      apply Equiv.ext
      intro x
      simp
  rw [eqCard,card_perm_agree rowsIn f hf,Fintype.card_coe,rowcard]

theorem exists_pieces_of_extensions {n : ℕ} {D S : Board n} {A B : Shore n}
    (e : ↥A ≃ ↥B) (he : e ∈ extensions D S A B) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = V.card ∧ S ∈ pieces D U V := by
  classical
  let U : Shore n := S.image Prod.fst
  let V : Shore n := S.image Prod.snd
  have grid : S ⊆ U ×ˢ V := fun _ h => mem_product.mpr
    ⟨mem_image_of_mem Prod.fst h,mem_image_of_mem Prod.snd h⟩
  have he' := (mem_extensions e).mp he
  have inGraph : S ⊆ graph A B e := fun _ h => (mem_inter.mp (he' h)).1
  have inD : S ⊆ D := fun _ h => (mem_inter.mp (he' h)).2
  have uA : U ⊆ A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (graph_grid e (inGraph hz))).1
  have vB : V ⊆ B := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (mem_product.mp (graph_grid e (inGraph hz))).2
  have rows : ∀ i ∈ U, (S.filter (fun z => z.1 = i)).card = 1 := by
    intro i hi
    obtain ⟨z,hz,zi⟩ := mem_image.mp hi
    apply card_eq_one.mpr
    refine ⟨z,?_⟩
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · intro hw
      obtain ⟨a,ha⟩ := (mem_graph e w).mp (inGraph hw.1)
      obtain ⟨b,hb⟩ := (mem_graph e z).mp (inGraph hz)
      have eq : a = b := Subtype.ext ((congrArg Prod.fst ha).trans
        (hw.2.trans (zi.symm.trans (congrArg Prod.fst hb).symm)))
      exact ha.symm.trans (eq ▸ hb)
    · rintro rfl
      exact ⟨hz,zi⟩
  have cols : ∀ j ∈ V, (S.filter (fun z => z.2 = j)).card = 1 := by
    intro j hj
    obtain ⟨z,hz,zj⟩ := mem_image.mp hj
    apply card_eq_one.mpr
    refine ⟨z,?_⟩
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · intro hw
      obtain ⟨a,ha⟩ := (mem_graph e w).mp (inGraph hw.1)
      obtain ⟨b,hb⟩ := (mem_graph e z).mp (inGraph hz)
      have eq : a = b := e.injective (Subtype.ext ((congrArg Prod.snd ha).trans
        (hw.2.trans (zj.symm.trans (congrArg Prod.snd hb).symm))))
      exact ha.symm.trans (eq ▸ hb)
    · rintro rfl
      exact ⟨hz,zj⟩
  obtain ⟨q,_⟩ := graph_realize grid rows cols
  exact ⟨U,uA,V,vB,by simpa using Fintype.card_congr q,
    (mem_pieces D U V S).mpr ⟨grid,inD,rows,cols⟩⟩

end Co61163Complete
