import PEqualNP.Co3566Projection
namespace Co3566Lift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open CoAO3143Restriction CoCompile3456

/-- Realize the physical circuit on any parameter space, paying no more gates than the physical list. -/
theorem build_on_mono {n : Nat} {α : Type} (C : Circuit) (ao : Monotone2 C)
    (assignment : α → Rows n) (bank : List (Wire α))
    (rawIn : ∀ i : Fin n,(fun r => assignment r i)∈bank)
    (conIn : ∀ b,con b∈bank)
    (out : Wire α) (matchesOutput : ∀ r,circuitFun n C (assignment r)=out r) (nc : ¬Constant out) :
    ∃ k ys,Build bank k ys ∧ out∈ys ∧ k≤C.size := by
  let vars : List (Wire α) := List.ofFn (fun i : Fin n => fun r : α => assignment r i)
  let ws := circuitWires C.gates vars
  have value : ws.getD C.output (con false)=out := by
    funext r
    have measure := circuit_rows C.gates vars r
    have inputs : vars.map (fun w => w r) = List.ofFn (assignment r) := by
      simp only [vars,List.map_ofFn] <;> rfl
    rw [inputs] at measure
    have read : (ws.map (fun w => w r)).getD C.output false = ws.getD C.output (con false) r := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      cases ws[C.output]? <;> rfl
    rw [←read]
    change (circuitWires C.gates vars |>.map (fun w => w r)).getD C.output false=out r
    rw [measure]
    exact matchesOutput r
  have hit : out∈ws ∨ Constant out := by
    rw [←value]
    simp only [List.getD_eq_getElem?_getD]
    cases hw : ws[C.output]? with
    | none => exact Or.inr ⟨false,rfl⟩
    | some a => exact Or.inl (List.mem_of_getElem? hw)
  have legal g (hg : g∈C.gates) : (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 :=
    ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (ao g hg).1,(ao g hg).2⟩
  obtain ⟨k,S,len,cone,source⟩ := looseCone out C.gates vars legal hit
  have initial w (hw : w∈S) : cut id w∈bank := by
    rcases source w hw with h|⟨b,rfl⟩
    · obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
      exact eq ▸ rawIn i
    · exact conIn b
  obtain ⟨j,ys,built,member,price⟩ := projected cone id nc (Build.start (raw:=bank)) conIn initial
  refine ⟨j,ys,by simpa using built,member,?_⟩
  change j≤C.gates.length
  omega

theorem build_on {n : Nat} {α : Type} (C : Circuit) (ao : PEqualNP.TopForm.IsAO2 n C)
    (assignment : α → Rows n) (bank : List (Wire α))
    (rawIn : ∀ i : Fin n,(fun r => assignment r i)∈bank)
    (conIn : ∀ b,con b∈bank)
    (out : Wire α) (matchesOutput : ∀ r,circuitFun n C (assignment r)=out r) (nc : ¬Constant out) :
    ∃ k ys,Build bank k ys ∧ out∈ys ∧ k≤C.size := by
  have mono : Monotone2 C := fun g hg =>
    ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ao.1 g hg,(ao.2.2 g hg).le⟩
  exact build_on_mono C mono assignment bank rawIn conIn out matchesOutput nc

end Co3566Lift
