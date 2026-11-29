import PEqualNP.Co3566Lift
import PEqualNP.Co3566LeafCover
import PEqualNP.Outside.L_meta_5355

namespace Co3566Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.MetaComplexity.CoverPromise CoCompile3456 CoAO3143Restriction

/-- The published upper bound gives exact two-pin gates at the same price on every nonempty residual. -/
theorem upper {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (c : IsVertexCover G V) (rem : ∃ i j,G.Adj i j) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ circuitFun n D=graphFun G ∅ ∧
      D.size≤G.edgeSet.ncard+V.card-1 := by
  classical
  obtain ⟨A,mono,eq,size,_⟩ := PEqualNP.Outside.L_meta_5355 n G V c
  obtain ⟨i,j,adj⟩ := rem
  have nc : ¬Constant (graphFun G ∅) := by
    rintro ⟨b,h⟩
    have off : graphFun G ∅ (fun _ => false)=false := by simp [graphFun]
    have on : graphFun G ∅ (fun _ => true)=true := by simp [graphFun,show ∃ i j,G.Adj i j from ⟨i,j,adj⟩]
    have all := (congrFun h (fun _ => true)).trans (congrFun h (fun _ => false)).symm
    rw [on,off] at all
    contradiction
  have vars (i : Fin n) : (fun r : Rows n => r i)∈free n :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have cs (b : Bool) : con b∈free n := by cases b <;> simp [free]
  obtain ⟨k,ws,build,hit,bound⟩ := Co3566Lift.build_on_mono A mono id (free n) vars cs _
    (fun r => congrFun eq r) nc
  obtain ⟨D,ok,ds,de⟩ := Co3566Projection.compileExact build hit nc
  exact ⟨D,ok,de,ds.trans (bound.trans size)⟩

end Co3566Upper
