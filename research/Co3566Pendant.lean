import PEqualNP.Co3566Lift
import PEqualNP.CoChoice3456

namespace Co3566Pendant
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CoAO3143Restriction CoCompile3456 CoChoice3456

def mid (n : Nat) : List (Wire (Rows n × Bool)) := CoChoice3456.inner :: (free n).map (cut Prod.fst)
def inputs (n : Nat) : List (Wire ((Rows n × Bool) × Bool)) := leaf :: (mid n).map (cut Prod.fst)
def assign {n} (x y : Fin n) (u : (Rows n × Bool) × Bool) : Rows n :=
  fun i => if i=x then u.1.2 else if i=y then u.2 else u.1.1 i

private theorem midEntry {n} (w : Wire (Rows n)) (hw : w∈free n) : cut Prod.fst w∈mid n :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
private theorem inputEntry {n} (w : Wire (Rows n × Bool)) (hw : w∈mid n) : cut Prod.fst w∈inputs n :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
private theorem freeConst (n) (b : Bool) : con b∈free n := by cases b <;> simp [free]

/-- On replacing the two pendant coordinates by parameters, a neighbourhood
    of the form K OR (x AND (r OR y)) admits the three-gate physical saving. -/
theorem contract {n} (C : Circuit) (ao : PEqualNP.TopForm.IsAO2 n C) (x y : Fin n)
    (K attach : Wire (Rows n)) (a r t : Rows n) (ka : K a=false) (aa : attach a=false)
    (kr : K r=false) (ar : attach r=true) (kt : K t=true)
    (spec : ∀ u,circuitFun n C (assign x y u)=pendant K attach u) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ circuitFun n D=K ∧ D.size+3≤C.size := by
  have kn : ¬Constant K := by
    rintro ⟨b,h⟩
    have eq : K a=K t := (congrFun h a).trans (congrFun h t).symm
    rw [ka,kt] at eq
    contradiction
  have fnc : ¬Constant (pendant K attach) := by
    rintro ⟨b,h⟩
    apply kn
    exact ⟨b,by funext v; simpa [pendant,path,con] using congrFun h ((v,false),false)⟩
  have mc (b : Bool) : con b∈mid n := midEntry (con b) (freeConst n b)
  have raw (i : Fin n) : (fun u => assign x y u i) ∈ inputs n := by
    by_cases ix : i = x
    · have eq : (fun u => assign x y u i) = cut Prod.fst CoChoice3456.inner := by
        funext u
        simp [assign, ix, cut, CoChoice3456.inner]
      rw [eq]
      exact inputEntry _ (List.mem_cons_self : CoChoice3456.inner ∈ mid n)
    by_cases iy : i = y
    · have yx : y ≠ x := fun h => ix (iy.trans h)
      have eq : (fun u => assign x y u i) = leaf := by
        funext u
        simp [assign, iy, yx, leaf]
      rw [eq]
      exact List.mem_cons_self
    have first : var i ∈ free n :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have eq : (fun u => assign x y u i) = cut Prod.fst (cut Prod.fst (var i)) := by
      funext u
      simp [assign, ix, iy, cut, var]
    rw [eq]
    exact inputEntry _ (midEntry _ first)
  obtain ⟨k,ys,build,hit,size⟩ := Co3566Lift.build_on C ao (assign x y) (inputs n) raw
    (fun b => inputEntry (con b) (mc b)) _ spec fnc
  have source w (hw : w∈inputs n) : w=leaf ∨ stable setLeaf w := by
    rcases List.mem_cons.mp hw with h|h
    · exact Or.inl h
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact Or.inr rfl
  have project1 b w (hw : w∈inputs n) : cut (setLeaf b) w∈mid n := by
    rcases List.mem_cons.mp hw with rfl|h
    · exact mc b
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact hv
  have middle w (hw : w∈mid n) : w=CoChoice3456.inner ∨ stable setInner w := by
    rcases List.mem_cons.mp hw with h|h
    · exact Or.inl h
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact Or.inr rfl
  have project2 w (hw : w∈mid n) : cut (setInner false) w∈free n := by
    rcases List.mem_cons.mp hw with rfl|h
    · exact freeConst n false
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact hv
  obtain ⟨m,ws,built,haveK,saved⟩ :=
    pendantReplay K attach ka aa kr ar kt build source hit (mid n) (free n)
      mc (freeConst n) project1 middle project2
  obtain ⟨D,hd,price,rep⟩ := Co3566Projection.compileExact built haveK kn
  exact ⟨D,hd,rep,by omega⟩

end Co3566Pendant
