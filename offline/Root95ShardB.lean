import PEqualNP.Outside.Root95ShardA

namespace PEqualNP.Outside.Root95ShardParent

open PEqualNP.Outside.V_meta_124744__k14_aux PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782 PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay

def fixed19839 : StB := ⟨true, 10907853450, 0, [10907853450, 4363141439, 67645734912, 1091039297, 4032, 16515072, 1056964608, 17452565520, 34905131040].map (mkW rootPairs [])⟩


def row19839 : Row := ⟨8, fixed19839, [120, 124]⟩

theorem edges19839 : children row19839 = [PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.fixed120, PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.fixed124] := by
  decide +kernel

theorem refuted19839 : Refuted 8 fixed19839 := by
  exact expand_refuted (r := row19839) (by decide +kernel) (by decide +kernel) (by
    intro c hc
    rw [edges19839] at hc
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact liftClosed PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.closed120
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact liftClosed PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.closed124
    · simp at hc)

def fixed21135 : StB := ⟨true, 4363141439, 0, [4363141439, 67645734912, 1091039297, 4032, 16515072, 1056964608, 2181570690, 8726282760, 17452565520, 34905131040].map (mkW rootPairs [])⟩


def row21135 : Row := ⟨9, fixed21135, [121, 122, 123, 19839]⟩

theorem edges21135 : children row21135 = [PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.fixed121, PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.fixed122, PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.fixed123, fixed19839] := by
  decide +kernel

theorem refuted21135 : Refuted 9 fixed21135 := by
  exact expand_refuted (r := row21135) (by decide +kernel) (by decide +kernel) (by
    intro c hc
    rw [edges21135] at hc
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact liftClosed PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.closed121
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact liftClosed PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.closed122
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact liftClosed PEqualNP.Outside.V_meta_124744__k14_aux.IndependentBranch124782.JointReplay.closed123
    rcases List.mem_cons.mp hc with h | hc
    · rw [h]; exact refuted19839
    · simp at hc)

theorem root_closed : Closed 9 fixed21135 :=
  closeFromRefuted refuted21135 (by decide +kernel) (by decide +kernel) rfl

end PEqualNP.Outside.Root95ShardParent

theorem PEqualNP.Outside.Root95ShardB :
∀ zs : List Nat, zs.length ≤ 9 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
      (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
      5551942363 true 4363141439 zs ([4363141439, 67645734912, 1091039297, 4032, 16515072, 1056964608, 2181570690, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by
  have hstock : (PEqualNP.Outside.Root95ShardParent.fixed21135.ws.map PEqualNP.Outside.V_meta_124744__k14_aux.W.tt).toFinset = ([4363141439, 67645734912, 1091039297, 4032, 16515072, 1056964608, 2181570690, 8726282760, 17452565520, 34905131040] : List Nat).toFinset := by decide +kernel
  intro zs hlen
  rw [← hstock]
  exact PEqualNP.Outside.Root95ShardParent.root_closed zs hlen

#print PEqualNP.Outside.Root95ShardParent.refuted19839

#print PEqualNP.Outside.Root95ShardParent.refuted21135

#print axioms PEqualNP.Outside.Root95ShardB
