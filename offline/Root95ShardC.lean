import PEqualNP.Outside.Root95ShardB

theorem PEqualNP.Outside.Root95ShardC :
∀ zs : List Nat, zs.length ≤ 9 →
  ¬ PEqualNP.Outside.V_meta_124744__k14_aux.livePorNB
      (PEqualNP.Outside.V_meta_124744__k14_aux.bopM 68719476735) (PEqualNP.Outside.V_meta_124744__k14_aux.uopM 68719476735)
      5551942363 true 4363141439 zs ([4363141439, 67645734912, 1091039297, 4032, 16515072, 1056964608, 2181570690, 8726282760, 17452565520, 34905131040] : List Nat).toFinset :=
  PEqualNP.Outside.Root95ShardB

#eval show IO Unit from do
  let a ← IO.FS.readBinFile ".lake/build/lib/lean/PEqualNP/Outside/Root95ShardA.olean"
  let b ← IO.FS.readBinFile ".lake/build/lib/lean/PEqualNP/Outside/Root95ShardB.olean"
  IO.println s!"SHARD_OLEAN_BYTES Root95ShardA {a.size}"
  IO.println s!"SHARD_OLEAN_BYTES Root95ShardB {b.size}"
