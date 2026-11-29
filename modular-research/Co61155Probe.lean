import PEqualNP.Co61155Factor
import PEqualNP.Co61155Outside

namespace Co61155Probe

open Co61155Model Co61155Cut Co61155Join Co61155Factor Finset

theorem compl_twice {n : ℕ} (U : Shore n) : complSet (complSet U) = U := by
  classical
  ext x
  simp [complSet]

private theorem forced {n : ℕ} (X Y W : Board n) (A B U V : Shore n)
    (hY : Y ∈ outerPieces Y A B (U,V))
    (full : W ∈ entire X Y A B) : W \ (A ×ˢ B) = Y := by
  classical
  let box := A ×ˢ B
  obtain ⟨grid,valid,Yrow,Ycol⟩ := (mem_pieces _ _ _ _).mp hY
  obtain ⟨_,allowed,Wrow,Wcol⟩ := (mem_pieces _ _ _ _).mp full
  have cutSub : W \ box ⊆ Y := by
    intro z hz
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp (allowed hw) with inner | outer
    · exact (hn (Finset.mem_inter.mp inner).2).elim
    · exact (Finset.mem_sdiff.mp outer).1
  apply Finset.Subset.antisymm cutSub
  intro z hz
  have rawSides := Finset.mem_product.mp (grid hz)
  have noBox : z ∉ box := (Finset.mem_sdiff.mp (valid hz)).2
  refine Finset.mem_sdiff.mpr ⟨?_,noBox⟩
  by_cases hA : z.1 ∈ A
  · have hB : z.2 ∉ B := fun yes => noBox (Finset.mem_product.mpr ⟨hA,yes⟩)
    obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (Wcol z.2 (Finset.mem_univ z.2))
    have hw : w ∈ W.filter (fun p => p.2 = z.2) := eq.symm ▸ Finset.mem_singleton_self w
    obtain ⟨inside,coord⟩ := Finset.mem_filter.mp hw
    have out : w ∉ box := fun yes => hB (coord ▸ (Finset.mem_product.mp yes).2)
    have eqw : w = z := same_line Prod.snd Y (Ycol z.2 rawSides.2)
      (cutSub (Finset.mem_sdiff.mpr ⟨inside,out⟩)) hz coord rfl
    exact eqw ▸ inside
  · obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (Wrow z.1 (Finset.mem_univ z.1))
    have hw : w ∈ W.filter (fun p => p.1 = z.1) := eq.symm ▸ Finset.mem_singleton_self w
    obtain ⟨inside,coord⟩ := Finset.mem_filter.mp hw
    have out : w ∉ box := fun yes => hA (coord ▸ (Finset.mem_product.mp yes).1)
    have eqw : w = z := same_line Prod.fst Y (Yrow z.1 rawSides.1)
      (cutSub (Finset.mem_sdiff.mpr ⟨inside,out⟩)) hz coord rfl
    exact eqw ▸ inside

theorem probes {n : ℕ} (A B U V : Shore n) (good : Admissible A B U V) :
    ∃ Y : Board n, Disjoint Y (A ×ˢ B) ∧ ∀ X, (entire X Y A B).card = (pieces X U V).card := by
  classical
  obtain ⟨e,avoids⟩ := Co61155Outside.exists_outside A B U V good.1 good.2.1 good.2.2.1 good.2.2.2
  let Y := graph (complSet U) (complSet V) e
  have safe (z : Fin n × Fin n) (hz : z ∈ Y) : z ∉ A ×ˢ B := by
    obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
    exact fun hb => avoids i (Finset.mem_product.mp hb)
  have hy : Y ∈ outerPieces Y A B (U,V) :=
    (mem_pieces _ _ _ _).mpr ⟨graph_grid e,fun _ hz => Finset.mem_sdiff.mpr ⟨hz,safe _ hz⟩,
      graph_rows e,graph_cols e⟩
  have syR : Y.image Prod.fst = complSet U := filled_image Prod.fst Y _
      (fun _ hz => (Finset.mem_product.mp (graph_grid e hz)).1) (graph_rows e)
  have syC : Y.image Prod.snd = complSet V := filled_image Prod.snd Y _
      (fun _ hz => (Finset.mem_product.mp (graph_grid e hz)).2) (graph_cols e)
  refine ⟨Y,Finset.disjoint_left.mpr safe,?_⟩
  intro X
  let block := A ×ˢ B
  apply Finset.card_bij' (fun W _ => W ∩ block) (fun I _ => I ∪ Y)
  · intro W hw
    have split := divide X Y W A B hw
    dsimp only at split
    have YW : W \ block = Y := forced X Y W A B U V hy hw
    obtain ⟨_,_,Wr,Wc⟩ := (mem_pieces _ _ _ _).mp hw
    have rowSplit : (W \ block).image Prod.fst = complSet ((W ∩ block).image Prod.fst) :=
      side_partition Prod.fst W block (fun j => Wr j (Finset.mem_univ _))
    have colSplit : (W \ block).image Prod.snd = complSet ((W ∩ block).image Prod.snd) :=
      side_partition Prod.snd W block (fun j => Wc j (Finset.mem_univ _))
    rw [YW,syR] at rowSplit
    rw [YW,syC] at colSplit
    have rowKey : (W ∩ block).image Prod.fst = U := by
      have eq := congrArg complSet rowSplit.symm
      simpa only [compl_twice] using eq
    have colKey : (W ∩ block).image Prod.snd = V := by
      have eq := congrArg complSet colSplit.symm
      simpa only [compl_twice] using eq
    have key : keys W A B = (U,V) := Prod.ext rowKey colKey
    rw [key] at split
    exact split.2.1
  · intro I hi
    exact (join X Y I Y A B U V good.1 good.2.1 hi hy).1
  · intro W hw
    have YW : W \ block = Y := forced X Y W A B U V hy hw
    rw [← YW]
    ext z
    by_cases hz : z ∈ block <;> simp [hz]
  · intro I hi
    exact (join X Y I Y A B U V good.1 good.2.1 hi hy).2.1

end Co61155Probe
