import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26286

private theorem pickThird :
    ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide +kernel

private theorem onlyThird :
    ∀ u v w d : Fin 3, u ≠ v → u ≠ w → v ≠ w → d ≠ u → d ≠ v → d = w := by
  intro u v w d huv huw hvw hdu hdv
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  have hd := d.isLt
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have huw' : u.val ≠ w.val := fun h => huw (Fin.ext h)
  have hvw' : v.val ≠ w.val := fun h => hvw (Fin.ext h)
  have hdu' : d.val ≠ u.val := fun h => hdu (Fin.ext h)
  have hdv' : d.val ≠ v.val := fun h => hdv (Fin.ext h)
  apply Fin.ext
  omega

private theorem listThree :
    ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by
  decide +kernel

end PEqualNP.Outside.L_lib_26286

open PEqualNP.Outside.L_lib_26286 in
theorem PEqualNP.Outside.L_lib_26286 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE h
  subst E
  obtain ⟨col, hcol⟩ := h
  have edge0 : col 0 ≠ col 1 := hcol (0, 1) (by decide)
  have edge1 : col 0 ≠ col 4 := hcol (0, 4) (by decide)
  have edge2 : col 0 ≠ col 5 := hcol (0, 5) (by decide)
  have edge3 : col 1 ≠ col 4 := hcol (1, 4) (by decide)
  have edge4 : col 1 ≠ col 5 := hcol (1, 5) (by decide)
  have edge5 : col 2 ≠ col 3 := hcol (2, 3) (by decide)
  have edge6 : col 2 ≠ col 4 := hcol (2, 4) (by decide)
  have edge7 : col 2 ≠ col 7 := hcol (2, 7) (by decide)
  have edge8 : col 2 ≠ col 8 := hcol (2, 8) (by decide)
  have edge9 : col 3 ≠ col 5 := hcol (3, 5) (by decide)
  have edge10 : col 3 ≠ col 6 := hcol (3, 6) (by decide)
  have edge11 : col 3 ≠ col 8 := hcol (3, 8) (by decide)
  have edge12 : col 4 ≠ col 6 := hcol (4, 6) (by decide)
  have edge13 : col 5 ≠ col 7 := hcol (5, 7) (by decide)
  have edge14 : col 6 ≠ col 9 := hcol (6, 9) (by decide)
  have edge15 : col 7 ≠ col 9 := hcol (7, 9) (by decide)
  have edge16 : col 8 ≠ col 9 := hcol (8, 9) (by decide)
  obtain ⟨third, h02, h12⟩ := pickThird (col 0) (col 1) edge0
  have g0 : col 0 = col 0 := rfl
  have g1 : col 1 = col 1 := rfl
  have g4 : col 4 = third :=
    onlyThird (col 0) (col 1) (third) (col 4)
      edge0 h02 h12
      (fun eq => (edge1.symm) (eq.trans g0.symm))
      (fun eq => (edge3.symm) (eq.trans g1.symm))
  have g5 : col 5 = third :=
    onlyThird (col 0) (col 1) (third) (col 5)
      edge0 h02 h12
      (fun eq => (edge2.symm) (eq.trans g0.symm))
      (fun eq => (edge4.symm) (eq.trans g1.symm))
  rcases listThree (col 0) (col 1) third (col 2) edge0 h02 h12 with g2 | g2 | g2
  · have g3 : col 3 = col 1 :=
      onlyThird (col 0) (third) (col 1) (col 3)
        h02 edge0 (h12).symm
        (fun eq => (edge5.symm) (eq.trans g2.symm))
        (fun eq => (edge9) (eq.trans g5.symm))
    have g7 : col 7 = col 1 :=
      onlyThird (col 0) (third) (col 1) (col 7)
        h02 edge0 (h12).symm
        (fun eq => (edge7.symm) (eq.trans g2.symm))
        (fun eq => (edge13.symm) (eq.trans g5.symm))
    have g8 : col 8 = third :=
      onlyThird (col 0) (col 1) (third) (col 8)
        edge0 h02 h12
        (fun eq => (edge8.symm) (eq.trans g2.symm))
        (fun eq => (edge11.symm) (eq.trans g3.symm))
    have g6 : col 6 = col 0 :=
      onlyThird (col 1) (third) (col 0) (col 6)
        h12 (edge0).symm (h02).symm
        (fun eq => (edge10.symm) (eq.trans g3.symm))
        (fun eq => (edge12.symm) (eq.trans g4.symm))
    have g9 : col 9 = third :=
      onlyThird (col 0) (col 1) (third) (col 9)
        edge0 h02 h12
        (fun eq => (edge14.symm) (eq.trans g6.symm))
        (fun eq => (edge15.symm) (eq.trans g7.symm))
    exact (edge16) (g8.trans g9.symm)
  · have g3 : col 3 = col 0 :=
      onlyThird (col 1) (third) (col 0) (col 3)
        h12 (edge0).symm (h02).symm
        (fun eq => (edge5.symm) (eq.trans g2.symm))
        (fun eq => (edge9) (eq.trans g5.symm))
    have g7 : col 7 = col 0 :=
      onlyThird (col 1) (third) (col 0) (col 7)
        h12 (edge0).symm (h02).symm
        (fun eq => (edge7.symm) (eq.trans g2.symm))
        (fun eq => (edge13.symm) (eq.trans g5.symm))
    have g8 : col 8 = third :=
      onlyThird (col 0) (col 1) (third) (col 8)
        edge0 h02 h12
        (fun eq => (edge11.symm) (eq.trans g3.symm))
        (fun eq => (edge8.symm) (eq.trans g2.symm))
    have g6 : col 6 = col 1 :=
      onlyThird (col 0) (third) (col 1) (col 6)
        h02 edge0 (h12).symm
        (fun eq => (edge10.symm) (eq.trans g3.symm))
        (fun eq => (edge12.symm) (eq.trans g4.symm))
    have g9 : col 9 = third :=
      onlyThird (col 0) (col 1) (third) (col 9)
        edge0 h02 h12
        (fun eq => (edge15.symm) (eq.trans g7.symm))
        (fun eq => (edge14.symm) (eq.trans g6.symm))
    exact (edge16) (g8.trans g9.symm)
  · exact (edge6) (g2.trans g4.symm)
