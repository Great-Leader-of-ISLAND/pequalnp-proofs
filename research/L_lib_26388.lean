import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26388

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

end PEqualNP.Outside.L_lib_26388

open PEqualNP.Outside.L_lib_26388 in
theorem PEqualNP.Outside.L_lib_26388 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 3), (2, 8), (3, 7), (3, 8), (3, 9), (4, 5), (4, 10), (5, 10), (6, 9), (6, 10), (7, 8), (7, 11), (7, 12), (9, 11), (10, 12), (11, 12)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE h
  subst E
  obtain ⟨col, hcol⟩ := h
  have edge0 : col 0 ≠ col 1 := hcol (0, 1) (by decide)
  have edge1 : col 0 ≠ col 2 := hcol (0, 2) (by decide)
  have edge2 : col 0 ≠ col 3 := hcol (0, 3) (by decide)
  have edge3 : col 0 ≠ col 4 := hcol (0, 4) (by decide)
  have edge4 : col 0 ≠ col 5 := hcol (0, 5) (by decide)
  have edge5 : col 1 ≠ col 6 := hcol (1, 6) (by decide)
  have edge6 : col 1 ≠ col 7 := hcol (1, 7) (by decide)
  have edge7 : col 2 ≠ col 3 := hcol (2, 3) (by decide)
  have edge8 : col 2 ≠ col 8 := hcol (2, 8) (by decide)
  have edge9 : col 3 ≠ col 7 := hcol (3, 7) (by decide)
  have edge10 : col 3 ≠ col 8 := hcol (3, 8) (by decide)
  have edge11 : col 3 ≠ col 9 := hcol (3, 9) (by decide)
  have edge12 : col 4 ≠ col 5 := hcol (4, 5) (by decide)
  have edge13 : col 4 ≠ col 10 := hcol (4, 10) (by decide)
  have edge14 : col 5 ≠ col 10 := hcol (5, 10) (by decide)
  have edge15 : col 6 ≠ col 9 := hcol (6, 9) (by decide)
  have edge16 : col 6 ≠ col 10 := hcol (6, 10) (by decide)
  have edge17 : col 7 ≠ col 8 := hcol (7, 8) (by decide)
  have edge18 : col 7 ≠ col 11 := hcol (7, 11) (by decide)
  have edge19 : col 7 ≠ col 12 := hcol (7, 12) (by decide)
  have edge20 : col 9 ≠ col 11 := hcol (9, 11) (by decide)
  have edge21 : col 10 ≠ col 12 := hcol (10, 12) (by decide)
  have edge22 : col 11 ≠ col 12 := hcol (11, 12) (by decide)
  obtain ⟨third, h02, h12⟩ := pickThird (col 0) (col 2) edge1
  have g0 : col 0 = col 0 := rfl
  have g2 : col 2 = col 2 := rfl
  have g3 : col 3 = third :=
    onlyThird (col 0) (col 2) (third) (col 3)
      edge1 h02 h12
      (fun eq => (edge2.symm) (eq.trans g0.symm))
      (fun eq => (edge7.symm) (eq.trans g2.symm))
  have g8 : col 8 = col 0 :=
    onlyThird (col 2) (third) (col 0) (col 8)
      h12 (edge1).symm (h02).symm
      (fun eq => (edge8.symm) (eq.trans g2.symm))
      (fun eq => (edge10.symm) (eq.trans g3.symm))
  have g7 : col 7 = col 2 :=
    onlyThird (col 0) (third) (col 2) (col 7)
      h02 edge1 (h12).symm
      (fun eq => (edge17) (eq.trans g8.symm))
      (fun eq => (edge9.symm) (eq.trans g3.symm))
  have g1 : col 1 = third :=
    onlyThird (col 0) (col 2) (third) (col 1)
      edge1 h02 h12
      (fun eq => (edge0.symm) (eq.trans g0.symm))
      (fun eq => (edge6) (eq.trans g7.symm))
  rcases listThree (col 0) (col 2) third (col 4) edge1 h02 h12 with g4 | g4 | g4
  · exact (edge3) (g0.trans g4.symm)
  · have g5 : col 5 = third :=
      onlyThird (col 0) (col 2) (third) (col 5)
        edge1 h02 h12
        (fun eq => (edge4.symm) (eq.trans g0.symm))
        (fun eq => (edge12.symm) (eq.trans g4.symm))
    have g10 : col 10 = col 0 :=
      onlyThird (col 2) (third) (col 0) (col 10)
        h12 (edge1).symm (h02).symm
        (fun eq => (edge13.symm) (eq.trans g4.symm))
        (fun eq => (edge14.symm) (eq.trans g5.symm))
    have g6 : col 6 = col 2 :=
      onlyThird (col 0) (third) (col 2) (col 6)
        h02 edge1 (h12).symm
        (fun eq => (edge16) (eq.trans g10.symm))
        (fun eq => (edge5.symm) (eq.trans g1.symm))
    have g9 : col 9 = col 0 :=
      onlyThird (col 2) (third) (col 0) (col 9)
        h12 (edge1).symm (h02).symm
        (fun eq => (edge15.symm) (eq.trans g6.symm))
        (fun eq => (edge11.symm) (eq.trans g3.symm))
    have g11 : col 11 = third :=
      onlyThird (col 0) (col 2) (third) (col 11)
        edge1 h02 h12
        (fun eq => (edge20.symm) (eq.trans g9.symm))
        (fun eq => (edge18.symm) (eq.trans g7.symm))
    have g12 : col 12 = third :=
      onlyThird (col 0) (col 2) (third) (col 12)
        edge1 h02 h12
        (fun eq => (edge21.symm) (eq.trans g10.symm))
        (fun eq => (edge19.symm) (eq.trans g7.symm))
    exact (edge22) (g11.trans g12.symm)
  · have g5 : col 5 = col 2 :=
      onlyThird (col 0) (third) (col 2) (col 5)
        h02 edge1 (h12).symm
        (fun eq => (edge4.symm) (eq.trans g0.symm))
        (fun eq => (edge12.symm) (eq.trans g4.symm))
    have g10 : col 10 = col 0 :=
      onlyThird (col 2) (third) (col 0) (col 10)
        h12 (edge1).symm (h02).symm
        (fun eq => (edge14.symm) (eq.trans g5.symm))
        (fun eq => (edge13.symm) (eq.trans g4.symm))
    have g6 : col 6 = col 2 :=
      onlyThird (col 0) (third) (col 2) (col 6)
        h02 edge1 (h12).symm
        (fun eq => (edge16) (eq.trans g10.symm))
        (fun eq => (edge5.symm) (eq.trans g1.symm))
    have g9 : col 9 = col 0 :=
      onlyThird (col 2) (third) (col 0) (col 9)
        h12 (edge1).symm (h02).symm
        (fun eq => (edge15.symm) (eq.trans g6.symm))
        (fun eq => (edge11.symm) (eq.trans g3.symm))
    have g11 : col 11 = third :=
      onlyThird (col 0) (col 2) (third) (col 11)
        edge1 h02 h12
        (fun eq => (edge20.symm) (eq.trans g9.symm))
        (fun eq => (edge18.symm) (eq.trans g7.symm))
    have g12 : col 12 = third :=
      onlyThird (col 0) (col 2) (third) (col 12)
        edge1 h02 h12
        (fun eq => (edge21.symm) (eq.trans g10.symm))
        (fun eq => (edge19.symm) (eq.trans g7.symm))
    exact (edge22) (g11.trans g12.symm)
