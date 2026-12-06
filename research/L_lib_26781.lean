import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26781 :
let N : List (List ℕ) := [[1, 2, 4, 6], [2, 3], [1, 3], [1, 2, 4, 5, 7], [1, 7], [0, 1, 2, 3], [4, 7], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let G : List (List ℕ) := [[1, 2, 4, 6], [2, 3], [1, 3], [1, 2, 4, 5, 7], [1, 7], [0, 1, 2, 3], [4, 7], [1, 2]]
  let Seen (f : ℕ → ℕ) (v : ℕ) : Prop := ∃ i, f i = v
  have noMeeting (v : ℕ) (hp : Seen p v) (hq : Seen q v) : False := by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    exact hdisj i j (hi.trans hj.symm)
  have advance (f : ℕ → ℕ) (step : ∀ i, f (i + 1) ∈ G.getD (f i) [])
      (v : ℕ) (atVertex : Seen f v) : ∃ w, w ∈ G.getD v [] ∧ Seen f w := by
    obtain ⟨i, hi⟩ := atVertex
    have edge := step i
    rw [hi] at edge
    exact ⟨f (i + 1), edge, ⟨i + 1, rfl⟩⟩
  have pStart : Seen p 0 := ⟨0, hp0⟩
  have qStart : Seen q 7 := ⟨0, hq0⟩
  have node_0 (pv1 : Seen p 1) (qv1 : Seen q 1) : False := by
    exact noMeeting 1 pv1 qv1
  have node_1 (pv2 : Seen p 2) (qv2 : Seen q 2) : False := by
    exact noMeeting 2 pv2 qv2
  have node_2 (pv7 : Seen p 7) (qv7 : Seen q 7) : False := by
    exact noMeeting 7 pv7 qv7
  have node_3 (pv4 : Seen p 4) (qv1 : Seen q 1) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 4 pv4
    change nextVertex ∈ ([1, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_0 found qv1
    · subst nextVertex
      exact node_2 found qv7
  have node_4 (pv6 : Seen p 6) (qv1 : Seen q 1) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 6 pv6
    change nextVertex ∈ ([4, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_3 found qv1 qv7
    · subst nextVertex
      exact node_2 found qv7
  have node_5 (pv0 : Seen p 0) (qv1 : Seen q 1) (qv2 : Seen q 2) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 0 pv0
    change nextVertex ∈ ([1, 2, 4, 6] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal | equal
    · subst nextVertex
      exact node_0 found qv1
    · subst nextVertex
      exact node_1 found qv2
    · subst nextVertex
      exact node_3 found qv1 qv7
    · subst nextVertex
      exact node_4 found qv1 qv7
  have node_6 (pv3 : Seen p 3) (qv3 : Seen q 3) : False := by
    exact noMeeting 3 pv3 qv3
  have node_7 (pv2 : Seen p 2) (qv1 : Seen q 1) (qv3 : Seen q 3) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 2 pv2
    change nextVertex ∈ ([1, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_0 found qv1
    · subst nextVertex
      exact node_6 found qv3
  have node_8 (pv0 : Seen p 0) (qv1 : Seen q 1) (qv3 : Seen q 3) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 0 pv0
    change nextVertex ∈ ([1, 2, 4, 6] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal | equal
    · subst nextVertex
      exact node_0 found qv1
    · subst nextVertex
      exact node_7 found qv1 qv3
    · subst nextVertex
      exact node_3 found qv1 qv7
    · subst nextVertex
      exact node_4 found qv1 qv7
  have node_9 (pv0 : Seen p 0) (qv1 : Seen q 1) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 1 qv1
    change nextVertex ∈ ([2, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_5 pv0 qv1 found qv7
    · subst nextVertex
      exact node_8 pv0 qv1 found qv7
  have node_10 (pv1 : Seen p 1) (qv2 : Seen q 2) (qv3 : Seen q 3) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 1 pv1
    change nextVertex ∈ ([2, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_1 found qv2
    · subst nextVertex
      exact node_6 found qv3
  have node_11 (pv4 : Seen p 4) (qv2 : Seen q 2) (qv3 : Seen q 3) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 4 pv4
    change nextVertex ∈ ([1, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_10 found qv2 qv3
    · subst nextVertex
      exact node_2 found qv7
  have node_12 (pv6 : Seen p 6) (qv2 : Seen q 2) (qv3 : Seen q 3) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 6 pv6
    change nextVertex ∈ ([4, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_11 found qv2 qv3 qv7
    · subst nextVertex
      exact node_2 found qv7
  have node_13 (pv0 : Seen p 0) (qv2 : Seen q 2) (qv3 : Seen q 3) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 0 pv0
    change nextVertex ∈ ([1, 2, 4, 6] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal | equal
    · subst nextVertex
      exact node_10 found qv2 qv3
    · subst nextVertex
      exact node_1 found qv2
    · subst nextVertex
      exact node_11 found qv2 qv3 qv7
    · subst nextVertex
      exact node_12 found qv2 qv3 qv7
  have node_14 (pv0 : Seen p 0) (qv2 : Seen q 2) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 2 qv2
    change nextVertex ∈ ([1, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_5 pv0 found qv2 qv7
    · subst nextVertex
      exact node_13 pv0 qv2 found qv7
  have node_15 (pv0 : Seen p 0) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 7 qv7
    change nextVertex ∈ ([1, 2] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_9 pv0 found qv7
    · subst nextVertex
      exact node_14 pv0 found qv7
  exact node_15 pStart qStart
