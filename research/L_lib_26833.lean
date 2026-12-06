import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26833 :
let N : List (List ℕ) := [[3, 4, 5, 6], [0, 3], [0, 4, 7], [0, 5], [1, 3], [0, 1, 2, 3, 4, 6, 7], [3, 4, 5], [0, 1, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let G : List (List ℕ) := [[3, 4, 5, 6], [0, 3], [0, 4, 7], [0, 5], [1, 3], [0, 1, 2, 3, 4, 6, 7], [3, 4, 5], [0, 1, 4]]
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
  have pStart : Seen p 1 := ⟨0, hp0⟩
  have qStart : Seen q 2 := ⟨0, hq0⟩
  have node_0 (pv0 : Seen p 0) (qv0 : Seen q 0) : False := by
    exact noMeeting 0 pv0 qv0
  have node_1 (pv1 : Seen p 1) (qv1 : Seen q 1) : False := by
    exact noMeeting 1 pv1 qv1
  have node_2 (pv3 : Seen p 3) (qv3 : Seen q 3) : False := by
    exact noMeeting 3 pv3 qv3
  have node_3 (pv4 : Seen p 4) (qv4 : Seen q 4) : False := by
    exact noMeeting 4 pv4 qv4
  have node_4 (pv5 : Seen p 5) (qv5 : Seen q 5) : False := by
    exact noMeeting 5 pv5 qv5
  have node_5 (pv6 : Seen p 6) (qv3 : Seen q 3) (qv4 : Seen q 4) (qv5 : Seen q 5) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 6 pv6
    change nextVertex ∈ ([3, 4, 5] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_2 found qv3
    · subst nextVertex
      exact node_3 found qv4
    · subst nextVertex
      exact node_4 found qv5
  have node_6 (pv0 : Seen p 0) (qv3 : Seen q 3) (qv4 : Seen q 4) (qv5 : Seen q 5) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 0 pv0
    change nextVertex ∈ ([3, 4, 5, 6] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal | equal
    · subst nextVertex
      exact node_2 found qv3
    · subst nextVertex
      exact node_3 found qv4
    · subst nextVertex
      exact node_4 found qv5
    · subst nextVertex
      exact node_5 found qv3 qv4 qv5
  have node_7 (pv0 : Seen p 0) (qv3 : Seen q 3) (qv4 : Seen q 4) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 3 qv3
    change nextVertex ∈ ([0, 5] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_0 pv0 found
    · subst nextVertex
      exact node_6 pv0 qv3 qv4 found
  have node_8 (pv0 : Seen p 0) (pv1 : Seen p 1) (qv4 : Seen q 4) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 4 qv4
    change nextVertex ∈ ([1, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_1 pv1 found
    · subst nextVertex
      exact node_7 pv0 found qv4
  have node_9 (pv0 : Seen p 0) (pv1 : Seen p 1) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 7 qv7
    change nextVertex ∈ ([0, 1, 4] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_0 pv0 found
    · subst nextVertex
      exact node_1 pv1 found
    · subst nextVertex
      exact node_8 pv0 pv1 found
  have node_10 (pv0 : Seen p 0) (pv1 : Seen p 1) (qv2 : Seen q 2) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 2 qv2
    change nextVertex ∈ ([0, 4, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_0 pv0 found
    · subst nextVertex
      exact node_8 pv0 pv1 found
    · subst nextVertex
      exact node_9 pv0 pv1 found
  have node_11 (pv1 : Seen p 1) (pv3 : Seen p 3) (qv4 : Seen q 4) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 4 qv4
    change nextVertex ∈ ([1, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_1 pv1 found
    · subst nextVertex
      exact node_2 pv3 found
  have node_12 (pv0 : Seen p 0) (pv1 : Seen p 1) (pv3 : Seen p 3) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 7 qv7
    change nextVertex ∈ ([0, 1, 4] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_0 pv0 found
    · subst nextVertex
      exact node_1 pv1 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
  have node_13 (pv0 : Seen p 0) (pv1 : Seen p 1) (pv3 : Seen p 3) (qv2 : Seen q 2) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 2 qv2
    change nextVertex ∈ ([0, 4, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_0 pv0 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
    · subst nextVertex
      exact node_12 pv0 pv1 pv3 found
  have node_14 (pv1 : Seen p 1) (pv3 : Seen p 3) (pv5 : Seen p 5) (qv6 : Seen q 6) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 6 qv6
    change nextVertex ∈ ([3, 4, 5] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_2 pv3 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
    · subst nextVertex
      exact node_4 pv5 found
  have node_15 (pv1 : Seen p 1) (pv3 : Seen p 3) (pv5 : Seen p 5) (qv0 : Seen q 0) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 0 qv0
    change nextVertex ∈ ([3, 4, 5, 6] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal | equal
    · subst nextVertex
      exact node_2 pv3 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
    · subst nextVertex
      exact node_4 pv5 found
    · subst nextVertex
      exact node_14 pv1 pv3 pv5 found
  have node_16 (pv1 : Seen p 1) (pv3 : Seen p 3) (pv5 : Seen p 5) (qv7 : Seen q 7) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 7 qv7
    change nextVertex ∈ ([0, 1, 4] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_15 pv1 pv3 pv5 found
    · subst nextVertex
      exact node_1 pv1 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
  have node_17 (pv1 : Seen p 1) (pv3 : Seen p 3) (pv5 : Seen p 5) (qv2 : Seen q 2) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance q (fun i => (hstep i).2) 2 qv2
    change nextVertex ∈ ([0, 4, 7] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal | equal
    · subst nextVertex
      exact node_15 pv1 pv3 pv5 found
    · subst nextVertex
      exact node_11 pv1 pv3 found
    · subst nextVertex
      exact node_16 pv1 pv3 pv5 found
  have node_18 (pv1 : Seen p 1) (pv3 : Seen p 3) (qv2 : Seen q 2) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 3 pv3
    change nextVertex ∈ ([0, 5] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_13 found pv1 pv3 qv2
    · subst nextVertex
      exact node_17 pv1 pv3 found qv2
  have node_19 (pv1 : Seen p 1) (qv2 : Seen q 2) : False := by
    obtain ⟨nextVertex, edge, found⟩ := advance p (fun i => (hstep i).1) 1 pv1
    change nextVertex ∈ ([0, 3] : List ℕ) at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with equal | equal
    · subst nextVertex
      exact node_10 found pv1 qv2
    · subst nextVertex
      exact node_18 pv1 found qv2
  exact node_19 pStart qStart
