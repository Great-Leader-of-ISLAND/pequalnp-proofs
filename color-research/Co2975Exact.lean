import PEqualNP.Co2975Blocks
import PEqualNP.Co2975Pairs
import PEqualNP.Co2975Colors

namespace Co2975Exact

open Finset Co2975Blocks Co2975Pairs Co2975Colors

set_option maxHeartbeats 800000 in
theorem certify (N p T : ℕ) (hN : 16*(p+1) ≤ N) (hT : T ≤ p*N)
    (readName : Fin T → Fin N) :
    let S := p+1
    let len := N/(8*S)
    0 < len ∧ T ≤ 16*S^2*len ∧
      ∃ (red : ℕ → Bool) (A B : Finset (Fin N)), Disjoint A B ∧
        N^2 ≤ 8*2^(4*S)*A.card*B.card ∧
        ∀ i : Fin T, (readName i ∈ A → red (i.val/len) = true) ∧
          (readName i ∈ B → red (i.val/len) = false) := by
  classical
  dsimp only
  set S := p+1
  set len := N/(8*S)
  obtain ⟨lenPos,timeBound,lengthBound,readBound⟩ := bounds hN hT
  let w := extend readName
  let L := (univ : Finset (Fin N)).filter (fun x => occ w x ≤ 2*S)
  let E := blocks w len
  let F := blockIndices (T+N) len
  have sumBound : (∑ x ∈ (univ : Finset (Fin N)), occ w x) ≤ S*(univ : Finset (Fin N)).card := by
    simpa only [occ_sum,Finset.card_univ,Fintype.card_fin] using readBound
  have half : N ≤ 2*L.card := by
    simpa only [Finset.card_univ,Fintype.card_fin,L] using
      light_bound (univ : Finset (Fin N)) (occ w) S (by omega) sumBound
  have small (x : Fin N) (hx : x ∈ L) : (E x).card ≤ 2*S :=
    (blocks_card w len x).trans (Finset.mem_filter.mp hx).2
  have nearSmall (x : Fin N) (hx : x ∈ L) : 4*(near w len x).card ≤ N := by
    calc
      _ ≤ 4*((E x).card*len) := Nat.mul_le_mul_left _ (near_card w len lenPos x)
      _ ≤ 4*((2*S)*len) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (small x hx))
      _ = (8*S)*len := by ring
      _ ≤ N := lengthBound
  have pairSize := pair_bound N L E (near w len) half nearSmall
    (fun x _ y _ tooClose => near_of_intersect w len x y tooClose)
  have samePairs (test : DecidablePred (fun q : Fin N × Fin N => Disjoint (E q.1) (E q.2))) :
      @Finset.filter _ (fun q : Fin N × Fin N => Disjoint (E q.1) (E q.2)) test (L ×ˢ L) =
        Co2975Colors.pairs L E := by
    ext q
    simp only [Co2975Colors.pairs,Finset.mem_filter]
  rw [samePairs] at pairSize
  have allBlocks : ∀ x ∈ L, E x ⊆ F := fun x _ => blocks_in w len x
  have eachExists : ∀ x ∈ L, (E x).Nonempty :=
    fun x _ => blocks_nonempty (extend_onto readName) len x
  obtain ⟨C,_,disjoint,colors⟩ := exists_coloring L F E S allBlocks eachExists small
  let A := Co2975Colors.red L E C
  let B := Co2975Colors.blue L E C
  refine ⟨lenPos,timeBound,fun j => decide (j ∈ C),A,B,disjoint,?_ ,?_⟩
  · calc
      N^2 ≤ 8 * (pairs L E).card := pairSize
      _ ≤ 8 * (2^(4*S)*A.card*B.card) := Nat.mul_le_mul_left _ colors
      _ = _ := by ring
  · intro i
    have inBlock : i.val/len ∈ E (readName i) := by
      have source := mem_blocks w len (i.castAdd N)
      have same : w (i.castAdd N) = readName i := extend_at readName i
      rw [same] at source
      exact source
    constructor
    · intro h
      simp only [A,Co2975Colors.red,Finset.mem_filter] at h
      exact decide_eq_true (h.2 inBlock)
    · intro h
      simp only [B,Co2975Colors.blue,Finset.mem_filter] at h
      exact decide_eq_false (fun existsIn => Finset.disjoint_left.mp h.2 inBlock existsIn)

end Co2975Exact
