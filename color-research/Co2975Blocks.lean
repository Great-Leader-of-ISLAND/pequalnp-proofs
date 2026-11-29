import PEqualNP.Defs

namespace Co2975Blocks

open Finset

def extend {N T : ℕ} (read : Fin T → Fin N) (i : Fin (T+N)) : Fin N :=
  if before : i.val < T then read ⟨i.val,before⟩ else
    ⟨i.val - T, by have hi := i.isLt; omega⟩

theorem extend_at {N T : ℕ} (read : Fin T → Fin N) (i : Fin T) :
    extend read (i.castAdd N) = read i := by
  simp [extend,i.isLt]

theorem extend_onto {N T : ℕ} (read : Fin T → Fin N) : Function.Surjective (extend read) := by
  intro x
  refine ⟨⟨T+x.val,by exact Nat.add_lt_add_left x.isLt T⟩,?_⟩
  have later : ¬ T+x.val < T := by omega
  apply Fin.ext
  simp [extend,later]

def fiber {N T : ℕ} (word : Fin T → Fin N) (x : Fin N) : Finset (Fin T) :=
  univ.filter (fun i => word i = x)

def occ {N T : ℕ} (word : Fin T → Fin N) (x : Fin N) : ℕ := (fiber word x).card

def blocks {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) : Finset ℕ :=
  (fiber word x).image (fun i => i.val / l)

def blockIndices (T l : ℕ) : Finset ℕ :=
  (univ : Finset (Fin T)).image (fun i => i.val / l)

def positions (T l b : ℕ) : Finset (Fin T) :=
  univ.filter (fun i => i.val / l = b)

def near {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) : Finset (Fin N) :=
  ((blocks word l x).biUnion (positions T l)).image word

theorem occ_sum {N T : ℕ} (word : Fin T → Fin N) : (∑ x, occ word x) = T := by
  have grouped := Finset.sum_fiberwise (univ : Finset (Fin T)) word (fun _ => (1 : ℕ))
  simpa [occ,fiber,Finset.sum_const] using grouped

theorem mem_blocks {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (i : Fin T) :
    i.val / l ∈ blocks word l (word i) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem blocks_in {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) :
    blocks word l x ⊆ blockIndices T l := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact mem_image_of_mem _ (mem_univ i)

theorem blocks_nonempty {N T : ℕ} {word : Fin T → Fin N}
    (surj : Function.Surjective word) (l : ℕ) (x : Fin N) : (blocks word l x).Nonempty := by
  obtain ⟨i,rfl⟩ := surj x
  exact ⟨i.val/l,mem_blocks word l i⟩

theorem blocks_card {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) :
    (blocks word l x).card ≤ occ word x := Finset.card_image_le

theorem positions_card (T l b : ℕ) (pos : 0 < l) : (positions T l b).card ≤ l := by
  let residue (x : Fin T) : Fin l := ⟨x.val % l,Nat.mod_lt _ pos⟩
  have injective : Set.InjOn residue (positions T l b : Set (Fin T)) := by
    intro i hi j hj same
    have pi : i.val / l = b := (mem_filter.mp hi).2
    have pj : j.val / l = b := (mem_filter.mp hj).2
    have rem : i.val % l = j.val % l := congrArg (fun t : Fin l => t.val) same
    apply Fin.ext
    calc
      i.val = l*(i.val/l) + i.val % l := (Nat.div_add_mod _ _).symm
      _ = l*(j.val/l) + j.val % l := by rw [pi,pj,rem]
      _ = j.val := Nat.div_add_mod _ _
  simpa using Finset.card_le_card_of_injOn (t := (univ : Finset (Fin l))) residue
    (fun _ _ => mem_univ _) injective

theorem near_card {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (pos : 0 < l) (x : Fin N) :
    (near word l x).card ≤ (blocks word l x).card*l := by
  calc
    _ ≤ ((blocks word l x).biUnion (positions T l)).card := Finset.card_image_le
    _ ≤ ∑ b ∈ blocks word l x, (positions T l b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ blocks word l x, l := Finset.sum_le_sum fun b _ => positions_card T l b pos
    _ = _ := by simp [Finset.sum_const]

theorem near_of_intersect {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x y : Fin N)
    (intersect : ¬ Disjoint (blocks word l x) (blocks word l y)) : y ∈ near word l x := by
  classical
  by_contra outside
  apply intersect
  apply Finset.disjoint_left.mpr
  intro b bx yb
  obtain ⟨i,hi,ib⟩ := mem_image.mp yb
  have fromY : word i = y := (mem_filter.mp hi).2
  have inside : i ∈ (blocks word l x).biUnion (positions T l) :=
    mem_biUnion.mpr ⟨b,bx,mem_filter.mpr ⟨mem_univ _,ib⟩⟩
  exact outside (mem_image.mpr ⟨i,inside,fromY⟩)

theorem bounds {N p T : ℕ} (hN : 16*(p+1) ≤ N) (hT : T ≤ p*N) :
    let S := p+1
    let l := N/(8*S)
    0 < l ∧ T ≤ 16*S^2*l ∧ (8*S)*l ≤ N ∧ T+N ≤ S*N := by
  dsimp only
  set S := p+1 with eqS
  set l := N/(8*S) with eql
  have cost : T+N ≤ S*N := by
    calc
      _ ≤ p*N+N := Nat.add_le_add_right hT N
      _ = _ := by rw [eqS]; ring
  have base : 0 < 8*S := by rw [eqS]; positivity
  have first : 1 ≤ l := by
    rw [eql,Nat.le_div_iff_mul_le base,one_mul]
    have le : 8*S ≤ 16*S := Nat.mul_le_mul_right S (by decide)
    exact le.trans hN
  have u : l+1 ≤ 2*l := by omega
  have Nbound : N ≤ 16*S*l := by
    calc
      N ≤ (l+1)*(8*S) :=
        ((Nat.div_lt_iff_lt_mul base).mp (by rw [← eql]; exact Nat.lt_succ_self l)).le
      _ ≤ (2*l)*(8*S) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨first,?_ ,?_ ,cost⟩
  · calc
      T ≤ T+N := Nat.le_add_right _ _
      _ ≤ S*N := cost
      _ ≤ S*(16*S*l) := Nat.mul_le_mul_left S Nbound
      _ = _ := by ring
  · rw [eql,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

end Co2975Blocks
