import PEqualNP.CoProject3456
namespace Co3566Projection
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open CoAO3143Restriction CoCompile3456

def twoPins (gs : List Gate) : Prop := ∀ g∈gs, g.inputs.length=2

private theorem pinsSnoc {gs : List Gate} (hold : twoPins gs) (d : Bool) (i j : Nat) :
    twoPins (gs++[binary d i j]) := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact hold g h
  · obtain rfl := List.mem_singleton.mp h
    rfl
private theorem address {α : Type} {w : α} (deflt : α) {ws : List α} (hm : w∈ws) :
    ∃ i, i<ws.length ∧ ws.getD i deflt=w := by
  induction ws with
  | nil => simp at hm
  | cons a ws ih =>
    rcases List.mem_cons.mp hm with rfl | hh
    · exact ⟨0,by simp,by simp⟩
    · obtain ⟨i,hi,hr⟩ := ih hh
      exact ⟨i+1,by simpa using hi,by simpa using hr⟩

private theorem binaryValue {α : Type} (ws : List (Wire α)) (d : Bool) (i j : Nat) :
    readGate ws (binary d i j) = op d (ws.getD i (con false)) (ws.getD j (con false)) := by
  funext r
  cases d <;> simp [readGate,binary,op,GateOp.eval]

private theorem absorb {α : Type} (a b : Wire α) (d : Bool)
    (hc : Constant a ∨ Constant b) :
    Constant (op d a b) ∨ op d a b=a ∨ op d a b=b := by
  rcases hc with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases d <;> cases v
    · exact Or.inl ⟨false,by funext i; simp [op,con]⟩
    · exact Or.inr (Or.inr (by funext i; simp [op,con]))
    · exact Or.inr (Or.inr (by funext i; simp [op,con]))
    · exact Or.inl ⟨true,by funext i; simp [op,con]⟩
  · cases d <;> cases v
    · exact Or.inl ⟨false,by funext i; simp [op,con]⟩
    · exact Or.inr (Or.inl (by funext i; simp [op,con]))
    · exact Or.inr (Or.inl (by funext i; simp [op,con]))
    · exact Or.inl ⟨true,by funext i; simp [op,con]⟩

theorem poolExact {n k} {pool : List (Wire (Rows n))} (h : Build (free n) k pool) :
    ∃ gs : List Gate, gs.length ≤ k ∧ good n gs ∧ twoPins gs ∧ realize gs pool := by
  classical
  induction h with
  | start =>
    refine ⟨[],by simp,?_,by simp [twoPins],?_⟩
    · exact ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩
    · intro w hw hn
      change w ∈ con false::con true::raw n at hw
      rcases List.mem_cons.mp hw with rfl | hh
      · exact (hn ⟨false,rfl⟩).elim
      rcases List.mem_cons.mp hh with rfl | hh
      · exact (hn ⟨true,rfl⟩).elim
      · exact hh
  | @gate k pool pre d a b ha hb ih =>
    obtain ⟨gs,hsize,hgood,pins,present⟩ := ih
    by_cases hc : Constant a ∨ Constant b
    · refine ⟨gs,by omega,hgood,pins,?_⟩
      intro w hw hn
      rcases List.mem_cons.mp hw with rfl | old
      · rcases absorb a b d hc with hc | eq | eq
        · exact (hn hc).elim
        · rw [eq] at hn ⊢; exact present a ha hn
        · rw [eq] at hn ⊢; exact present b hb hn
      · exact present w old hn
    · obtain ⟨i,hi,ai⟩ := address (con false) (present a ha (fun h => hc (Or.inl h)))
      obtain ⟨j,hj,bj⟩ := address (con false) (present b hb (fun h => hc (Or.inr h)))
      rw [symLength] at hi hj
      refine ⟨gs++[binary d i j],by simpa using hsize,goodSnoc hgood d i j hi hj,pinsSnoc pins d i j,?_⟩
      intro w hw hn
      rw [symSnoc]
      rcases List.mem_cons.mp hw with rfl | old
      · apply List.mem_append_right
        apply List.mem_singleton.mpr
        rw [binaryValue,ai,bj]
      · exact List.mem_append_left _ (present w old hn)

theorem compileExact {n k} {pool : List (Wire (Rows n))} {out : Wire (Rows n)}
    (h : Build (free n) k pool) (ho : out∈pool) (hn : ¬Constant out) :
    ∃ C : Circuit, PEqualNP.TopForm.IsAO2 n C ∧ C.size ≤ k ∧ circuitFun n C = out := by
  obtain ⟨gs,budget,hgood,pins,present⟩ := poolExact h
  obtain ⟨i,_,hw⟩ := address (con false) (present out ho hn)
  refine ⟨⟨gs,i⟩,⟨?_,hgood.2,pins⟩,budget,?_⟩
  · intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (hgood.1 g hg).1
  · funext r
    have ev := circuit_rows gs (raw n) r
    have inps : (raw n).map (fun w => w r) = List.ofFn r := by
      simp only [raw,List.map_ofFn] <;> rfl
    rw [inps] at ev
    change ((⟨gs,i⟩ : Circuit).wires (List.ofFn r)).getD i false = out r
    change (symbolic n gs).map (fun w => w r) = (⟨gs,i⟩ : Circuit).wires (List.ofFn r) at ev
    rw [←ev]
    have read :
        ((symbolic n gs).map (fun w => w r)).getD i false =
        (symbolic n gs).getD i (con false) r := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      cases (symbolic n gs)[i]? <;> rfl
    rw [read]
    exact congrFun hw r
private theorem fetch {α : Type} (ws : List (Wire α)) (i : Nat) :
    ws.getD i (con false)∈ws ∨ Constant (ws.getD i (con false)) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => exact Or.inr ⟨false,rfl⟩
  | some a => exact Or.inl (List.mem_of_getElem? h)

private theorem varInj {n : Nat} : Function.Injective (@var n) := by
  intro i j eq
  by_contra ne
  have hh := congrFun eq (fun t => decide (t=i))
  simp [var,Ne.symm ne] at hh

theorem cutExact {n : Nat} (C : Circuit) (ao : PEqualNP.TopForm.IsAO2 n C) (R : Finset (Fin n))
    (essential : ∀ i ∈ R, Essential (circuitFun n C) i)
    (nc : ¬Constant (cut (freeze R) (circuitFun n C))) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ D.size+R.card ≤ C.size ∧
      circuitFun n D = cut (freeze R) (circuitFun n C) := by
  classical
  have hc : Monotone2 C := by
    intro g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ao.1 g hg, (ao.2.2 g hg).le⟩
  let ws := symbolic n C.gates
  let F := ws.getD C.output (con false)
  have eq : F=circuitFun n C := by
    funext r
    have er := circuit_rows C.gates (raw n) r
    have inp : (raw n).map (fun w => w r) = List.ofFn r := by
      simp only [raw,List.map_ofFn] <;> rfl
    rw [inp] at er
    change ws.map (fun w => w r) = C.wires (List.ofFn r) at er
    change ws.getD C.output (con false) r=(C.wires (List.ofFn r)).getD C.output false
    rw [←er]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ws[C.output]? <;> rfl
  have hit : F∈ws ∨ Constant F := fetch ws C.output
  have legal g (hg : g∈C.gates) : (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by
    obtain ⟨ops,len⟩ := hc g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,len⟩
  obtain ⟨k,S,lim,live,source⟩ := looseCone F C.gates (raw n) legal hit
  have cs (b : Bool) : con b ∈ free n := by cases b <;> simp [free]
  have entry w (hw : w∈S) : cut (freeze R) w∈free n := by
    rcases source w hw with hv | ⟨b,rfl⟩
    · obtain ⟨j,eqj⟩ := List.mem_ofFn.mp hv
      have e : var j=w := eqj
      rw [←e]
      by_cases hj : j∈R
      · have h0 : cut (freeze R) (var j) = con false := by funext r; simp [cut,freeze,var,con,hj]
        rw [h0]; exact cs false
      · have he : cut (freeze R) (var j) = var j := by funext r; simp [cut,freeze,var,hj]
        rw [he]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · exact cs b
  obtain ⟨m,ys,build,sol,pay⟩ := projected live (freeze R) (by rwa [eq]) (Build.start (raw:=free n)) cs entry
  have sub : R.image var ⊆ S.filter (fun w => Constant (cut (freeze R) w)) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    have hj' := keepEssential live source (show Essential F j by rw [eq]; exact essential j hj)
    exact Finset.mem_filter.mpr ⟨hj',false,by funext r; simp [cut,freeze,var,con,hj]⟩
  have box := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ varInj] at box
  change R.card ≤ losses (freeze R) S at box
  obtain ⟨D,strict,ds,de⟩ := compileExact (show Build (free n) m ys by simpa using build) sol (by rwa [eq])
  refine ⟨D,strict,?_,?_⟩
  · change D.size+R.card ≤ C.gates.length
    omega
  · simpa [eq] using de


#print axioms cutExact
end Co3566Projection
