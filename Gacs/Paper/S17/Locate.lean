module

public import Gacs.Paper.S17.Front

/-! Lemma 17.2(4) for §20. Determine the unique broken time
edge and both polarities from the actual aligned positions. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y : Cell s} {j k : Bool}

/-- In an intact address-and-colour frame, the time consistency test
alone suffices to make the two members siblings. -/
theorem time_link (h : Matched x y j) (e : consistentTime x y) :
    siblings x y j := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,g,f⟩ := h
  refine ⟨by simp [a,Kind.live],by simp [c,Kind.live],?_,f,by simp [gAgree,a]⟩
  rcases e with e|e
  · exact Or.inl ⟨e,g,by simp [a,c],by simp [growthLink,c],by simp [growthLink,a]⟩
  right
  refine ⟨?_,e,by simp [validCut,a],by simp [validCut,c]⟩
  rw [index,index,Int.emod_eq_of_lt d.1 d.2,Int.emod_eq_of_lt b.1 b.2,g]

/-- A matched neighbour in the claimed direction puts this
member strictly inside its own end in that direction. -/
theorem not_end (h : Matched x y j) : ¬endCell j x.toHead := by
  have d := h.this.2
  have c := h.that.2
  have e := h.next
  rw [endCell,index,Int.emod_eq_of_lt d.1 d.2]
  cases j <;> simp only [endAddr,sign,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;>
    omega

/-- The exposed member emits the sign needed by the correction
whenever the seam fails its time test in this orientation.
No test is made against a fictitious vacancy. -/
theorem wants (u : Input (Marked s)) (g : Matched u.center.toCell (u.side j).toCell j)
    (e : ¬siblings u.center.toCell (u.side j).toCell j)
    (d : 1 < jump k u.center.toCell (u.side j).toCell)
    (m : paired (rows u) (!j)) :
    source u j k ∧ discrepancy (rows u) j := by
  constructor
  · intro r a
    rcases show r = j ∨ r = !j by cases r <;> cases j <;> decide with rfl|rfl
    · refine ⟨rfl,?_⟩
      cases k <;> simp [jump,signed,ask] at d ⊢ <;> omega
    exact False.elim (a.1.2.1 m)
  refine ⟨(member_exposed _ j g.this.1).mpr ⟨fun z => e z.2,not_end g⟩,
    fun y => e (time_link g y)⟩

/-- The sign request on every settled exposure comes from this
actual pair of opposed clocks. Its sides need not update at once. -/
theorem actual_request {v w : Beam s} {t : ℕ} (q : contact v w t) (a : fracture v w t) (b : slope (line v t) v.d)
    (r : 0 < v.d) :
    source (triple v w t 0) v.toward v.rise ∧
    discrepancy (rows (triple v w t 0)) v.toward := by
  apply wants
  · rw [(reads v w t 0).1]
    exact q
  · rw [(reads v w t 0).1]
    exact open_seam q a
  · rw [(reads v w t 0).1]
    exact a
  refine ⟨rfl,?_⟩
  change siblings (v.cell t 0).toCell ((triple v w t 0).side (!v.toward)).toCell _
  rw [(reads v w t 0).2]
  exact chain_links v b 0 r

/-- Correct rear depth is available one observation after the
restored link, even with the minimum possible incoming depth. -/
theorem depth_recovers (d : Depth) (p : Prop) (h : p) : 1 < (watch p d).val := by
  have a := d.property.1
  simp [watch,h,count,healSpan,delta]
  omega

end
end Gacs.Paper.Seventeen
