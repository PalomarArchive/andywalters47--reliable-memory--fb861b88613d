module

public import Gacs.Paper.S17.LaneMargin

/-! §20.2 → §16.4. Realize each decoded observation in a full member strip with the printed 127-site geometry. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed)
    {dir side : Bool} {i : ℕ}

/-- The two protected strips are strictly interior columns
of the colony at the precise pitch read by Definition 19.5. -/
def slot (j : Stage p d) (side dir : Bool) (i : ℕ) :=
  (center j.s + (if side then 76 else -76) + (if dir then (i:ℤ) else -(i:ℤ))).toNat

theorem slot_address (j : Stage p d) (side dir : Bool) {i : ℕ} (hi : i ≤ Twelve.reach) :
    (↑(slot j side dir i):ℤ) =
      center j.s + (if side then 76 else -76) + (if dir then (i:ℤ) else -(i:ℤ)) ∧
    slot j side dir i < j.s.Q := by
  have w := broad j.s
  unfold Twelve.reach delta at hi
  unfold slot center
  split_ifs <;> omega

theorem ray_address (side dir : Bool) (hi : i ≤ Twelve.reach) :
    e.ray side dir i = Nineteen.place j.s e.y (slot j side dir i) := by
  unfold ray lane Nineteen.place Ten.shift
  rw [(slot_address j side dir hi).1,show j.M.B = j.s.B from rfl]
  cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring

/-- A dated lower member read supplies both real sibling
directions on every inner edge, even for an asynchronous row. -/
theorem cohort_beams (w : Nineteen.cohort j.r j.h e.y t) (side : Bool) :
    e.Beam side t := by
  constructor
  · intro dir i hi
    rw [e.ray_address side dir hi]
    exact (w.2 _ (slot_address j side dir hi).2).2
  intro dir i hi
  unfold Gap15.neighborsAt
  rw [e.ray_next,e.ray_address side dir hi.le,e.ray_address side dir hi]
  have h := slot_address j side dir (i:=i+1) hi
  have g := slot_address j side dir hi.le
  cases dir
  · have step : slot j side false i = slot j side false (i+1)+1 := by
      simp only [Bool.false_eq_true,ite_false] at g h
      omega
    rw [step]
    exact Thirteen.swap _ _ _ (w.1.1.2 _ (step ▸ g.2 : slot j side false (i+1)+1 < j.s.Q))
  have step : slot j side true (i+1) = slot j side true i+1 := by
    simp only [ite_true] at h g
    omega
  rw [step]
  exact w.1.1.2 _ (step ▸ h.2 : slot j side true i+1 < j.s.Q)

theorem beams (w : Nineteen.members j.r j.h e.y t) (side : Bool) :
    e.Beam side t := e.cohort_beams w.cohort side

/-- The current cohort supplies the geometry. The accepted
packet may be older and its date is the stored witness. -/
theorem shown (inside : t ∈ Set.Ico e.u e.v) :
    ∃ z, Nineteen.last j.r j.h e.y z t ∧
      Nineteen.storedAt j.r j.h e.y z ∧
      decoded j.r j.h e.y e.u = fromRow j.r j.h e.y z ∧
      ∀ side, e.Beam side z := by
  have same : decoded j.r j.h e.y t = decoded j.r j.h e.y e.u := by
    by_contra ne
    obtain ⟨a,ua,ta,g⟩ := change_between
      (right_discrete (decoded_grid j.r j.h (Nineteen.grid p.qread j.w j.n))) inside.1 ne
    exact inside.2.not_ge ((e.next.2.2 _ ua g).trans ta)
  obtain ⟨z,b,c,f⟩ := Nineteen.actual j.r j.h (Nineteen.grid p.qread j.w j.n)
    (x := e.y) (t := t) (same.symm ▸ e.watched.2.2.2.2)
  exact ⟨z,b,c,same.symm.trans f,e.cohort_beams b.2.2.1.2.2⟩

end Stage.Closed

end
end Gacs.Paper.Frontier
