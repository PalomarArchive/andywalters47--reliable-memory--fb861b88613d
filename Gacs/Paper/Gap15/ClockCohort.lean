module

public import Gacs.Paper.Gap15.ClockPins

/-! G · §16.4 → §20.2. On a structurally full row the occupied neighbor of an interior pitch is a resident even while the two cells straddle Finish. An outer endpoint cannot have a split link beyond the row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

theorem cohort_port (on : k < j.s.Q) (row : Nineteen.cohort j.r j.h o t)
    (side : Bool) :
    let x := Nineteen.place j.s o k
    let y := Gap15.near j.A x side
    endCell side (j.A.F (j.h x t)).toHead ∨
      (member j.A y t ∧ Gap15.neighborsAt j.A x side t ∧
        resident j.r j.h o ⟨y,t⟩) := by
  dsimp only
  have idx : index (j.A.F (j.h (Nineteen.place j.s o k) t)).toHead = (k:ℤ) :=
    row.1.2 k on
  cases side
  · cases k with
    | zero => left; exact idx
    | succ k =>
      right
      have m := Nat.lt_of_succ_lt on
      unfold Gap15.neighborsAt
      rw [(j.pitch_next o k).2]
      exact ⟨(row.2 k m).2,Thirteen.swap _ _ _ (row.1.1.2 k on),j.cohort_resident row m⟩
  by_cases b : k+1 < j.s.Q
  · right
    unfold Gap15.neighborsAt
    rw [(j.pitch_next o k).1]
    exact ⟨(row.2 (k+1) b).2,row.1.1.2 k b,j.cohort_resident row b⟩
  left
  change index (j.A.F (j.h (Nineteen.place j.s o k) t)).toHead = (j.s.Q:ℤ)-1
  rw [idx]
  omega

end Stage

end
end Gacs.Paper.Frontier
