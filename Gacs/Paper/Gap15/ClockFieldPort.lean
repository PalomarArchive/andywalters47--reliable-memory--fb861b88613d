module

public import Gacs.Paper.Gap15.ClockFinishRead
public import Gacs.Paper.Control.Donor

/-! G · §§13.2, 20.4 → §20.2. Every port that can alter a member's retirement field on a full row is a physical addressed pitch within that row, even at a colony end. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15
open scoped Control


theorem field_neighbor (on : k < j.s.Q) (row : Nineteen.cohort j.r j.h o t)
    (g : guard j.M j.h (Nineteen.place j.s o k) t true) (side : Bool)
    (ok : Control.fieldPort (j.inputAt (Nineteen.place j.s o k) t) side) :
    ∃ l < j.s.Q, (if side then k+1=l else l+1=k) ∧
      (j.inputAt (Nineteen.place j.s o k) t).side side =
        j.cell (j.h (Nineteen.place j.s o l) t) := by
  let i := j.inputAt (Nineteen.place j.s o k) t
  have idx : index (j.A.F (j.h (Nineteen.place j.s o k) t)).toHead = (k:ℤ) := row.1.2 k on
  rcases j.cohort_port on row side with endc|⟨other,_,_⟩
  · exact (ok.1.2 endc).elim
  have see : i.side side = j.cell (j.h (near j.A (Nineteen.place j.s o k) side) t) :=
    (j.contact_at (row.2 k on).2 other g).2
  have inner : ¬endCell side (j.A.F (j.h (Nineteen.place j.s o k) t)).toHead := ok.1.2
  rw [endCell,idx] at inner
  cases side
  · cases k with
    | zero => exact (inner rfl).elim
    | succ k =>
      rw [(j.pitch_next o k).2] at see
      exact ⟨k,Nat.lt_of_succ_lt on,rfl,see⟩
  change (k:ℤ) ≠ (j.s.Q:ℤ)-1 at inner
  rw [(j.pitch_next o k).1] at see
  exact ⟨k+1,by omega,rfl,see⟩

end Stage

end
end Gacs.Paper.Frontier
