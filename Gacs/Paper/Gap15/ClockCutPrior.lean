module

public import Gacs.Paper.Gap15.ClockCutStart

/-! G · §16.4 → §20.2. Trace one lower observation back to the row actually read. A call begun before the cut interval has the same old center as at its left endpoint. -/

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
namespace CutStart
variable {j : Stage p e} (cs : j.CutStart o a b k)

include cs


theorem time_open (lo : b ≤ w) (hi : w ≤ splitEnd j.s b)
    (hold : ∀ u ∈ Set.Icc b w, j.continuingRow o u)
    (on : n < j.s.Q) :
    (stateRow j.r j.h o w n).age.val ≠ j.s.process := by
  have run : MemberRun j.A (Nineteen.place j.s o n) b w :=
    ⟨j.ground,lo,fun t h => ((hold t h).1.2 n on).2,
      fun _ h => cs.safe n on _ ⟨cs.before.trans h.1,h.2.trans hi⟩⟩
  have age := j.edge_drift run hi (k:=2*j.s.Q) (.inr (cs.old on))
  change edgeAge (s:=j.s) _ (stateRow j.r j.h o w n).age at age
  apply away_process j.s cs.room
  have := (stages j.s).1
  unfold edgeAge newRange splitSpan at *
  omega

theorem prior_state (hi : v ≤ splitEnd j.s b)
    (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w)
    (on : n < j.s.Q) (read : t ∈ Set.Ico a v) (seen : b < v)
    (still : ∀ w ∈ Set.Ico t v,
      j.h (Nineteen.place j.s o n) t = j.h (Nineteen.place j.s o n) w) :
    Nineteen.cohort j.r j.h o t ∧
    (stateRow j.r j.h o t n).doomed = false ∧
    (stateRow j.r j.h o t n).age.val ≠ j.s.process := by
  have date : max b t < v := max_lt seen read.2
  have ok := held _ ⟨le_max_left _ _,date⟩
  have earlier : Nineteen.cohort j.r j.h o t := by
    rcases le_total t b with l|l
    · exact (cs.start.rows _ ⟨read.1,l⟩).cohort
    exact (held _ ⟨l,read.2⟩).1
  have state : stateRow j.r j.h o t n = stateRow j.r j.h o (max b t) n :=
    congrArg j.r.state (still _ ⟨le_max_right _ _,date⟩)
  refine ⟨earlier,?_⟩
  rw [state]
  exact ⟨ok.2 n on,cs.time_open (le_max_left _ _) (date.le.trans hi)
    (fun u g => held u ⟨g.1,g.2.trans_lt date⟩) on⟩

end CutStart


end Stage

end
end Gacs.Paper.Frontier
