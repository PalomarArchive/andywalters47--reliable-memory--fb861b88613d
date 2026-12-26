module

public import Gacs.Paper.Gap15.ClockCutHeld

/-! G · §16.4 → §20.2. A high body reading need not occur at a prescribed time. Move the start of the charged warm-up to the necessary date using full preterminal rows already obtained. -/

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


def lead (s : Level) := 2822+1344*s.Q

theorem lead_date (a : Time) :
    EarlyStrip.margin j (nearEnd j.s a) = a+(lead j.s:Time)*j.s.high := by
  rw [EarlyStrip.margin,near_end,lead]
  push_cast
  ring

namespace BodyStrip
variable {j : Stage p e} (r₀ : j.BodyStrip o a b k)

include r₀

theorem shorten (l : a ≤ u) : j.BodyStrip o u b k := by
  refine ⟨r₀.fund,r₀.inside,?_,?_,?_,?_⟩
  · exact fun z e t lo hi => r₀.dry z e t (l.trans_lt lo) hi
  · exact fun n g t d => r₀.safe n g t ⟨l.trans d.1,d.2⟩
  · exact fun t d _ => r₀.rows t ⟨l.trans d.1,d.2⟩
  exact fun t d => r₀.low t ⟨l.trans d.1,d.2⟩

theorem cut_ready (room : Lift21.wideEnough ≤ j.s.plan.R)
    (long : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand o a (splitEnd j.s b))
    (high : ¬j.belowAt o k b) (alive : j.undoomed o b) :
    ∃ u, a ≤ u ∧ j.CutStart o u b k := by
  obtain ⟨d,date⟩ := exists_add_of_le long
  have e : a+d+(lead j.s:Time)*j.s.high = b := (add_right_comm _ _ _).trans date.symm
  exact ⟨a+d,le_self_add,room,r₀.shorten le_self_add,
    (j.lead_date _).trans e,high,fun z m w h k => dry z m w (le_self_add.trans_lt h) k,alive⟩

theorem physical_capture (room : Lift21.wideEnough ≤ j.s.plan.R)
    (long : a+(lead j.s:Time)*j.s.high ≤ b)
    (dry : j.clearBand o a (splitEnd j.s b))
    (high : ¬j.belowAt o k b) (alive : j.undoomed o b) :
    ∃ z c, b < z+j.s.high ∧ z < c ∧ c ≤ splitEnd j.s b ∧
      candidate j.r j.h o z ∧ highRow j.r j.h o z ∧ captures j.r j.h o c := by
  obtain ⟨_,_,cs⟩ := r₀.cut_ready room long dry high alive
  exact cs.finish.capture

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
