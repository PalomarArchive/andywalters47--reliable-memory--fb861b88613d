module

public import Gacs.Paper.Frontier.MarchTime
public import Gacs.Paper.Gap15.ClockInwardBody

/-! §16.4 → §18.1. After two widths of inward tracing, any
early resident is at most three widths behind the earlier
body reading. This covers the live extensions too. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000
namespace BodyStrip
variable (body : j.BodyStrip o a b i)
include body

theorem rear (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s)
    (lo : depthTime j.s w (2*j.s.Q) ≤ v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) :
    (stateRow j.r j.h o w n).age.val ≤ (headAt j.r j.h ⟨x,v⟩).age.val + 3*j.s.Q := by
  by_cases cap : (headAt j.r j.h ⟨x,v⟩).age.val + 2*j.s.Q ≤ Gap15.stopAt j.s
  · have l : a ≤ w := le_self_add.trans late
    have dry : j.clearBand o w b := fun z r t h u => body.dry z r t (l.trans_lt h) u
    obtain ⟨u,⟨start,stop⟩,y,res,kind,bound⟩ :=
      j.inward_body body.fund dry now le_rfl (j.inside_radius now) cap lo hi
    obtain ⟨k,h,rfl⟩ := j.in_pitch res kind
    have wu : w ≤ u := le_self_add.trans (le_self_add.trans start)
    have row := body.rows u ⟨l.trans wu,stop.trans hi⟩
    have prior := (body.monotone on late wu (stop.trans hi)).trans
      (pitch_distance (s:=j.s) (i:=k) (n:=j.s.Q) row.2.1 h n on (by omega) (by omega))
    change (stateRow j.r j.h o u k).age.val ≤ _ at bound
    omega
  omega

theorem stable (late : EarlyStrip.margin j a ≤ w)
    (hi : depthTime j.s w (2*j.s.Q) + 2*j.s.high ≤ b) :
    j.EarlyStrip o (depthTime j.s w (2*j.s.Q)) b i := by
  have l : a ≤ w := le_self_add.trans late
  have dry : j.clearBand o w b := fun z r t h u => body.dry z r t (l.trans_lt h) u
  have z : a ≤ depthTime j.s w (2*j.s.Q) :=
    l.trans (le_self_add.trans (le_self_add.trans le_self_add))
  exact ⟨body.fund,body.inside,fun y r t h u => body.dry y r t (z.trans_lt h) u,
    fun k q t h => body.safe k q t ⟨z.trans h.1,h.2⟩,
    fun t h _ => body.rows t ⟨z.trans h.1,h.2⟩,
    fun t h => body.low _ ⟨z.trans h.1,h.2⟩,
    j.zero_clear body.fund dry (le_self_add.trans le_self_add) hi⟩

end BodyStrip
end
end Gacs.Paper.Frontier.Stage
