module

public import Gacs.Paper.Gap15.RimStamped

/-! §§19–20. If an earlier capture on a safe prefix is ruled out, every prefix preceding the observed switch stays outside a second Compute. This does not assume survival to the switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)

end LiveWindow

/-- The caller only rules out a capture on the shorter, already
protected prefix. Its vote and stored-word proof is used there. -/
theorem protect (start : j.RimStrip o a b k) (mature : a+2817*j.s.high < b)
    (high : ¬j.belowAt o k b) (dry : j.rimClear o a t)
    (safe : j.pitchGuard o a t)
    (room : 400000000 ≤ j.s.plan.R)
    (lower : u+j.s.next.low ≤ b) (upper : t ≤ u+2*j.s.next.high)
    (clear : ∀ v ∈ Set.Icc b t, Nineteen.reserve j.s j.L j.h o v)
    (closed : ∀ c ∈ Set.Ioo b t, protectedPrefix j o b c → captures j.r j.h o c → False) :
    protectedPrefix j o b t := by
  intro v date live
  by_contra hot
  have h : LiveWindow j o a b v k :=
    ⟨start,mature,high,fun z m x l r => dry z m x l (r.trans date.2),
     fun i on w d => safe i on w ⟨d.1,d.2.trans date.2⟩,date.1,live⟩
  obtain ⟨y,inside,alarm⟩ := h.firstAlarm room hot
  have yt := inside.2.trans date.2
  obtain ⟨c,time,cap⟩ := (h.shorten inside.1 inside.2).earlierCapture room lower
    (yt.trans upper) (fun w d => clear w ⟨d.1,d.2.trans yt⟩) alarm
  exact closed c ⟨time.1,time.2.trans_le yt⟩
    (fun z pos _ => alarm.before z ⟨pos.1,pos.2.trans_lt time.2⟩) cap

end WindowCost

end Stage

end
end Gacs.Paper.Frontier

