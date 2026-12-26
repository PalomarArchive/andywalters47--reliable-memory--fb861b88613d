module

public import Gacs.Paper.Frontier.BirthHead
public import Gacs.Paper.Frontier.BirthMask

/-! §14.2 and §19.13 → §20.3. The installed rules clear the entire tape
on vacant inputs. On an actual single request the printed deterministic
part is therefore independent of the old issuer except for its color. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open Eleven Twelve Thirteen Fourteen Gacs.Paper.Uniform
open Template Live Live.Access Live.Desk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

private theorem clear (x : Sample) (w : Writer) (old : x.data.center.2.1.kind = .vac) :
    let q := x.slots.bus x.bottom
    let c := Boot.out (w.rows calls) x
    q.utilityOf c = (fun _ => false) ∧ q.tag c true = false ∧ q.tag c false = true := by
  intro q c
  have stop : Writer.resetAt x := Or.inr old
  have z : (w.rows calls).aux x = 0 := ite_eq_left stop
  have y : (w.rows calls).order x = 1 := ite_eq_left stop
  have low : ¬Boot.live x := fun k => k.1 old
  rw [show c = (w.rows calls).out x from
    (Boot.executed (w.rows calls) x).trans (ite_eq_right low)]
  refine ⟨?_,?_,?_⟩
  · funext i
    exact ((w.rows calls).utility x i).trans (by rw [z,Nat.zero_testBit])
  · exact ((w.rows calls).tag x true).trans (by rw [y]; rfl)
  exact ((w.rows calls).tag x false).trans (by rw [y]; rfl)

theorem sealedBirth : SealGoal := by
  intro p m v x j b h
  let w := machine v
  let q := x.slots.bus x.bottom
  let c := Boot.out (w.rows calls) x
  let y := Twenty.bulk (Upper.alphabet x.s (Upper.aux x.bottom x.slots))
    (Upper.project x.bottom x.slots) x.data
  obtain ⟨z,f,t⟩ := clear x w (by rw [h.2.1];rfl)
  have k : q.controlOf c = Binary.code (Control.Natal.print x.s b) := by
    have done : (Table.output w x).1 = Control.Natal.print x.s b :=
      (v.control (extra m) (suffix m) x h.1).trans (written h Control.Natal.newborn p)
    exact (Table.executed w x h.1).1.symm.trans (congrArg Binary.code done)
  apply Upper.separate x.bottom x.slots
  exact (w.correct calls x.bottom x.slots x.data h.1).trans
    (q.clear_project c y _ k z f t).symm

end
end Gacs.Paper.Frontier.Newborn
