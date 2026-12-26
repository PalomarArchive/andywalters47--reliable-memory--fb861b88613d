module

public import Gacs.Paper.Uniform.LiveCircuit

/-! I → F. The selected drawer places its inputs by actual
§18 copies. One fixed staging slot computes the selected
gate before the return copy. The visible scalar position
test constrains precisely the local calculation window. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Template Access
open Schedule (branch)
open scoped Classical
noncomputable section

def operate (v : Visit) (j age : ℕ) (k : Circuit) : Task :=
  let l := age/(20*v.s.Q)
  let arg := k.args l
  if age < 60*v.s.Q then
    if arg.isSome then
      Live.copy (transferOne v.s (low (arg.getD (0,0)).1) (loadSlot l)
        (arg.getD (0,0)).2 0 (span v.s) (age%(20*v.s.Q)))
    else blank
  else if age < 61*v.s.Q then
    if v.point 0 (span v.s) then assign (fun o => o.act answer k.gate)
    else blank
  else
    Live.copy (transferOne v.s answer (low resultSlot) 0 (j*span v.s) (span v.s)
      (age-61*v.s.Q))

theorem doOne (v : Visit) {n w : ℕ} (c : Twenty.Command v.s n w) (j : Twenty.Box v.s)
    (age : ℕ) : v.doOne c j age = operate v j.val age (circuit c j) := by
  simp only [Visit.doOne,operate]
  split
  · rcases (circuit c j).args (age / (20*v.s.Q)) with _|⟨i,k⟩ <;> rfl
  rfl

variable {m : ℕ} (p : Plan) {j a : Sample → ℕ}

def inside (m : ℕ) : Flag m 67 (fun t => (visit p t).point 0 (span t.s)) :=
  Test.flag (Test.adjust (Test.both (nonnegative m)
    ((ordinal m).lt (Calendar.length m).widen)) (by
      intro t _
      rw [addr]
      unfold visit
      dsimp only
      omega))

def operation (slot : Form m 72 j) (age : Form m 72 a) {r : Sample → Circuit}
    (b : Board m 116 (fun t => a t / (20 * t.s.Q)) r) :
    Schedule m 122 (fun t => operate (visit p t) (j t) (a t) (r t)) := by
  let l := age.div (Calendar.Q m 20).widen
  let src := b.source
  let target := ((Form.const 22).add l).box (Flag.bit false)
  let first := Schedule.copy <| Flight.straight (src.piece.box (Flag.bit false)) target.widen
    src.slot.widen (Form.const 0) (Calendar.length m).widen
    ((age.mod (Calendar.Q m 20).widen).widen)
  let read := branch 118 (Flag.yes src.present) first Schedule.stop
  let gate := Schedule.act (m := m) (d := 115) (f := fun t o =>
      o.act answer (r t).gate)
    ⟨Wiring.clear.set answer b.apply,fun t o => patch_act o {} _ _ (b.real t)⟩
  let applyGate := branch 116 (Flag.yes (inside p m)) gate Schedule.stop
  let last := Schedule.copy <| Flight.straight
    (Form.const answer) (Form.const (low resultSlot))
    (Form.const 0) ((slot.mul (Calendar.length m).widen).widen (e := 76))
    (Calendar.length m).widen (age.sub (Calendar.Q m 61).widen)
  let write := branch 118 (age.lt (Calendar.Q m 61).widen) applyGate last
  exact branch 120 (age.lt (Calendar.Q m 60).widen) read write

def fill (age : Form m 70 a) :
    Schedule m 124 (fun t => (visit p t).fillBank (signal t) (a t)) := by
  let idx := age.div (Calendar.Q m 81).widen
  let z := age.mod (Calendar.Q m 81).widen
  let b := Board.output ((z.div (Calendar.Q m 20).widen).widen (e := 75)) idx.widen
  let step := operation p idx.widen z.widen b
  exact (branch 122 (idx.lt (Calendar.count m).widen) step Schedule.stop).rename (by
    intro t
    simp only [Visit.fillBank,Visit.perDrawer,visit,doOne]
    split
    · rename_i h
      exact congrArg (operate (visit p t) _ _) (chosen t ⟨_,h⟩).symm
    rfl)

end
end Gacs.Paper.Uniform.Live.Instruction
