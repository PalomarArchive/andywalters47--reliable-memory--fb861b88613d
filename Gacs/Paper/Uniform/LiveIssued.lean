module

public import Gacs.Paper.Uniform.LivePass

/-! I → F. Compile every branch of the issued task.
The only remaining terms in this layer implement individual
codec rows. No schedule, courier or old order interpreter
is supplied as a parameter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Calendar
open Access Instruction
open Schedule (branch)

variable (m : ℕ) (p : Plan)

def baseAge : Form m 62 (fun t => Rain.base t.s) :=
  ((Form.use (m:=m) (f:=fun t => t.s.U) sizeU).widen.sub (Calendar.Q m 10496)).widen

def active : Flag m 68 (fun t => Rain.due (visit p t) (current t).head) :=
  let h : Flag m 65 (fun t => (current t).head.live) :=
    Form.use (Bit.ofGate (Template.livingAt none))
  let l := (baseAge m).le (Access.age m)
  let r := (Access.age m).widen.lt ((baseAge m).add (Calendar.Q m 8000).widen)
  Flag.both h.widen (Test.flag (Test.both l.widen r))

/-- Both destinations use the three old bank signals. -/
def poll : Schedule m 1 (fun _ => Rain.poll) :=
  let both : Stencil m 1 (fun _ o =>
      (o.majority Slot.util (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).majority
        Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)) :=
    ⟨(Wiring.clear.vote Slot.util (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).vote
       Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2),by
      intro x o
      rw [patch_vote,patch_vote,patch_nil]⟩
  Schedule.act both

def fill {d : ℕ} {a : Sample → Task} (v : Schedule m d a) (h : d ≤ 108 := by decide) :
    Schedule m 110 (fun t => Rain.mark (visit p t) (current t).head (a t)) :=
  let tick := ((Access.age m).sub (baseAge m)).div (Form.const 5)
  let len := (Calendar.Q m 512).widen (e:=64)
  let near := tick.lt ((Form.const 3).mul (Calendar.Q m 512)).widen
  let toBank := (Form.const 5).add (tick.div len)
  let paint := Schedule.encode p .color .color toBank (tick.mod len).widen
  let job := branch 80 near paint (poll m)
  branch 108 (Flag.yes (active m p)) job v (hy:=h)

theorem separate (a b c : Bool) (d : Prop) [Decidable d] (u v w x y : Task) :
    (if (a || b) then (if a then u else v) else
      (if c then w else if d then x else y)) =
    (if a then u else if b then v else if c then w else if d then x else y) := by
  cases a <;> cases b <;> rfl

def proc : Schedule m 142 (fun t =>
    Visit.proc (visit p t) (utility t.s.next) (current t).head (current t).old.votes.order) := by
  let a := mode m
  let b := Flag.neg (member m)
  let c := Flag.yes (((oldOrder m).mod (Form.const 4)).same (Form.const 1))
  let act := branch 136 ((elapsed m).lt (refresh m p).widen) (reload p m) (after p m)
  let standard := branch 138 c (wipe m p) act
  let marked := branch 110 (Flag.yes a) (fill m p (lift m p)) (fill m p Schedule.stop)
  exact (branch 140 (Flag.yes (Flag.either a b.widen)) marked standard).rename (by
    intro t
    exact separate _ _ _ _ _ _ _ _ _)

def issued (m : ℕ) (p : Plan) : Schedule m 144 (job p) := by
  let age := Access.age m
  let a := (Form.use (m:=m) (f := fun t => t.s.process) Template.process).widen (e:=62)
  let b := (Form.use (m:=m) (f := fun t => t.s.growing) Template.growing).widen (e:=62)
  let c := Test.both (a.le age) (age.lt b)
  let low := branch 96 (Flag.yes (member m)) (compute m p) Schedule.stop
  exact branch 142 c (proc m p) low

end Calendar

def Access.terms (m : ℕ) (p : Access.Plan) (arm : Access.Arm p m)
    (r : Access.CircuitRows p m (Calendar.issued m p).request.name) : Access.Literal p m :=
  Access.install p arm (Calendar.issued m p) r

end
end Gacs.Paper.Uniform.Live
