module

public import Gacs.Paper.Uniform.FixedWrite

/-! I → F, Algorithms 19.5 and 19.7. Use the actual §12.3
Compute interval. Split it into three repetitions. Within a
repetition reserve two quarters for preparation, reset at the
midpoint, and leave one idle age after reset before marching.
The last quarter is reserved for collecting the outputs.
Scheduling a step does not assert that it is served. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

def span (s : Level) := s.compute / 3
def unit (s : Level) := span s / 4

variable (x : Sample)
def age := x.data.center.2.1.core.val.age.val
def block := (age x - x.s.compute) / span x.s
def tick := (age x - x.s.compute) % span x.s
def active := x.s.compute ≤ age x ∧ age x < x.s.process
def reset := active x ∧ tick x = 2 * unit x.s
def running := active x ∧ 2 * unit x.s + 1 < tick x ∧ tick x < 3 * unit x.s
def collect (r : Fin 3) := active x ∧ block x = r.val ∧ 3 * unit x.s + 1 < tick x

def clock : Num 62 age := (headIn none).age
def width : Num 2 (fun x => span x.s) := Num.div compute (Num.lit 3)
def quarter : Num 3 (fun x => unit x.s) := Num.div width (Num.lit 4)
def which : Num 64 block := Num.div (Num.sub clock compute.widen) width.widen
def localTime : Num 64 tick := Num.mod (Num.sub clock compute.widen) width.widen

def enabled : Gate 66 active :=
  Gate.and (Num.le compute.widen clock) (Num.lt clock process.widen)

def twice : Num 4 (fun x => 2 * unit x.s) := Num.mul (Num.lit 2) quarter
def thrice : Num 4 (fun x => 3 * unit x.s) := Num.mul (Num.lit 3) quarter

def atReset : Gate 69 reset := Gate.and enabled.widen (Num.eq localTime twice.widen)
def march : Gate 69 running := Gate.and enabled.widen (Gate.and
  (Num.lt (Num.add twice (Num.lit 1)).widen localTime)
  (Num.lt localTime thrice.widen))

def capture (r : Fin 3) : Gate 70 (fun y => collect y r) :=
  Gate.and enabled.widen (Gate.and (Num.eq which (Num.lit r.val))
    (Num.lt (Num.add thrice (Num.lit 1)).widen localTime).widen)

theorem no_reset (h : running x) : ¬ reset x := by
  intro e
  have := h.2.1
  rw [e.2] at this
  omega

end
end Gacs.Paper.Uniform.Template.Eval
