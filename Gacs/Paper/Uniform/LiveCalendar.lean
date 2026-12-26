module

public import Gacs.Paper.Uniform.LiveInstall

/-! I → F. Size and cost expressions shared by both
branches of the issued task. These are computed from the
radius, period and packet parameters. No stage clock is an
extra local register. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

def Schedule.branch {m k i j : ℕ} {a b : Sample → Task}
    {p : Sample → Prop} [DecidablePred p] (d : ℕ)
    (c : Test m k p) (x : Schedule m i a) (y : Schedule m j b)
    (hc : k ≤ d := by decide) (hx : i ≤ d := by decide) (hy : j ≤ d := by decide) :
    Schedule m (d+2) (fun t => if p t then a t else b t) :=
  Schedule.choose (p := p) (c.widen hc) (x.widen hx) (y.widen hy)

namespace Calendar
open Access

variable (m : ℕ) (p : Plan)

def Q (k : ℕ) : Form m 2 (fun t => k*t.s.Q) := (Form.const k).mul (Names.address m)
def length : Form m 6 (fun t => span t.s) := Form.use Names.length
def total : Form m 4 (fun t => t.s.next.P) := Form.use Names.upperPackets
def fee : Form m 2 (fun t => (visit p t).code) := Q m (p.setup+42)
def multiple (i : ℕ) : Form m 3 (fun t => i*(visit p t).code) :=
  (Form.const i).mul (fee m p)
def gap : Form m 2 (fun t => (visit p t).gap) := Q m 120

def budget : Form m 4 (fun t => (visit p t).gap+2*(visit p t).code) :=
  (gap m p).widen.add (multiple m p 2)
def legal : Form m 6 (fun t => (visit p t).legalPeriod) :=
  ((Form.const 3).mul (budget m p)).add (Names.address m).widen

def run (update : Bool) : Form m 8 (fun t => (visit p t).runSlice update) := by
  cases update
  · exact (gap m p).widen.add (multiple m p 4).widen
  exact (gap m p).widen.add ((multiple m p 8).widen.add (length m))

def cycle (update : Bool) : Form m 13 (fun t => (visit p t).cycle update) :=
  let a := (Q m 60).widen.add ((Form.const 3).mul (run m p update))
  let b := (a.add (Names.address m).widen).add (Q m 60).widen
  by cases update
     · exact b.add (Form.const 0)
     exact b.add (Q m 80).widen

def refresh : Form m 15 (fun t => (visit p t).refreshCost) :=
  (Q m 100).widen.add ((total m).widen.mul (cycle m p true))

def count : Form m 1 (fun t => Twenty.mailCount t.s) := Names.count m

def drawers : Form m 3 (fun t => (visit p t).drawers) :=
  (count m).widen.mul (Q m 81)

def pass : Form m 6 (fun t => (visit p t).passCost) :=
  (((gap m p).add (Q m 81)).add (multiple m p 9)).add (drawers m p).widen |>.widen

def elapsed : Form m 63 (fun t => (current t).head.age-t.s.process) :=
  (Access.age m).sub ((Form.use (f := fun t => t.s.process) Template.process).widen)

end Calendar
end
end Gacs.Paper.Uniform.Live
