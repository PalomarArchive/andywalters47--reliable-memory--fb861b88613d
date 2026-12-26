module

public import Gacs.Paper.Time19.TaskGoal
public import Gacs.Paper.Frontier.WorkBandExecution

/-! §19.7 → §20.2(5). Use a single real decision interval obtained
from the first capture. The schedule owes the exact bit copied on
that interval. The caller supplies no information about that bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open WorkBand Stage Stage.Pending
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) (hi : Time)

def replay := Finish.toss (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi

def Printed :=
  ∃ z, Nineteen.close j.r.tracks.util (Nineteen.block j.s j.L j.h e.x e.v)
    (((installed g).wire j.n).store (replay g e hi) z)

structure Period : Prop where
  strip : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2)
  date : e.u ∈ Set.Icc (seedAt j.s e.u) hi
  paid : seedAt j.s e.u + (lead j.s:Time)*j.s.high ≤ hi
  last : hi ≤ e.v

def Header : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) hi, j.startBirth →
    Occupied g e → e.clearWork → Period g e hi → Printed g e hi

def Uses :=
  ∃ i k t, Precursor (installed g) j.n e.x e.a e.u j.w i ∧
    Ten.dates12 j.L.L j.M.P j.h e.x (i+delay (installed g).plan j.n:ℕ) k t ∧
      j.L.L.present (j.h e.x t) ∧ replay g e hi = SelfOrg.bitAt (installed g).orbit j.n e.x j.w t

def Pulse : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) hi, j.startBirth →
    e.clearWork → Period g e hi → Uses g e hi

def FromPeriod : Prop := Pulse → Clear
end
end Gacs.Paper.Frontier.Time19
