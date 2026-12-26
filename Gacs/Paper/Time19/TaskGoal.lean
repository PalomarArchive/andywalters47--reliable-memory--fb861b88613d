module

public import Gacs.Paper.Time19.FromSource
public import Gacs.Paper.Gap15.Handover
public import Gacs.Paper.Frontier.WorkIsland

/-! §20.2(5). The existing entry induction supplies Seeded. No clock or
successful Randomize step is assumed in this cut. The two remaining
cases at a physical work interval retain the original random guard. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

def Seeded : Prop := ∀ g (j : Stage (installed g) g.val), j.startBirth
def FromBirth : Prop := Seeded → Protected

variable (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)

def Fresh := freshCore (installed g).base j.n e.x e.a j.w

def Occupied := j.U.L.present (decoded j.r j.h e.x e.v)

def Paid :=
  ∃ i, Precursor (installed g) j.n e.x e.a e.u j.w i ∧
    InstalledAt g j.trial j.n e.x j.w e.v (i + delay (installed g).plan j.n)

def Clear : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task), j.startBirth →
    Fresh g e → Occupied g e → e.clearWork → Paid g e

def Struck : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task), j.startBirth →
    Fresh g e → Occupied g e → e.oneIsland → Paid g e

def FromTasks : Prop := Seeded → Clear → Struck → Draw sampler
end
end Gacs.Paper.Frontier.Time19
