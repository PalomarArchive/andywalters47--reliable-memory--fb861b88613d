module

public import Gacs.Paper.Time19.PressureAfterCount

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {j : Address e.j.s} {f : ℕ → ℕ}

theorem followsCount.endAge (d : followsCount e c k u i b) (seed : Seeded)
    (ok : Ordered e c b) (st : stands e c j t) (dt : t ≤ b) :
    datedAge e c j t < (col e.j c k.val u).core.val.stageEnd.val := by
  have known := already seed g e c b ok k u i d
  obtain ⟨h,early,live,eq⟩ := d
  have old := ok.before early
  have endAt := h.belowLimit seed old
  have depth := old.bound seed h.mid known
  obtain ⟨p,pmid,_,_,high⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) live.1
  have here := ok.clear.stay seed ok.cap st dt le_rfl
  obtain ⟨z,zmid,_,low,_⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) here
  obtain rfl : z = p := Subtype.ext (zmid.trans pmid.symm)
  exact (agesForward seed ok.cap ok.clear st dt).trans_lt
    (low.trans_lt (high.trans_lt ((Nat.add_le_add eq.le depth).trans_lt endAt)))

theorem followsCount.written (d : followsCount e c k u i b) (seed : Seeded)
    (ok : Ordered e c b) (book : records e c b f) (st : stands e c j t) (dt : t ≤ b)
    (after : datedAge e c k u < datedAge e c j t) :
    rawStamp (col e.j c j.val t).core.val =
      Stamp.series e.j.s.plan.R f (datedAge e c k u + 1) := by
  have h := d.1
  have early := d.2.1
  have old := ok.before early
  have duration : Stamp.series e.j.s.plan.R f (datedAge e c k u) =
      rawStamp (col e.j c k.val u).core.val :=
    (book u early _ h.read.1).symm.trans (h.read.raw seed old)
  have gate : datedAge e c k u + 2 = (Stamp.series e.j.s.plan.R f (datedAge e c k u)).gate :=
    by rw [duration];exact h.read.2
  have before : datedAge e c j t < (Stamp.series e.j.s.plan.R f (datedAge e c k u)).limit :=
    by rw [duration];exact d.endAge seed ok st dt
  have sharp : (stamp (col e.j c j.val t).core.val).start < datedAge e c j t := by
    rw [book _ dt _ st,(Stamp.forward after.le before).1,duration]
    exact (h.read.1.valid seed old.cap old.clear).2.1.trans_lt after
  rw [←Pressure.raw sharp,book _ dt _ st]
  exact Stamp.afterGate after before gate

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
