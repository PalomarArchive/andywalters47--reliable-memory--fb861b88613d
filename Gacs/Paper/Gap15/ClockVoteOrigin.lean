module

public import Gacs.Paper.Gap15.ClockVoteScar

/-! G · §16.4 → §§19–20. A retirement split in the first undamaged passage of a captured wait forces actual contrary vote panels. For a passage after a strike we also admit that an elector had already reached Process minus one when the passage began. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

variable {panel : Panel j}

theorem lead_time (h : a+(lead j.s:Time)*j.s.high ≤ b) : a+j.s.high ≤ b := by
  have l : 1 ≤ lead j.s := by unfold lead; omega
  apply le_trans _ h
  apply add_le_add le_rfl
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast l)

variable {q : j.Pending}
theorem first (law : readsFrom j panel) (f : Gap15.funded j.s)
    (room : 400000000 ≤ j.s.plan.R)
    (stamp : q.Record q.v w v) (cost : 3*j.s.high ≤ w)
    (dis : q.dissentAt w t q.v) :
    conflict j panel q.y (Pending.seedAt j.s w) t := by
  obtain ⟨_,run,split⟩ := dis
  exact direct law (q.body f run.1.2) room
    (stamp.settled_before cost _ ⟨le_rfl,le_self_add.trans (Pending.seed_date cost).le⟩).2 (lead_time run.2.1) run.2.2 split

def already (j : Stage p e) (o : ℤ) (a : Time) :=
  ∃ k < j.s.Q, j.s.process ≤ ageAt j (Nineteen.place j.s o k) a + 1

theorem second (law : readsFrom j panel) (f : Gap15.funded j.s)
    (room : 400000000 ≤ j.s.plan.R) (dis : q.splitVote a t k) :
    conflict j panel q.y a t ∨ already j q.y a := by
  by_cases start : already j q.y a
  · exact .inr start
  obtain ⟨_,strip,late,high,bad⟩ := dis
  exact .inl (crossing law (q.body f strip) room
    (fun i on => lt_of_not_ge fun err => start ⟨i,on,err⟩) (lead_time late) high bad)

end Ballot
end Stage

end
end Gacs.Paper.Frontier
