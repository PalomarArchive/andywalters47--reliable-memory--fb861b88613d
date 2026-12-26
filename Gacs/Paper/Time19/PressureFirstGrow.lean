module

public import Gacs.Paper.Time19.PressureFlagNow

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

theorem almost.span {s : Level} {x : Cell s} (v : almost x) (room : 400000000 ≤ s.plan.R)
    (pos : 0 < x.size.val) (margin : headroom (stamp x) s.plan.R) :
    x.stageStart.val + x.size.val < x.age.val ∧ x.age.val + x.size.val < x.stageEnd.val := by
  have raw : stamp x = rawStamp x :=
    ite_eq_right (lt_trans (Nat.lt_succ_self _) v.1).ne
  rw [raw] at margin
  change s.plan.R * x.size.val ≤ 3*(x.stageEnd.val - x.stageStart.val) at margin
  have low := Nat.mul_le_mul_right x.size.val room
  unfold almost at v
  omega

theorem almost.gate {s : Level} {d : D s} (v : almost d.core.val) (good : proper d) :
    (stamp d.core.val).gate ≤ d.core.val.age.val + 1 := by
  have raw : stamp d.core.val = rawStamp d.core.val :=
    ite_eq_right (lt_trans (Nat.lt_succ_self _) v.1).ne
  rw [raw]
  change threshold d ≤ _
  by_contra! small
  have phase := good.2.1 small
  rw [threshold,phase,Nat.add_sub_cancel_left] at small
  exact small.ne v.2

theorem firstGrow : FirstGrow := by
  intro seed g e c t ok i st v
  obtain ⟨k,mid,core,lo,hi⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) st
  have good := st.ready seed ok.clear ok.cap le_rfl
  have after : (stamp (col e.j c i.val t).core.val).gate ≤ datedAge e c i t+1 := v.gate good
  have same := st.sameFront seed ok mid after
  have dist := (ok.bound seed mid st).trans_eq same.symm
  obtain ⟨early,late⟩ := v.span (huge g) good.2.2.1 (header seed g e c t ok i st)
  change (col e.j c i.val t).core.val.stageStart.val + sizeAt e c i t < datedAge e c i t at early
  change datedAge e c i t + sizeAt e c i t < _ at late
  obtain ⟨f,book⟩ := ok.rules
  have first : stamp (col e.j c i.val t).core.val = rawStamp (col e.j c i.val t).core.val :=
    ite_eq_right (lt_trans (Nat.lt_succ_self _) v.1).ne
  have body : stamp (col e.j c k.val t).core.val = rawStamp (col e.j c i.val t).core.val := by
    rw [book t le_rfl k core,Stamp.persist lo,←book t le_rfl i st,first]
    · rw [←book t le_rfl i st,first]
      exact (hi.trans (Nat.add_le_add_left dist _)).trans_lt late
    rw [←book t le_rfl i st];exact after
  have mature : (stamp (col e.j c k.val t).core.val).start + drift e.j.s i <
      datedAge e c k t := by
    rw [body]
    exact (Nat.add_le_add_left dist _).trans_lt (early.trans_le lo)
  have valid := Pressure.raw (x:=(col e.j c k.val t).core.val) (le_self_add.trans_lt mature)
  exact ⟨k,mid,core,valid.symm.trans body,flagNow seed ok mid core st mature⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
