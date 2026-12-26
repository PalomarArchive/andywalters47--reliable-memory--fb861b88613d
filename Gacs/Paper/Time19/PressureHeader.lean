module

public import Gacs.Paper.Time19.PressureForwardGoal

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
variable {a n R : ℕ} {f : ℕ → ℕ}

theorem headroom.roll {z : Stamp} (h : headroom z R) : headroom (z.roll R n) R := by
  unfold Stamp.roll
  split
  · unfold headroom
    simp only [Nat.add_sub_cancel_left]
    omega
  exact h

theorem Counting.header (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u) :
    headroom ((stamp (col e.j c k.val u).core.val).changed (reading e c k u)) e.j.s.plan.R := by
  have st := h.read.1
  have good := st.ready seed ok.clear ok.cap le_rfl
  obtain ⟨_,book⟩ := ok.rules
  have limit := reportBound seed ok.cap ok.clear book ok.paired st h.mid
  have pos : 0 < sizeAt e c k u := good.2.2.1
  have bound : reading e c k u ≤ 3 * sizeAt e c k u := by omega
  rw [h.read.raw seed ok]
  change e.j.s.plan.R * reading e c k u ≤ 3*((col e.j c k.val u).core.val.stageEnd.val -
    (col e.j c k.val u).core.val.stageStart.val)
  rw [good.2.1 h.read.before.2,Nat.add_sub_cancel_left]
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by rw [mul_left_comm];rfl)

theorem allHeaders (seed : Seeded) (ok : Ordered e c b) (h : consistent e c b f)
    (st : stands e c k b) (mid : k.val = center e.j.s) (before : n ≤ datedAge e c k b) :
    headroom (Stamp.series e.j.s.plan.R f n) e.j.s.plan.R := by
  induction n with
  | zero =>
    rw [Stamp.series]
    unfold headroom
    simp only [mul_one,Nat.sub_zero]
    omega
  | succ n ih =>
    have past := Nat.le_of_succ_le before
    have prev := ih past
    rw [Stamp.series,Stamp.later]
    apply headroom.roll
    split
    · rename_i gate
      obtain ⟨u,early,old,age⟩ := witnessed seed ok.cap ok.clear st mid n past
      have same := uniformRecord seed g e c b ok.cap ok.clear f h u early k old
      rw [age] at same
      rw [←same] at gate ⊢
      have due : Counting e c k u := by
        refine ⟨mid,old,?_⟩
        have valid := old.valid seed (early.trans ok.cap) (ok.clear.earlier early)
        have pos := (old.ready seed ok.clear ok.cap early).2.2.1
        apply (stampValid valid pos (huge g)).2.mp
        change datedAge e c k u + 2 = _
        exact (congrArg (·+2) age).trans gate
      have pay : f n = reading e c k u := by rw [←age];exact h u early k due.read
      rw [pay]
      exact due.header seed (ok.before early)
    exact prev

theorem header : Header := by
  intro seed g e c b ok i old
  obtain ⟨f,h⟩ := common_proof seed g e c b ok.cap ok.clear
  obtain ⟨k,mid,core,lo,_⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) old
  rw [uniformRecord seed g e c b ok.cap ok.clear f h b le_rfl i old]
  exact allHeaders seed ok h core mid lo

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
