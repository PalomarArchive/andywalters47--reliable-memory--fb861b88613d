module

public import Gacs.Paper.Time19.PressureHeader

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

theorem Stamp.lastGate (early : a ≤ n) (changed : (Stamp.series R f a).width ≠
    (Stamp.series R f n).width) : ∃ d, a ≤ d ∧ d < n ∧ d+2=(Stamp.series R f d).gate ∧
      f d = (Stamp.series R f n).width := by
  induction n,early using Nat.le_induction with
  | base => exact (changed rfl).elim
  | succ n first ih =>
    rw [Stamp.series,Stamp.later,Stamp.width_roll] at changed ⊢
    split at changed
    · rename_i paid
      exact ⟨n,first,Nat.lt_succ_self _,paid,by rw [ite_eq_left paid];rfl⟩
    rename_i quiet
    obtain ⟨w,lo,hi,gate,value⟩ := ih changed
    exact ⟨w,lo,hi.trans (Nat.lt_succ_self _),gate,by rw [ite_eq_right quiet];exact value⟩

theorem stands.sameFront (st : stands e c i b) (seed : Seeded) (ok : Ordered e c b)
    (mid : k.val = center e.j.s)
    (after : (stamp (col e.j c i.val b).core.val).gate ≤ datedAge e c i b + 1) :
    sizeAt e c i b = sizeAt e c k b := by
  obtain ⟨f,h⟩ := common_proof seed g e c b ok.cap ok.clear
  have book := uniformRecord seed g e c b ok.cap ok.clear f h
  obtain ⟨z,eq,core,lo,hi⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) st
  obtain rfl : z = k := Subtype.ext (eq.trans mid.symm)
  have dist := ok.bound seed eq st
  by_contra changed
  have y : (Stamp.series e.j.s.plan.R f (datedAge e c i b)).width ≠
      (Stamp.series e.j.s.plan.R f (datedAge e c z b)).width := by
    rw [←book.width le_rfl st,←book.width le_rfl core]
    exact changed
  obtain ⟨d,low,high,gate,same⟩ := Stamp.lastGate lo y
  obtain ⟨q,tq,hold,age⟩ := witnessed seed ok.cap ok.clear core eq d high.le
  have identity := book q tq z hold
  rw [age] at identity
  have counted : Counting e c z q := by
    refine ⟨eq,hold,?_⟩
    have valid := hold.valid seed (tq.trans ok.cap) (ok.clear.earlier tq)
    have pos := (hold.ready seed ok.clear ok.cap tq).2.2.1
    apply (stampValid valid pos (huge g)).2.mp
    change datedAge e c z q + 2 = _
    rw [identity,age,gate]
  have large := reportBound seed (tq.trans ok.cap) (ok.clear.earlier tq) (book.before tq)
    (fun _ h₁ => ok.paired _ (h₁.trans tq)) hold eq
  have old := counted.read.mature seed (ok.before tq)
  have value : reading e c z q = sizeAt e c z b := by
    rw [sizeAt,book.width le_rfl core,←same,←age]
    exact (h q tq z counted.read).symm
  have base : (Stamp.series e.j.s.plan.R f d).start < datedAge e c i b := by
    rw [←identity,counted.read.raw seed (ok.before tq)]
    change (col e.j c z.val q).core.val.stageStart.val < _
    omega
  obtain ⟨first,last⟩ := Stamp.back low base
  rw [book b le_rfl i st,Stamp.gate,first,last] at after
  unfold Stamp.gate at gate
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
