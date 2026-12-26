module

public import Gacs.Paper.Time19.PressureBackStage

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

theorem censusAt.before (h : censusAt e c k u) :
    beforeSize (col e.j c k.val u) := ⟨h.1.on,(Nat.lt_succ_self _).trans_eq h.2⟩

theorem censusAt.mature (h : censusAt e c k u) (seed : Seeded) (ok : Ordered e c u) :
    (col e.j c k.val u).core.val.stageStart.val + 1000000 * sizeAt e c k u + 10 ≤
      datedAge e c k u := by
  have good := h.1.ready seed ok.clear ok.cap le_rfl
  have price : 400000000*sizeAt e c k u ≤ ((installed g).lev e.j.n).plan.R *
      (col e.j c k.val u).core.val.size.val := Nat.mul_le_mul_right _ (huge g)
  have pos : 0 < sizeAt e c k u := good.2.2.1
  have due := h.2
  rw [threshold,good.2.1 h.before.2,Nat.add_sub_cancel_left] at due
  omega

theorem censusAt.raw (h : censusAt e c k u) (seed : Seeded) (ok : Ordered e c u) :
    stamp (col e.j c k.val u).core.val = rawStamp (col e.j c k.val u).core.val := by
  have valid := (h.1.valid seed ok.cap ok.clear).2.2
  have finish : datedAge e c k u < (col e.j c k.val u).core.val.stageEnd.val := by
    have due := h.2
    unfold threshold at due
    have first := (h.1.valid seed ok.cap ok.clear).1
    omega
  exact ite_eq_right finish.ne

theorem Counting.range (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) :
    datedAge e c i u ≤ datedAge e c k u ∧ datedAge e c k u ≤ datedAge e c i u + sizeAt e c k u := by
  obtain ⟨p,eq,_,lo,hi⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) st
  obtain rfl : p = k := Subtype.ext (eq.trans h.mid.symm)
  exact ⟨lo,hi.trans (Nat.add_le_add_left (ok.bound seed eq st) _)⟩

theorem Counting.sameStage (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) :
    (col e.j c i.val u).core.val.stageStart = (col e.j c k.val u).core.val.stageStart ∧
    (col e.j c i.val u).core.val.stageEnd = (col e.j c k.val u).core.val.stageEnd := by
  obtain ⟨f,book⟩ := ok.rules
  obtain ⟨lo,hi⟩ := h.range seed ok st
  have span := h.read.mature seed ok
  have start : (Stamp.series e.j.s.plan.R f (datedAge e c k u)).start < datedAge e c i u := by
    rw [←book _ le_rfl k h.read.1,h.read.raw seed ok]
    change (col e.j c k.val u).core.val.stageStart.val < _
    omega
  obtain ⟨a,d⟩ := Stamp.back lo start
  have sharp := a.trans_lt start
  rw [←book _ le_rfl i st] at sharp
  rw [←book _ le_rfl i st,←book _ le_rfl k h.read.1,Pressure.raw sharp,h.read.raw seed ok] at a d
  exact ⟨Fin.ext a,Fin.ext d⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
