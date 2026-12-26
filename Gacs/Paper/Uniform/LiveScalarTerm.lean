module

public import Gacs.Paper.Uniform.LiveScalarWindows

/-! §19.5–7. Each low narrow bit on a finished arithmetic pass is exactly the last prepared scalar, including the two Cpt and Rand terminal cases. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable {start dst : ℕ} {scope : Scope} {src : Track}
    (c : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (l : dst < 30 ∨ dst = drawSlot) (kind : scalarKind scope)
    (req : callsAt v d x start (BusRun.head s.next scope src dst))
include c cap ok codec l kind req

theorem output (b : j < s.next.Q) :
    registers v d x (date s.next j (start+Pulse.fee s.next)) j (Live.low dst) =
      registers v d x (date s.next j (Pulse.endAge s.next start)) j Header.prepared := by
  have o : Paid s.next (Header.atLevel s.next dst) (Live.low dst) (Pulse.fee s.next) := by
    rcases l with a|rfl
    · exact Pulse.header (s:=s.next) ok a
    exact Pulse.draw (s:=s.next) ok
  have e := heading (input:=src) codec l kind (Lane.narrow (s:=s))
  have f := BusRun.call c cap o req .narrow _ e
  have m := (Pulse.phase o f).sent o.slots (i:=j) b
  rw [Nat.zero_add] at m
  have z := (Pulse.rest o f b o.low).trans m
  rw [Pulse.trace,Pulse.read _ o.src,Nat.mul_zero,Nat.add_zero] at z
  exact z

omit cap ok in
theorem initial (b : j < s.next.Q) (e : Pulse.own k)
    (lo : start ≤ Wave.count s.next j t)
    (hi : Wave.count s.next j t < Pulse.endAge s.next start) :
    registers v d x (t+1) j k = actBit (BusRun.pin v d x t j)
      (registers v d x t j k)
      ((Syntax.prepareNarrow (BusRun.head s.next scope src dst j
        (Wave.count s.next j t-start))).action k) := by
  have age : Wave.count s.next j t-start < 2*s.next.Q := by unfold Pulse.endAge at hi;omega
  obtain ⟨cl,paid⟩ := req j b t lo (by unfold Pulse.endAge at hi;simp only [Pulse.fee,Visit.code];omega)
  let U := BusRun.head s.next scope src dst j (Wave.count s.next j t-start)
  have eq : scalarJob U (p.codec U).narrow = Syntax.prepareNarrow U := by
    have u := heading (input:=src) codec l kind (Lane.narrow (s:=s)) j (Wave.count s.next j t-start)
    rw [Syntax.execute,ite_eq_left (show Wave.count s.next j t-start <
        2*(Header.atLevel s.next dst).N from age)] at u
    exact u
  change _ = actBit _ _ ((Syntax.prepareNarrow U).action k)
  rw [← eq]
  have np : ∀ b, U.scope ≠ .payload b := by
    intro b q
    have q' : scope = .payload b := q
    rcases kind with r|r|r <;> rw [r] at q' <;> exact Scope.noConfusion q'
  apply first_pin c cl paid np e
  rw [eq]
  unfold Syntax.prepareNarrow; split <;> rfl


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

