module

public import Gacs.Paper.Uniform.LiveParityFlow

/-! §19.1. All columns actually issue the three banks' check on the six passes. Only the pre-Process row invariant is used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def turns (p : Plan) (s : Level) (h : Index) := first (visitAt p s 0) h

theorem opening (md : p.mode = .guarded) (paid : calendarFee p.setup ≤ s.next.plan.R)
    (rdy : p.setup = 305) (root : Turn.seat s.next x = 0) (h : Index) :
    callsAt V D x (turns p s h)
      (BusRun.head s.next .complement (whole Slot.decoded) (Slot.check h.2.val)) := by
  intro i b t l u
  let w := visitAt p s i
  have addr : Wave.inside s.next i := ⟨by omega,by omega⟩
  have mn : s.next.compute ≤ turns p s h := (range w h).1
  have f : fee s.next = w.code := by unfold w visitAt;rw [rdy];rfl
  have mx : turns p s h + fee s.next ≤ ready w := by rw [f];exact (range w h).2.2
  have gg : ready w + 2*s.next.Q < s.next.process := space (v:=w) paid
  have near := sides _ _ addr
  have due : t < 132*s.next.process := by unfold Wave.count at u;omega
  have cl := D.initial V due.le (Wave.warm (mn.trans l))
  have z := stages s.next
  have lt : Wave.count s.next i t+1 < s.next.process := by omega
  have d : Wave.count s.next i t+1 < s.next.U := by omega
  refine ⟨cl,BusRun.issue b md root cl (mn.trans l) d (ne_of_lt lt) ?_⟩
  let Z := (D.site V x t i).blur
  have here : (current Z).head.member = true := decide_eq_true (Seed.member cl _ _)
  have ag : (current Z).head.age = Wave.count s.next i t :=
    (Seed.located cl root addr).2.trans (Nat.mod_eq_of_lt (by omega))
  have vi : Access.visit p Z = w := by
    have a : (current Z).head.addr = i := (Seed.located cl root addr).1
    rw [Access.visit,a];rfl
  change Access.job p Z = _
  rw [Access.job,vi,Visit.issue,ag,ite_eq_right (not_and_of_not_left _ (by
    change ¬s.next.process ≤ Wave.count s.next i t;omega)),ite_eq_left here]
  have g : Wave.count s.next i t - turns p s h < w.code := by omega
  have k := (scheduled (v:=w) paid h g).1
  change w.compute (clock s.next (turns p s h + _)) = _ at k
  rw [Nat.add_sub_of_le l] at k
  exact k


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

