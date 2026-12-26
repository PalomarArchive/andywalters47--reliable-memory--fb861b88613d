module

public import Gacs.Paper.Uniform.LiveCallerCycle

/-! §19.11. One real call at the copy age reads register 98 on the low information rail or the final reduction register on the high check rail. Later calls preserve this candidate. The Wipe branch is explicitly excluded. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last
variable {i : ℕ} {j : Fin 3} {b : Bool}
variable {d : Control.D s} {mem : Memory} {thread : Thread}

theorem transfer (cap : provides d mem thread) (live : d.kind = .member)
    (ok : Height.Scale s.plan r) (on : d.core.val.addr.val = i) (v : valid s i b)
    (bound : due s < s.growing) (active : mem.votes.order%4 ≠ 1)
    (late : firing s j i b ≤ d.core.val.age.val)
    (out : ¬(Protection.begin (reads d) ≤ d.core.val.age.val ∧
      d.core.val.age.val < Protection.endAt (reads d))) :
    thread (slot j b) = if d.core.val.age.val = firing s j i b then
      mem.narrow (input b) else mem.narrow (slot j b) := by
  have pos : slot j b < Slot.boxes := (ownSlot j b).1.trans (by decide)
  have eq := address j b on
  rw [eq] at late ⊢
  let t := d.core.val.age.val - s.process - (reads d).refreshCost
  let step := command j (reads d) b t
  have installed : Local step := by
    unfold step command
    split
    · exact .copy (inRange b)
    exact .keep
  have l : t = within (reads d) j (pulse (reads d) j b) ↔
      d.core.val.age.val = base (reads d) + within (reads d) j (pulse (reads d) j b) := by
    have r : base (reads d) = s.process + (reads d).refreshCost := rfl
    unfold t;omega
  have past : s.compute ≤ d.core.val.age.val := by
    have r : base (reads d) = s.process + (reads d).refreshCost := rfl
    have := stages s
    omega
  rw [cap out past _ pos (ownSlot j b).2 _ installed]
  · simp only [step,command,l]; split <;> rfl
  intro width
  by_cases lim : d.core.val.age.val < s.growing
  · have x : (reads d).addr.toNat = i := by unfold reads;rw [on,Int.toNat_natCast]
    have h : valid (reads d).s (reads d).addr.toNat b := by rw [x]; exact v
    have pos' : Desk.Wave.inside (reads d).s (reads d).addr := by
      change 0 ≤ d.core.val.addr.val ∧ d.core.val.addr.val < (s.Q:ℤ)
      rw [on];exact ⟨by omega,by have := v.1;omega⟩
    have z : base (reads d) = s.process + (reads d).refreshCost := rfl
    rw [task live (by omega) active _ lim]
    exact since _ j h rfl pos' ok (by omega)
  rw [rest live _ (le_of_not_gt lim)]
  have paid := (calendar j ok v).2
  have stop : t ≠ within (reads d) j (pulse (reads d) j b) := by omega
  rw [show step = .keep from ite_eq_right stop]
  exact ⟨rfl,rfl⟩

end Last

end
end Gacs.Paper.Uniform.Live.Caller

