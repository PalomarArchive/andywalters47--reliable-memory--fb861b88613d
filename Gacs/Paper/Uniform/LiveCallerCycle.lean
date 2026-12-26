module

public import Gacs.Paper.Uniform.LiveCallerInterface

/-! §19.11. Absolute old ages of the three candidate copies. Each precedes the final Hold vote. Since the pass clocks are disjoint, failure in two candidates requires two separate local source readings. -/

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

def base (w : Visit) := w.s.process + w.refreshCost
def span (s : Level) (l : ℕ) :=
  let w : Visit := ⟨s,0,305⟩
  base w + l*w.passCost
def firing (s : Level) (j : Fin 3) (i : ℕ) (b : Bool) :=
  span s j.val + afterRead ⟨s,0,305⟩ + edge s j i b

theorem scheduled (j : Fin 3) (ok : Height.Scale s.plan r) (v : valid s i b) :
    span s j.val < firing s j i b ∧ firing s j i b < span s (j.val+1) := by
  let w : Visit := ⟨s,0,305⟩
  have h : edge s j i b < w.code := edgeInside ok j v
  have pos : 0 < edge s j i b := by unfold edge date;omega
  change base w + j.val*w.passCost < base w + j.val*w.passCost + afterRead w + _ ∧
    base w + j.val*w.passCost + afterRead w + _ < base w + (j.val+1)*w.passCost
  rw [Nat.succ_mul]
  have := ReadBack.priced w
  omega

theorem past (s : Level) (l : ℕ) : s.process ≤ span s l :=
  (show s.process ≤ base ⟨s,0,305⟩ from le_self_add).trans le_self_add

theorem last (s : Level) : span s 3 < due s := by
  let w : Visit := ⟨s,0,305⟩
  have p : 0 < w.s.Q := by have := (stages w.s).1;omega
  change base w + 3*w.passCost < base w + resumeAt w
  unfold resumeAt commitAt endPass; omega

theorem ordered {l h : ℕ} (e : l ≤ h) : span s l ≤ span s h :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _

theorem calendar (j : Fin 3) (ok : Height.Scale s.plan r) (v : valid s i b) :
    s.process < firing s j i b ∧ firing s j i b < due s := by
  obtain ⟨l,h⟩ := scheduled j ok v
  exact ⟨(past s _).trans_lt l,h.trans ((ordered j.isLt).trans_lt (last s))⟩

theorem address (j : Fin 3) (b : Bool) (atSite : d.core.val.addr.val = i) :
    firing s j i b = base (reads d) + within (reads d) j (pulse (reads d) j b) := by
  unfold firing span reads within pulse
  rw [atSite]
  simp only [Int.toNat_natCast,Nat.add_assoc]
  rfl

end Last

end
end Gacs.Paper.Uniform.Live.Caller

