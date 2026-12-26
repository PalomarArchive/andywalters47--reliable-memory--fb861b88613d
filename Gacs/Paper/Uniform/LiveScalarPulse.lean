module

public import Gacs.Paper.Uniform.LiveScalarLinger

/-! §19.7. After one warm physical hop per address the last old source and the correctly encoded low trailer depend on the same one sample. All other low positions of the overlay are zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec
theorem relayEnd (b : j < s.next.Q)
    (lo : Draw.together p s.next + j < t) (hi : t ≤ horizon p s.next) :
    registers v d x t j Systematic.relay = Draw.coin p d x := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    have start : Draw.together p s.next ≤ t := by omega
    have a := range p s.next b start (show t < horizon p s.next from hi)
    by_cases e : Wave.count s.next j t < brief p s.next
    · rw [(randTick h reads md setup codec b a.1 e).1,released]
      by_cases u : j = 0
      · rw [ite_eq_left u]
        exact first reads start hi
      rw [ite_eq_right u]
      exact ih (by omega) (by omega) (by omega)
    rw [frozen h reads md setup cap ok codec b (le_of_not_gt e) a.2]
    have keep := (gateTime p s.next b).1
    have now : date s.next j (brief p s.next) ≤ t := by
      unfold Wave.count brief Pulse.endAge at e;unfold date brief Pulse.endAge;omega
    exact ih b (keep.trans_le now) (by omega)

theorem randEnd (b : j < s.next.Q) :
    registers v d x (date s.next j (Draw.endAge p s.next)) j randOut =
      if j = Desk.stem Access.fixed s.next then Draw.coin p d x else false := by
  let t := date s.next j (brief p s.next)-1
  obtain ⟨a,w⟩ := gateTime p s.next b
  have past : Draw.together p s.next + j ≤ t := by unfold t;omega
  have hi : t < horizon p s.next := by unfold t;omega
  have last : t+1 = date s.next j (brief p s.next) := by unfold t;omega
  have lo : Draw.together p s.next ≤ t := by omega
  have left : released v d x t j = Draw.coin p d x := by
    rw [released]
    by_cases zero : j = 0
    · rw [ite_eq_left zero];exact first reads lo hi
    rw [ite_eq_right zero]
    exact relayEnd h reads md setup cap ok codec (by omega) (by omega) (by omega)
  have u := (randTick h reads md setup codec b (range p s.next b lo hi).1
    (by unfold Wave.count t date brief Pulse.endAge;omega)).2
  rw [last,left] at u
  have z := output reads.cost cap ok codec (.inr rfl)
    (show scalarKind .random from .inr (.inr rfl)) (randomCalls h reads md setup) b
  rw [length _ setup] at z
  exact z.trans u


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

