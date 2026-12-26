module

public import Gacs.Paper.Frontier.Queries

/-! 10.16(d) and 20.3. Reconstruct a source from the actual read and
the left parent, before asking if the transition computes the new value.
A clean left input for legality is an existential witness. It is not a
claim that a particular parent was present. Require a real parent for
the wide non-emergence alternative. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 3456
set_option maxHeartbeats 800000
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

/-- Only evidence strictly before v is used to identify an arm.
The survival of the arm beyond v remains separate. -/
def LeftArm (w : Bool × j.U.S) : Prop :=
  let y := Ten.shift e.x w.1 j.s.next.B
  w.2 ∉ j.U.L.bad ∧ w.2 ∉ j.U.L.latent ∧
    (w.2.2.1.req (!w.1)).on = true ∧
    w.2.2.1.core.val.color = (decoded j.r j.h e.x e.v).2.1.core.val.color ∧
    ∃ a, a < e.v ∧ ∀ t, a < t → t < e.v → Twenty.shows j.r j.h y t w.2

/-- Pick a visible continuous issuing side of the right color when one
exists, otherwise use a clean test input for legal birth. Return the
packets actually decoded at this birth. -/
structure Readback where
  src : j.SourceRow
  vacant : src.input.center = j.U.L.vacancy.vac
  clearInput : Ten.clean j.U.L src.input
  identified : (∃ w, LeftArm j e w) → ∃ w, LeftArm j e w ∧
    src.input.side w.1 = w.2 ∧ src.input.side (!w.1) = j.U.L.vacancy.vac
  control : src.control = Nineteen.unpack j.r.tracks.util (Nineteen.block j.s j.L j.h e.x e.v)
  packets : ∀ i, src.pkts i =
    Nineteen.unpack (j.r.tracks.pay i) (Nineteen.block j.s j.L j.h e.x e.v)
  observed : decoded j.r j.h e.x e.v =
    j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x e.v)) (j.r.tracks.pack src.control src.pkts)

/-- Produce the exact source row with no input hypotheses beyond New. -/
def Goal : Prop := ∀ {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born), Nonempty (Readback j e)

end
end Gacs.Paper.Frontier.Newborn
