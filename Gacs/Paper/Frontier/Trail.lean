module

public import Gacs.Paper.Frontier.Pigment

/-! The physical §21.4 ancestry alternatives imply move. Combine with replenish for exactly the amplifier's LocalTransport. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Color constraint on the single-parent birth input, only
for a visible donor. Isolated and hidden-side births are
handled separately. -/
def colorWrite :=
  ∀ l x y, Fourteen.seenLetter j.M.L x → Ten.potential j.M.L j.M.Tr l x y →
    j.hue x = j.hue y

variable {j}

theorem stepLength {x : ℤ} {l : Bool} :
    |Gap15.near j.A x l-x| = (j.M.B:ℤ) := by
  change |Ten.shift x l (j.M.B:ℤ) - x| = _
  cases l <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]

/-- One quarter-lower-dwell read and a possible birth. Samples
slightly earlier than the cutoff are permitted exactly within
the existing blue history, without assuming a donor stays put. -/
def Trail (w : Walk j) : Prop :=
  ∃ y u, |y-w.x| ≤ 2*(j.M.B:ℤ) ∧ recent p.base.plan j.n w.r u ∧
    j.present y u ∧ j.hue (j.h y u) = j.hue (j.h w.x w.v)

theorem travel (path : ∀ w : Walk j, Trail w) :
    SelfOrg.move (shown p.orbit) j.w j.n := by
  intro x a v r l k h past g b z i
  obtain ⟨o,rfl⟩ := j.display.mp i
  let w : Walk j := ⟨x,a,v,r,l,k,h,past,g,b,o⟩
  obtain ⟨y,u,f,mem,c,d⟩ := path w
  exact ⟨y,u,_,f,mem,j.display.mpr ⟨c,rfl⟩,j.sameHue d⟩

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 3000 in
theorem paid (room : Lift21.wideEnough ≤ p.plan.R) (j : Stage p d) : Gap15.funded j.s :=
  Gap15.affordable (le_trans (show 400000000 ≤ Lift21.wideEnough by decide) room)

end Stage

/-- LocalTransport on the real orbit. No arbitrary surrogate
history or per-level transition table is an input here. -/
theorem transport {p : Design} {d : ℝ} (m : Trial p.base d)
    (keep : ∀ (j : Stage p d) (f : j.Drop) (c : Stage.Raid f), c.r.survives f.t)
    (first : ∀ (j : Stage p d) (f : j.Drop) (c : Stage.Raid f),
      f.v+look p.base.plan j.n ≤ f.t → c.foremost)
    (second : ∀ (j : Stage p d) (f : j.Drop) (c : Stage.Raid f),
      f.v+look p.base.plan j.n ≤ f.t → c.sequel)
    (trace : ∀ (j : Stage p d) (w : j.Walk), Stage.Trail w) :
    LocalTransport p.orbit m := by
  intro n w e h
  let j : Stage p d := ⟨m,n,w,e,h⟩
  refine And.intro ?_ ?_
  · exact Stage.supply (j := j) (keep j) (first j) (second j)
  · exact Stage.travel (j := j) (trace j)

end
end Gacs.Paper.Frontier
