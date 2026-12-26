module

public import Gacs.Paper.S17.Relight.LastingGoal

/-! §17.2. A split pair reloads the March counter before contact. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


open Seventeen.Locus Seventeen.Seam Control
namespace Lasting
variable {dir : Bool} {u : Time}


/-- A frozen member retained as a member has at least the halfway
delay on the next read. This holds even at a would-be cut. -/
theorem paused {s : Level} {input : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows input z) (here : input.center.2.kind = .member)
    (now : z.kind = .member) (mark : (Control.cells input).center.frozen.val ≠ 0) :
    65 ≤ z.marchWait.val := by
  have old : input.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have stay : Control.continuing input (Control.change input) := ⟨old,step.kind ▸ live⟩
  obtain ⟨w,rfl⟩ := step.on live.1
  rw [put_march]
  change 65 ≤ (if Control.continuing input (Control.change input) then
    if Control.ending input then loaded p₁ else Control.marchClock input
    else Control.startMarch (Control.change input).kind).val
  rw [ite_eq_left stay]
  split
  · exact (by decide : 65 ≤ (loaded p₁).val)
  rw [Control.march_member input here,ite_eq_right (fun h => mark h.2.2.2.1),
    Control.movement,Control.marchStep_eq]
  exact (bypass _ _ (fun h => mark h.1)).2

/-- A held observation can use the same mark argument as a new
switch. Only the producing read clause of Seam.marked is needed. -/
theorem marked_read {s : Level} {S D : Type} {A : Scene s S D} {r : Bool} {x : ℤ} {v t : Time} {c : S → Bool}
    (p : MemberUpdates A c) (call : Gap15.producedAt A x v t) (live : member A x t)
    (m : Matched (A.F (A.h x v)).toCell (A.F (A.h (Gap15.near A x r) v)).toCell r)
    (gap : ¬siblings (A.F (A.h x v)).toCell (A.F (A.h (Gap15.near A x r) v)).toCell r) :
    (A.F (A.h x t)).frozen.val ≠ 0 := by
  have new : (A.F (A.h x t)).kind.live := by rw [show (A.F (A.h x t)).kind = .member from live]; trivial
  obtain ⟨z,_,eq,_⟩ := p.assign _ _ _ call m.this.1 new
  rw [eq]
  apply propped_pin
  by_cases a : (localMarked A c (atTime A.h v) x).adjacent r
  · have side := (location A.M.L A.F (w:=atTime A.h v) (B:=A.M.B) (j:=r) (x:=x) a).2.2
    have right : ((localMarked A c (atTime A.h v) x).side r).toCell =
        (A.F (A.h (Gap15.near A x r) v)).toCell := congrArg (fun y => y.toCell) side
    apply sets (r:=r)
    · rw [right]
      exact m
    rw [right]
    exact gap
  exact exposure_sets _ _ m.this.1 (not_end m) a


/-- On two uninterrupted members the eventual meeting already fixes
the matching addresses and color before the meeting. -/
theorem frame (f : funded j.s) (l : MemberRun j.A x a b)
    (h : MemberRun j.A (near j.A x dir) a b)
    (av : a ≤ v) (vu : v ≤ u) (ub : u ≤ b) (hit : j.contact x dir u) :
    Matched (j.markAt x v).toCell (j.markAt (near j.A x dir) v).toCell dir := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x (near j.A x dir) vu
  have q := side_frame g f (l.during av vu ub) (h.during av vu ub)
    le_rfl (r:=dir) (by rw [g.last];exact hit) (Nat.zero_le _)
  rwa [g.first] at q

end Lasting
end Stage

end
end Gacs.Paper.Frontier
