module

public import Gacs.Paper.Uniform.LiveRoundGoal

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RoundCast
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000

variable (m : ℕ)
def prior (r : Fin 3) : Form m 42 (fun x => bank r (Access.current x).old.votes) := by
  obtain ⟨n,h⟩ := r
  match n with
  | 0 => exact oldJoined m
  | 1 => exact oldBroadcast m
  | 2 => exact oldOrder m
  | n+3 => omega

def other (j : Bool) (r : Fin 3) : Form m 67 (fun x => bank r (side j x).old.votes) := by
  obtain ⟨n,h⟩ := r
  match n with
  | 0 =>
    change Form m 67 (fun x => (side j x).old.votes.joined)
    let f := (RegisterIn.atPort m (direction j)).joined
    let a := Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen f
    exact (Form.choose (p := on j) (shown m j) a.widen (Form.const 0)).change (by
      intro x _
      rw [Access.screened]
      split <;> rfl)
  | 1 => exact neighbor m j
  | 2 =>
    change Form m 67 (fun x => (side j x).old.votes.order)
    let f := (RegisterIn.atPort m (direction j)).order
    let a := Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen f
    exact (Form.choose (p := on j) (shown m j) a.widen (Form.const 0)).change (by
      intro x _
      rw [Access.screened]
      split <;> rfl)
  | _+3 => omega

def voteTerm : Form m 64 (fun x => choose (Access.current x).old.votes) := by
  let a := oldJoined m
  let b := oldBroadcast m
  let c := oldOrder m
  let u := a.mod (Form.const 4)
  let v := b.mod (Form.const 4)
  let w := c.mod (Form.const 4)
  let z := Form.choose ((Form.const 2).le u) a.widen b.widen
  let z₁ := Form.choose (v.eq w).widen b.widen z
  let z₂ := Form.choose (u.eq w).widen a.widen z₁
  let z₃ := Form.choose (u.eq v).widen a.widen z₂
  let z₄ := Form.choose (b.eq c).widen b.widen z₃
  let z₅ := Form.choose (a.eq c).widen a.widen z₄
  exact (Form.choose (a.eq b).widen a.widen z₅).widen

end
end Gacs.Paper.Uniform.Live.RoundCast

