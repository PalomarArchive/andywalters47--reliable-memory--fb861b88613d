module

public import Gacs.Paper.Uniform.LiveCalendar

/-! I → F. Primitive work requests, including elapsed
time within a payload half and both side-specific adjacency
pins. Local votes and overlays have no coding request. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Schedule
open Template Access
open scoped Classical
noncomputable section

variable {m d : ℕ} {a b z : Sample → ℕ} {x y : Sample → Track}
  {side : Sample → Bool}

def stop : Schedule m 1 (fun _ => blank) := idle

def vote (slot : Form m (d+1) a) (r : ℕ) : Schedule m (d+11) (fun t => tally (a t) r) :=
  act (f := fun t o => o.majority (a t) r (r+1) (r+2))
    ⟨Wiring.triple slot r (r+1) (r+2) Wiring.clear,fun _ o => patch_vote o {} _ _ _ _⟩

def overlay : Schedule m 1 (fun _ => assign Live.overlay) :=
  act (f := fun _ => Live.overlay)
    ⟨Wiring.clear.overlay,by
      intro t o
      unfold Live.overlay
      dsimp only
      rw [patch_act,patch_act] <;> simp [Act.opcode,patch_nil]⟩

variable (p : Plan)
def comp (read : Bool) (src : Form m (d+1) a) (dst : Form m (d+1) b)
    (tick : Form m (d+1) z) :
    Schedule m (d+1) (fun t => (visit p t).comp read (a t) (b t) (z t)) :=
  work p (j := fun _ => .complement) (Form.const 0) read
    (TapeName.full src) (TapeName.full dst) tick

def payload (read : Bool) (src : TapeName m (d+2) x) (dst : TapeName m (d+2) y)
    (tick : Form m (d+2) z) :
    Schedule m (d+6) (fun t => (visit p t).payload read (x t) (y t) (z t)) :=
  let c := (Calendar.fee m p).widen (e := d+2) (by omega)
  let flag := Test.flag (c.le tick)
  work p (j := fun t => .payload (decide ((visit p t).code ≤ z t)))
    ((Form.const 1).add flag) read (src.widen (by omega)) (dst.widen (by omega))
    ((tick.mod c).widen (by omega))

def adj (j : Flag m (d+1) side) (tick : Form m (d+1) z) :
    Schedule m (d+2) (fun t => (visit p t).work (.adjacent (side t)) true
      (.adjacency (side t)) (.adjArgument (side t)) (z t)) :=
  work p (j := fun t => .adjacent (side t)) ((Form.const 3).add j) true
    ⟨(Form.const 2).add j,Form.const 0,Form.const 0⟩
    ⟨(Form.const 4).add j,Form.const 0,Form.const 0⟩
    (tick.widen (by omega))

/-- One of the three votes of a stored side flag. -/
def flagVote (j : Flag m (d+1) side) (r : Form m (d+1) b) (tick : Form m (d+1) z) :
    Schedule m (d+2) (fun t => (visit p t).work (.adjacent (side t)) true
      (.adjacency (side t)) (whole (Slot.flagCheck (b t))) (z t)) :=
  work p (j := fun t => .adjacent (side t)) ((Form.const 3).add j) true
    ⟨(Form.const 2).add j,Form.const 0,Form.const 0⟩
    (TapeName.full ((Form.const 22).add r)) (tick.widen (by omega))

/-- The local majority of the three votes. -/
def flagTally (j : Flag m (d+1) side) (tick : Form m (d+1) z) :
    Schedule m (d+2) (fun t => (visit p t).work (.adjacent (side t)) true
      (whole (Slot.flagCheck 0)) (whole (Slot.flag (side t))) (z t)) :=
  work p (j := fun t => .adjacent (side t)) ((Form.const 3).add j) true
    (TapeName.fixed (whole (Slot.flagCheck 0)))
    (TapeName.full ((Form.const 25).add j)) (tick.widen (by omega))

def encode (k : Scope) (src : Track) (dst : Form m (d+1) b) (tick : Form m (d+1) z) :
    Schedule m (d+1) (fun t => (visit p t).work k false src (whole (b t)) (z t)) :=
  work p (j := fun _ => k) (Form.const k.number) false (TapeName.fixed src)
    (TapeName.full dst) tick

end
end Gacs.Paper.Uniform.Live.Schedule
