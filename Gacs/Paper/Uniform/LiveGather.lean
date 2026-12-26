module

public import Gacs.Paper.Uniform.LivePulse

/-! I → F. Visibility, old per-address command digits, the
active command interval and suffix truncation are all computed
by local expressions. The suffix starts at Cpt address one
plus D, the allocated scalar utility and the three port bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Twelve Template
open scoped Classical Template.Eval
noncomputable section

def side (j : Bool) (x : Sample) := (looks (input x)).side j
def direction (j : Bool) := if j then Direction.right else .left
def on (j : Bool) (x : Sample) := (x.seen.side j).2.kind.live

theorem screened (j : Bool) (x : Sample) :
    (side j x).old = if on j x then memory (direction j) x else {} := by
  change (if decide (((Control.masked (ports (input x) Cell.raw)).side j).2.kind.live) then
    memory (direction j) x else {}) = _
  rw [old]
  simp only [on,Sample.seen,decide_eq_true_eq]
  congr 1

variable (m : ℕ)
def shown (j : Bool) : Test m 65 (on j) :=
  Form.use ((livingAt (some j)).rewrite (by
    intro x
    unfold on
    rw [seen x]
    rfl))

def savedBit (r : Fin 3) : Flag m 49 (fun x => (current x).old.votes.command r) :=
  (Inlet.array (A := fun _ => Digits.flag) ((Sizes.bit m).widen) (oldPanel m).command r).bit

def output : Flag m 41 (fun x => (current x).bit) :=
  Form.use (Eval.sourceBit Uniform.device Tips)

def oldOrder : Form m 42 (fun x => (current x).old.votes.order) :=
  Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen (oldPanel m).order

def oldJoined : Form m 42 (fun x => (current x).old.votes.joined) :=
  Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen (oldPanel m).joined

def oldBroadcast : Form m 42 (fun x => (current x).old.votes.broadcast) :=
  Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen (oldPanel m).broadcast

def nextJoined : Form m 67 (fun x => (side true x).old.votes.joined) :=
  let f := (RegisterIn.atPort m .right).joined
  let a := Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen f
  (Form.choose (p := on true) (shown m true) a.widen (Form.const 0)).change (by
    intro x _
    rw [screened]
    split <;> rfl)

def neighbor (j : Bool) : Form m 67 (fun x => (side j x).old.votes.broadcast) :=
  let f := (RegisterIn.atPort m (direction j)).broadcast
  let a := Inlet.number (n := fun x => Store.wide x.s) (Names.wide m).widen f
  (Form.choose (p := on j) (shown m j) a.widen (Form.const 0)).change (by
    intro x _
    rw [screened]
    split <;> rfl)

def winner : Flag m 54 (fun x => elect (current x).old.votes.command) :=
  let v := savedBit m
  Flag.either (Flag.either (Flag.both (v 0) (v 1)) (Flag.both (v 0) (v 2)))
    (Flag.both (v 1) (v 2)).widen

def beginAt (x : Sample) := payloadStart x.s (utility x.s.next)
def start : Form m 4 beginAt :=
  (((Form.const 1).add (Names.body m)).add (Names.header m fixed)).add (Form.const 3)

def ordinal : Form m 63 Boot.ordinal := Form.use Boot.addr

theorem addr (x : Sample) : Boot.ordinal x = (current x).head.addr.toNat := rfl
theorem positive (x : Sample) : 0 < beginAt x := by unfold beginAt payloadStart; omega

def window : Flag m 67 (fun x => decide ((beginAt x:ℤ) ≤ (current x).head.addr ∧
    (current x).head.addr < (beginAt x + Store.wide x.s:ℕ))) :=
  Test.flag (Test.adjust
    (Test.both (Form.le (start m).widen (ordinal m))
      (Form.lt (ordinal m) ((start m).add (Names.order m).widen).widen))
    (by intro x _; rw [addr]; have := positive x; omega))

def half : Form m 7 (fun x => 2^(Store.wide x.s - 1)) :=
  ((Names.wide m).div (Form.const 2)).change (by
    intro x _
    have h : 1 ≤ Store.wide x.s := by unfold Store.wide Bus.orderBits; omega
    rw [← Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
      (show 2^Store.wide x.s = 2^(Store.wide x.s - 1)*2 by
        rw [← pow_succ,Nat.sub_add_cancel h])])

end
end Gacs.Paper.Uniform.Live.Access
