module

public import Gacs.Paper.Uniform.LiveDirectory
public import Gacs.Paper.Uniform.BootReady

/-! I → 19.5. The cell locates the simulated tape by the
ordinary scalar sizes and two actual self-text registers,
including the final blank region and the exact right wall. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Template
open scoped Classical
noncomputable section

def start (t : Sample) := 1 + (Boot.prefixed t + Boot.stated t)
def arguments (f : ℕ) (t : Sample) :=
  start t + (Process.directory (names f t.s)).length
def limit (f : ℕ) (t : Sample) := arguments f t + 3*word f t.s
def wall (f : ℕ) (t : Sample) := (2*Boot.stated t+1)*(limit f t - 1) + 1

theorem wallAt (w : Writer) (A f : ℕ) (t z : Sample)
    (s : t.s = z.bottom) (q : z.slots = slots f z.bottom)
    (n : Boot.stated t = Boot.N w) (p : Boot.prefixed t = Boot.P w) :
    wall f t = (Eval.price w z A).space := by
  unfold wall limit arguments start
  rw [s,n,p]
  change _ = factor (w.rules calls) *
    (Boot.P w + (text (w.rules calls) z.F).length + 3*z.q) + 1
  rw [text_length]
  unfold Sample.F Sample.q factor
  rw [q]
  unfold word names
  change (2*Boot.N w+1)*_+1 = (2*Boot.N w+1)*(Boot.P w+(Boot.N w+_)+_)+1
  congr 2
  change 1+(Boot.P w+Boot.N w)+_+_ - 1 =
    Boot.P w+(Boot.N w+(Process.directory _).length)+_
  omega

variable (m f : ℕ)

def firstDigit : Form m 3 start :=
  (Form.const 1).add ((Form.use (f := Boot.prefixed) Boot.placed).add
    (Form.use (f := Boot.stated) Boot.measured))

def startOfData : Form m 51 (arguments f) :=
  (firstDigit m).widen.add (directory m f).length

def endOfData : Form m 52 (limit f) :=
  (startOfData m f).add (((Form.const 3).mul (sizeWord m f)).widen)

def endOfSpace : Form m 55 (wall f) :=
  let factor := ((Form.const 2).mul (Form.use (m := m) (f := Boot.stated) Boot.measured)).add
    (Form.const 1)
  (factor.widen.mul ((endOfData m f).sub (Form.const 1))).add (Form.const 1)

def engraved : Flag m 100 (fun t =>
    ink (Process.directory (names f t.s)) (start t) (Boot.ordinal t)) :=
  (directory m f).write (firstDigit m).widen (Form.use (f := Boot.ordinal) Boot.addr).widen

end
end Gacs.Paper.Uniform.Live.Desk
