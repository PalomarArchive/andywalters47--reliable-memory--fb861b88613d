module

public import Gacs.Paper.Uniform.LiveTests

/-! I → F. Signed tests at negative addresses and at the
last column. Truncation to Nat alone would equate a left
extension with address zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

def nonnegative (m : ℕ) : Test m 66 (fun x => 0 ≤ (current x).head.addr) :=
  Form.use ((Signed.lit 0).le (headIn none).addr)

def last (m : ℕ) (k : Bool) :
    Flag m 67 (fun x => (current x).head.addr == Live.endAddr x.s k) := by
  let t : Signed 2 (fun x => Live.endAddr x.s k) := by
    cases k
    · exact Signed.lit 0
    exact (Signed.ofNat sizeQ).sub (Signed.lit 1)
  let c : Test m 67 (fun x => (current x).head.addr = Live.endAddr x.s k) :=
    Form.use ((headIn none).addr.eq t.widen)
  exact (Test.flag c).change
    (by intro _ _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

variable {m d : ℕ} {a : Sample → ℕ}

def atColumn (v : Form m (d+66) a) :
    Test m (d+71) (fun x => (current x).head.addr = (a x:ℤ)) :=
  Test.adjust (Test.both ((nonnegative m).widen (by omega))
    (((ordinal m).widen (by omega)).eq v))
    (by intro x _; rw [addr]; omega)

def atSlot (v : Form m (d+66) a) :
    Flag m (d+71) (fun x => (current x).head.addr == (a x:ℤ)) :=
  (Test.flag (atColumn v)).change
    (by intro _ _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

def inFront (j : Bool) (v : Form m (d+66) a) :
    Flag m (d+70) (fun x => decide (((current x).head.addr - (a x:ℤ)) * dir j ≤ 0)) := by
  apply Test.flag
  cases j
  · exact Test.adjust (Test.both ((nonnegative m).widen (by omega))
      (Form.le v ((ordinal m).widen (by omega)))) (by intro x _; rw [addr]; simp [dir]; omega)
  exact Test.adjust ((((ordinal m).widen (by omega)).le v).widen (by omega))
    (by intro x _; rw [addr]; simp [dir])

def next (j : Bool) (v : Form m (d+66) a) :
    Flag m (d+72) (fun x => (a x:ℤ) == (current x).head.addr + dir j) := by
  let z : Signed 63 (fun x => (current x).head.addr + dir j) :=
    (headIn none).addr.add (Signed.lit (dir j))
  let n : Test m 67 (fun x => 0 ≤ (current x).head.addr + dir j) :=
    Form.use ((Signed.lit 0).le z)
  let t : Form m 64 (fun x => ((current x).head.addr + dir j).toNat) := Form.use z.toNat
  let e := Test.both (n.widen (by omega)) (Form.eq v (t.widen (by omega)))
  exact (Test.flag e).widen (by omega : d+71 ≤ d+72) |>.change (by
    intro x _
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp
    omega)

def legal {u : Sample → Letter} (md : Reading) (k l j : Bool)
    (t : Packet m (d+66) u) :
    Flag m (d+76) (fun x => Live.before md (current x).head k l (u x) j) := by
  let f := Flag.either (Flag.bit (!l)) (inFront k t.tag.target)
  let c := Flag.choose (p := fun _ => md == .literal)
    (m := m) (d := d+72) (Flag.yes (Flag.bit (md == .literal)))
    ((inFront j t.tag.target).widen (by omega)) f
  let q := Flag.either ((Flag.neg t.seen).widen (by omega)) c
  exact Form.change q (by
    intro x _
    dsimp only
    rcases t.exact x with e|e <;> rw [e] <;> rfl)

end
end Gacs.Paper.Uniform.Live.Access
