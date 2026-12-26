module

public import Gacs.Paper.Uniform.LiveTransit

/-! I → 19.5. Real fixed-alphabet writes from arithmetic
terms. On a layout outside the stated dimensions, the low
alphabet projection still gives an honest total transition. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Template Table
open scoped Classical Template.Eval
noncomputable section

variable {m d : ℕ} {α : Type} [Fintype α]
structure Painted (m d : ℕ) (f : Sample → α) where
  value : Sample → α
  code : Wire d (fun t => value t.blur)
  correct : ∀ t, Shape m t → value t = f t

def paint [Nonempty α] {f : Sample → α} (u : Form m (d+1) (fun t => idx (f t))) :
    Painted m (d+3) f where
  value t := Table.low α (u.value t)
  code := ((u.code.mod (Num.lit (radix α))).mod (Num.lit (Fintype.card α))).rename
    (by intro t; exact (Table.read_low _ _).symm)
  correct t h := by
    rw [u.right t h,← Table.eq_iff,Table.read_low,Nat.mod_eq_of_lt (Table.idx_lt _)]
    exact Nat.mod_eq_of_lt (Fintype.equivFin α _).isLt

def pair {u v : Sample → Bool} (a : Flag m (d+1) u) (b : Flag m (d+1) v) :
    Form m (d+5) (fun t => idx (u t,v t)) :=
  let l := Form.choose (Flag.yes b) (Form.const (idx (true,true))) (Form.const (idx (true,false)))
  let r := Form.choose (Flag.yes b) (Form.const (idx (false,true))) (Form.const (idx (false,false)))
  (Form.choose ((Flag.yes a).widen (by omega)) l r).change
    (by intro t _; cases u t <;> cases v t <;> rfl)

def writeDigit {u : Sample → Bool} (a : Flag m (d+1) u) :
    Form m (d+3) (fun t => idx (some (binaryLetter (u t)))) :=
  (Form.choose (Flag.yes a) (Form.const (idx (some (binaryLetter true))))
    (Form.const (idx (some (binaryLetter false))))).change
    (by intro t _; cases u t <;> rfl)

def statement (m : ℕ) : Form m 63 Boot.ordinal := Form.use Boot.addr
def moment (m : ℕ) : Form m 65 elapsed :=
  let start := ((Form.const 2).mul (Form.use (m := m) (f := fun t =>
    Template.Eval.unit t.s) Template.Eval.quarter)).sub (((Form.const 2).mul
      (Names.address m)).widen)
  (Form.use (f := Template.Eval.tick) Template.Eval.localTime).sub start.widen

def cycle (m f : ℕ) : Form m 53 (fun t => (plan f t).slot) :=
  (Form.const 6).mul (endOfData m f)

def index (m f : ℕ) : Form m 66 (fun t => elapsed t/(plan f t).slot) :=
  (moment m).div (cycle m f).widen

def front (m f : ℕ) : Form m 67 (fun t => elapsed t/(plan f t).slot%(plan f t).word) :=
  (index m f).mod (sizeWord m f).widen
def group (m f : ℕ) : Form m 67 (fun t => elapsed t/(plan f t).slot/(plan f t).word) :=
  (index m f).div (sizeWord m f).widen

def stamp (m f : ℕ) :
    Test m 72 (fun t => (plan f t).stamp (Boot.ordinal t) (elapsed t)) :=
  let a := statement m
  let lo := startOfData m f
  let hi := endOfData m f
  let pos := a.sub lo.widen
  let whenAt := (pos.mul (cycle m f).widen).add ((Form.const 3).mul hi).widen
  let low := lo.widen.le a
  let upper := a.lt hi.widen
  let exactTime := (moment m).widen.eq whenAt
  Test.both low.widen (Test.both upper.widen exactTime)

end
end Gacs.Paper.Uniform.Live.Desk
