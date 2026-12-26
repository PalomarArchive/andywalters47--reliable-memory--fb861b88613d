module

public import Gacs.Paper.Uniform.LiveParityScanRows

/-! §§9.9,19.1. A request selects a lane solely by the
address and timing fields. Every requested source column and
destination test is a fixed expression of the old scalar sample. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

variable {A : Sample → Shape} {I Z J : Sample → ℕ} {F : Sample → MapAt}

structure Frames (m : ℕ) (a : Sample → Shape) (i : Sample → ℕ) where
  size : Form m 40 (fun t => (a t).N)
  width : Form m 40 (fun t => (a t).W)
  lanes : Form m 40 (fun t => (a t).P)
  count : Form m 40 (fun t => (a t).n)
  fromSlot : Form m 146 (fun t => (a t).src)
  toSlot : Form m 146 (fun t => (a t).dst)
  site : Form m 64 i
  data : Form m 165 (fun t => (a t).input (i t))
  back : Form m 165 (fun t => (a t).transport (i t))
  which : Form m 171 (fun t => (a t).target (i t))
  phase : Form m 155 (fun t =>
    let row := i t/(a t).W
    (a t).order (row/(a t).P) (row%(a t).P))

variable (a : Frames m A I)

def normalizeRow {S : Sample → ℕ} (src : Form m 146 S) (z : Form m 158 Z)
    (f : Form m 165 (fun t => F t (I t))) :
    Wiring m 181 (fun t => normalize (A t).N (S t) (F t) (Z t) (I t)) :=
  let size := spanRow a.size
  let first := sweepRow (F:=fun t => pick (F t) true) a.size src.widen true a.site z.widen
    (takeRow f a.site ((z.sub (Form.const 1)).div (Form.const 4)).widen true).widen
  let u := z.sub size.widen
  let last := sweepRow (F:=fun t => pick (F t) false) a.size src.widen false a.site u
    (takeRow f a.site ((u.sub (Form.const 1)).div (Form.const 4)).widen false).widen
  Wiring.choose ((z.lt size.widen).widen (e:=179)) first last

def reducePrice : Form m 47 (fun t => price (A t).N (A t).W) :=
  (length a.width).add (spanRow a.size).widen

def reduceRow (j : Form m 155 J) (z : Form m 154 Z) :
    Wiring m 194 (fun t => reduce (A t).N (A t).W (A t).P (A t).n
      (J t) held (A t).order (Z t) (I t)) :=
  let row := a.site.div a.width.widen
  let g := row.div a.lanes.widen
  let used := g.lt (a.count.add (Form.const 8)).widen
  let part := a.site.mod a.width.widen
  let actual := weightRows a.width a.count.widen j a.phase held z part.widen
  let op := branch (used.widen (e:=191)) actual Wiring.clear
  let charge := length a.width
  let u := z.sub charge.widen
  let frame := (a.lanes.mul a.width).widen (e:=64)
  let ct := (a.count.add (Form.const 8)).widen (e:=64)
  let write := sumRow frame ct ((u.sub (Form.const 1)).div (Form.const 4)).widen a.site
  let get := sweepRow (F:=fun t => collect ((A t).P*(A t).W) ((A t).n+8))
    a.size (Form.const contribution) true a.site u.widen write
  branch ((z.lt charge.widen).widen (e:=192)) op get.widen

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

