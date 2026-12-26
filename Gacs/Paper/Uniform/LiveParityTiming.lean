module

public import Gacs.Paper.Uniform.LiveParityCross

/-! §§9.9,19.1. Codec timing is local to Need. First allow
two colony lengths to prepare the input. Each logical pulse is
the middle of three ages. Neither idle neighbor metadata nor
outside history is used to determine the instruction. -/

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

variable {D : Sample → Need} {A : Sample → Shape} {I L : Sample → ℕ}
    (u : Demand m 144 D)

def stamp (n r : ℕ) := r-2*n

def execute (a : Shape) (lo t i : ℕ) (start : Orders) :=
  if t < 2*a.N then start else
    let r := stamp a.N t
    if r%3 = 1 ∧ r/3 < a.duration then a.phase lo (r/3) i
    else {}

def issued (a : Frames m A I) (lo : Form m 146 L) {Y : Sample → Orders}
    (y : Wiring m 197 Y) :
    Wiring m 198 (fun t => execute (A t) (L t) (D t).age (I t) (Y t)) :=
  let w := (Form.const 2).mul a.size
  let r := u.tick.sub w.widen
  let pulse := r.div (Form.const 3)
  let current := (r.mod (Form.const 3)).eq (Form.const 1)
  let active := pulse.lt (duration a).widen
  let go := Test.both current active.widen
  let on := Wiring.choose (go.widen (e:=196)) (phaseRow a lo pulse.widen) Wiring.clear
  branch ((u.tick.lt w.widen).widen (e:=196)) y on

def wideCall (u : Need) :=
  execute (broadFrame u) (low u.output.slot) u.age u.addr.toNat {}

def wideRows : Wiring m 198 (fun t => wideCall (D t)) :=
  issued u (payloadTerms u) (slot u).widen Wiring.clear

def prepareWide (u : Need) :=
  write Header.prepared (if u.scope.number=0 then
    .copy (none,low u.input.slot) else .fill false)

def wideHeader (u : Need) :=
  execute (Header.atLevel u.level u.output.slot) (low u.output.slot)
    u.age u.addr.toNat (prepareWide u)

def headerRows : Wiring m 198 (fun t => wideHeader (D t)) :=
  let get := Operation.copy (Link.home ((Form.const 2).mul u.input.slot))
  let set := Operation.choose (u.scope.eq (Form.const 0)) get.widen (Operation.fixed (.fill false))
  issued u (headerTerms u) (slot u).widen (line Header.prepared set).widen

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

