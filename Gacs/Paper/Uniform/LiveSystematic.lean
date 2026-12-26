module

public import Gacs.Paper.Uniform.LiveArm
public import Gacs.Paper.Uniform.LiveRibbon

/-! I → G → F. Compile the systematic information wires of the §19.1 code.
Each assignment uses only old local and adjacent bits. These wires
allow the systematic projection only on clean information. There is
no parity generation or correction in the presence of damage. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

/-- The direct wires use the public low bank locations. The other
locations are the fixed narrow terminals of Live.feed. -/
def pin (a : Track) : ℕ :=
  if a.number = 0 then 2*a.slot
  else if a.number = 1 then 128
  else if 6 ≤ a.number then 123+a.number else 129+a.number

def source (a : Track) : Ref :=
  if a.number = 1 then (some true,pin a) else (none,pin a)

/-- Scalar information projection. A random pass also loads the adjacent relay. -/
def direct (u : Need) : Orders := ({} : Orders).act (pin u.output) (.copy (source u.input))

def wires (u : Need) : Live.Rows :=
  {wide := ribbon u, narrow := if u.scope.number = 6 then broadcast u else direct u}

def plan (setup : ℕ) : Plan := ⟨.guarded,setup,wires⟩

variable {m : ℕ} {u : Sample → Track}

def address (t : TapeName m 144 u) : Form m 154 (fun x => pin (u x)) :=
  let a := Form.choose ((Form.const 6).le t.name)
    (((Form.const 123).add t.name).widen) (((Form.const 129).add t.name).widen)
  let b := Form.choose ((t.name.eq (Form.const 1)).widen (e := 150))
    (Form.const 128) a.widen
  Form.choose ((t.name.eq (Form.const 0)).widen)
    (((Form.const 2).mul t.slot).widen) b

def origin (t : TapeName m 144 u) : Link m 156 (fun x => source (u x)) :=
  Link.choose ((t.name.eq (Form.const 1)).widen) (Link.remote (Flag.bit true) (address t))
    (Link.home (address t))

variable {w : Sample → Need}

def plain (d : Demand m 144 w) :
    Wiring m 160 (fun t => direct (w t)) :=
  Wiring.write (d := 153) Wiring.clear (address d.output)
    (Operation.copy (origin d.input).widen)

def information (d : Demand m 144 w) :
    Wiring m 162 (fun t => (wires (w t)).narrow) :=
  Wiring.choose ((d.scope.eq (Form.const 6)).widen (e:=160)) (fan d).widen (plain d)

def rows (setup : ℕ) (d : Demand m 144 w) : CircuitRows (plan setup) m w :=
  ⟨(ribbonRows d).widen,(information d).widen⟩

/-- A literal uniform instruction program for the clean systematic
pass, using exactly the issued calendar and ordinary local gates. -/
def literal (setup m : ℕ) : Literal (plan setup) m :=
  let h := Calendar.issued m (plan setup)
  install _ (Protection.installArm m (plan setup) (fun d => rows setup d)) h (rows setup h.request.call)

end
end Gacs.Paper.Uniform.Live.Systematic
