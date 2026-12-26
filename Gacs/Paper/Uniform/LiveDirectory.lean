module

public import Gacs.Paper.Uniform.LivePrinter
public import Gacs.Paper.Uniform.LiveTier

/-! I → 19.5. The exact 33-entry directory for the
simulated cell's own local update. The fixed contribution to
the utility is one constant. The unbounded field lengths
are computed from this level's parameters. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Twelve Template Frontier
open scoped Classical
noncomputable section
variable (m f : ℕ)

def slots (s : Level) := Fabric.layout s (Store.reserve s.next f)
def names (s : Level) := settings s (slots f s)
def word (s : Level) := Upper.total s (slots f s)
def stem (s : Level) := Binary.width s.next + (slots f s).utility
def blankStart (s : Level) := stem f s + 3

def beginWord : Form m 3 (fun t => stem f t.s) :=
  (Names.body m).widen.add (Names.header m f)

def padding : Form m 4 (fun t => blankStart f t.s) :=
  (beginWord m f).add (Form.const 3)

def sizeWord : Form m 4 (fun t => word f t.s) :=
  (beginWord m f).add ((Form.const 3).add (Names.order m)).widen

def endpoint (j : ℕ) : Form m 15 (fun t => Template.edge t.s (slots f t.s) j) :=
  let k := (Form.const 1).add ((Form.const j).mul (first m).address)
  (Names.body m).widen.add ((Names.header m f).widen.sub k)

def directory : Printer m (fun t => names f t.s) := by
  let a := first m
  let b := second m
  let h := beginWord m f
  let k := padding m f
  let h₁ := h.add (Form.const 1)
  let h₂ := h.add (Form.const 2)
  let k₁ := k.add (Form.const 1)
  let k₂ := k.add (Form.const 2)
  let size := Form.minimum a.q.widen b.width
  let head := Form.minimum a.q.widen b.head
  let extra := Form.minimum a.q.widen b.high
  let order := Form.minimum a.q.widen a.commands
  exact
    Printer.more (sizeWord m f).widen <|
    Printer.more (Names.body m).widen <|
    Printer.more h.widen <|
    Printer.more h₁.widen <|
    Printer.more h₂.widen <|
    Printer.more a.p.widen <|
    Printer.more k.widen <|
    Printer.more k₁.widen <|
    Printer.more k₂.widen <|
    Printer.more a.q.widen <|
    Printer.more a.U.widen <|
    Printer.more a.r.widen <|
    Printer.more a.pre.widen <|
    Printer.more a.start.widen <|
    Printer.more a.grow.widen <|
    Printer.more a.stop.widen <|
    Printer.more a.expand.widen <|
    Printer.more a.shrink.widen <|
    Printer.more a.fiveQ.radix.widen <|
    Printer.more a.U.radix.widen <|
    Printer.more (a.fiveQ.add (Form.const 1)).radix.widen <|
    Printer.more a.last.radix.widen <|
    Printer.more a.count.widen <|
    Printer.more size.widen <|
    Printer.more head.widen <|
    Printer.more (endpoint m f 0).widen <|
    Printer.more (endpoint m f 1).widen <|
    Printer.more (endpoint m f 2).widen <|
    Printer.more (endpoint m f 3).widen <|
    Printer.more a.p.radix.widen <|
    Printer.more a.pp.radix.widen <|
    Printer.more extra.widen <|
    Printer.more order.widen Printer.endMark

end
end Gacs.Paper.Uniform.Live.Desk
