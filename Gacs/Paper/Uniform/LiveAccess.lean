module

public import Gacs.Paper.Uniform.LiveRoom
public import Gacs.Paper.Uniform.BootCapacity

/-! I → F. Interpret all three scalar inputs from their genuine
old D, utility and Rand fields, including the fixed Cpt tape
and the separate 18-bit panel. A hidden side is screened by
the switch before use. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Twelve Frontier Template
open scoped Classical Template.Eval
noncomputable section

/-- One local transfer bit and one held Cpt.Input bit. -/
abbrev Tips := Bool × Bool
abbrev Local := Boot.Record Tips
def fixed := Table.size Local
def utility (s : Level) := Store.reserve s fixed

def panel (k : Direction) (x : Sample) : Panel :=
  fun r l => Eval.panel Uniform.device Tips k x (r,l)

def inner (k : Direction) (x : Sample) :=
  Table.high Local (Table.data k x) / Boot.base x / Boot.base x

def read (k : Direction) (x : Sample) : Cell x.s Uniform.device.work :=
  ⟨part k x,Store.load x.s (panel k x) (inner k x),
   Eval.cpt Uniform.device (Eval.Buffer Tips) k x⟩

def input (x : Sample) : Ten.Input (Cell x.s Uniform.device.work) :=
  ⟨read .center x,fun j => read (if j then .right else .left) x,x.data.adjacent⟩

theorem old (x : Sample) : ports (input x) Cell.raw = x.old := by
  change Ten.Input.mk x.old.center (fun j => part (if j then .right else .left) x)
    x.data.adjacent = _
  have t : (fun j => part (if j then .right else .left) x) = x.old.side := by
    funext j
    cases j <;> rfl
  rw [t]; rfl

def readInner (k : Direction) : Num 30 (fun x => inner k x.blur) :=
  Num.div (Num.div (Num.div (Table.masked k) (Num.lit (Table.radix Local)))
    Boot.amountBits.widen) Boot.amountBits.widen

theorem ready (x : Sample) (h : utility x.s ≤ x.slots.utility) :
    fixed + (Boot.width x + Boot.width x + Store.size x.s) ≤ Boot.available x := by
  unfold utility Store.reserve Store.address at h
  unfold Boot.available Boot.cutoff Boot.width
  omega

theorem enough (s : Level) :
    Fabric.affordable (Store.coefficient fixed s.plan.h) s (utility s.next) :=
  Store.affordable s fixed

end
end Gacs.Paper.Uniform.Live.Access
