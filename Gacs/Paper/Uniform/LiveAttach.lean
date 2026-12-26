module

public import Gacs.Paper.Uniform.LiveSuffix
public import Gacs.Paper.Uniform.LiveReturn
public import Gacs.Paper.Uniform.LiveBank

/-! I → F. Connect the two physical low registers to the
tape writer. Both are old low fields in the same Record as
the vote panel. The source lanes and the two Adj-arg pins
are the real narrow fields written by the code rows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

def tips (j : Direction) (x : Sample) :=
  (Eval.rest Uniform.device (Eval.Buffer Tips) j x).2

/-- The color bit of the simulated head inside each argument. -/
def inkAt (s : Twelve.Level) := Eval.place s.next .ink

def plain (x : Sample) : Pins :=
  ⟨fun i => (memory .center x).narrow (Live.low (Slot.arg i)),
   fun j => (memory .center x).narrow (Ribbon.arg j),
   (tips .left x).1,(tips .center x).2⟩

def pins (x : Sample) : Pins :=
  (plain x).brush (decide (Boot.ordinal x = inkAt x.s)) (atSite none x).core.val.color

variable (m : ℕ)

def here : Test m 67 (fun x => Boot.ordinal x = inkAt x.s) :=
  (statement m).eq (((first m).head.sub (Form.const 2)).widen (e := 63))

def tint : Flag m 67 (fun x => (atSite none x).core.val.color) :=
  Form.use (headIn none).color.widen

def wire (i : Fin Ribbon.count) :
    Flag m 67 (fun x => (memory .center x).narrow i.val) :=
  (Inlet.array (A := fun _ => Digits.flag) (Sizes.bit m).widen
    (RegisterIn.atPort m .center).narrow i).bit.widen

def actualPins : PinForm m pins where
  left := (Form.use (f := fun x => (tips .left x).1.toNat)
    (Table.lookup (Eval.strip Uniform.device (Eval.Buffer Tips) .left)
      (fun w => w.2.1.toNat))).widen
  held := (Form.use (f := fun x => (tips .center x).2.toNat)
    (Table.lookup (Eval.strip Uniform.device (Eval.Buffer Tips) .center)
      (fun w => w.2.2.toNat))).widen
  data i :=
    let old := wire m ⟨Live.low (Slot.arg i.val),by
      unfold Live.low Slot.box Slot.arg Ribbon.count; simp; omega⟩
    let l := wire m ⟨Ribbon.arg false,by decide⟩
    let r := wire m ⟨Ribbon.arg true,by decide⟩
    let side : Flag m 68 (fun x => if i.val = 0 then (plain x).adj false
        else if i.val = 1 then true else (plain x).adj true) :=
      if a : i.val = 0 then l.widen.change (by intro t _; simp only [a,↓reduceIte]; rfl)
      else if b : i.val = 1 then (Flag.bit true).change (by intro t _; simp only [b]; rfl)
      else r.widen.change (by intro t _; simp only [a,b,↓reduceIte]; rfl)
    let full : Flag m 71 _ :=
      Flag.choose (here m).widen (Flag.both (tint m).widen side) old.widen
    (full.change (g := fun t => ((pins t).data i.val).toNat) (by
      intro t _
      simp only [pins,Pins.brush,decide_eq_true_eq]
      rfl)).widen
  adj j := wire m ⟨Ribbon.arg j,by cases j <;> decide⟩

def extra : Eval.Adjunct Tips := (actualPins m).writer Access.fixed
def suffix : Boot.Suffix := (actualPins m).suffix Access.fixed

theorem direct (t : Sample) (h : Shape m t) :
    (extra m).extra t = (plan Access.fixed t).move (Boot.ordinal t) (elapsed t) (pins t) :=
  (actualPins m).step Access.fixed t h

theorem offered (t : Sample) (h : Shape m t) :
    (suffix m).symbol t = symbol Access.fixed pins t :=
  (actualPins m).spelled Access.fixed t h

variable {m} {p : Plan} (v : Literal p m)

def machine := v.program (extra m) (suffix m)
def feeder := Boot.feed Access.Local (suffix m)
def preparation := Boot.prepared (extra m) (suffix m)

theorem transfer (x : Sample) (h : Eval.Proper Uniform.device (Eval.Buffer Tips) x)
    (shape : Shape m x) :
    (Eval.projection Uniform.device (α := Eval.Buffer Tips)
      (Table.output (machine v) x)).2.2 =
    (plan Access.fixed x.blur).move (Boot.ordinal x.blur) (elapsed x.blur) (pins x.blur) := by
  have k := Eval.update Uniform.device (feeder (m := m))
    (Eval.localTracks Uniform.device (extra m)) (Boot.spare Access.Local v.spare) x h
  exact (congrArg (fun z => z.2.2) k).trans (direct m x.blur shape)

end
end Gacs.Paper.Uniform.Live.Desk
