module

public import Gacs.Paper.Uniform.LiveFlight

/-! I → F. Select a physical payload slice, then the two
check ribbons, in the actual layout. The address, destination,
source and slice index may all vary with the level and clock. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section
variable {m d : ℕ} {a b i j n t : Sample → ℕ} {h : Sample → Bool}

def Form.box (v : Form m (d+1) a) (hi : Flag m (d+1) h) :
    Form m (d+3) (fun x => Slot.box (a x) (h x)) :=
  ((Form.const 2).mul v).add (hi.widen (by omega))

namespace Flight

def one (p : Form m (d+1) a) (q : Form m (d+1) b)
    (x : Form m (d+1) i) (y : Form m (d+1) j) (z : Form m (d+1) n) (r : Form m (d+1) t) :
    Flight m (d+18) (fun u => transferOne u.s (a u) (b u) (i u) (j u) (n u) (t u)) :=
  run ⟨Position.slim p x,Position.slim q y,z⟩ r

def both (p : Form m (d+1) a) (q : Form m (d+1) b)
    (x : Form m (d+1) i) (y : Form m (d+1) j) (z : Form m (d+1) n) (r : Form m (d+1) t) :
    Flight m (d+24) (fun u => transferPair u.s (a u) (b u) (i u) (j u) (n u) (t u)) :=
  let c := (Form.const 20).mul (Names.address m)
  let bit := Test.flag ((c.widen (e := d+2) (by omega)).le (r.widen (by omega)))
  one ((p.widen (by omega)).box bit) ((q.widen (by omega)).box bit)
    (x.widen (by omega)) (y.widen (by omega)) (z.widen (by omega))
    ((((r.widen (e := d+2) (by omega)).mod (c.widen (by omega)))).widen (by omega))

def unloadAt (index : Form m (d+6) i) (dst : Form m (d+6) a)
    (start : Form m (d+6) j) (part : Form m (d+6) n) :
    Trip m (d+16) (fun x => unload x.s (i x) (a x) (j x) (n x)) := by
  let q : Form m (d+6) (fun x => columns x.s) :=
    (Form.use (f := fun x => columns x.s) Names.width).widen (by omega)
  let source := index.mul q
  let size : Form m (d+6) (fun x => span x.s) :=
    (Form.use (f := fun x => span x.s) Names.length).widen (by omega)
  let data : Trip m (d+14) (fun x => ⟨⟨i x*columns x.s,.stack x.s.P⟩,
      lane (low (a x)) (j x),span x.s⟩) :=
    ⟨Position.wide (source.widen (by omega)) ((Names.members m).widen (by omega)),
     Position.slim ((dst.box (Flag.bit false)).widen (by omega)) (start.widen (by omega)),
     size.widen (by omega)⟩
  let first := part.same (Form.const 1)
  let offset := Form.choose (Flag.yes first) (Form.const 0) (q.widen (by omega))
  let other := Form.box (Form.const Slot.redun) (Flag.neg first)
  let dest := (start.widen (by omega)).add offset
  let check : Trip m (d+14) (fun x =>
      ⟨lane (Slot.box Slot.redun (n x != 1)) (i x*columns x.s),
       lane (high (a x)) (j x + if n x == 1 then 0 else columns x.s),columns x.s⟩) :=
    ⟨Position.slim (other.widen (by omega)) (source.widen (by omega)),
     Position.slim ((dst.box (Flag.bit true)).widen (by omega)) (dest.widen (by omega)),
     q.widen (by omega)⟩
  exact Trip.choose ((Flag.yes (part.same (Form.const 0))).widen (by omega)) data check

def spreading (index : Form m (d+6) i) (dst : Form m (d+6) a)
    (start : Form m (d+6) j) (r : Form m (d+6) t) (back : Bool) (plain : Bool := false) :
    Flight m (d+36) (fun x => spread x.s (i x) (a x) (j x) (t x) back plain) := by
  let span := ((Form.const 20).mul (Names.address m)).widen (e := d+6) (by omega)
  let slot := r.div span
  let u := unloadAt (index.widen (by omega)) (dst.widen (by omega))
    (start.widen (by omega)) slot
  let path : Trip m (d+17) (fun x =>
      let source := unload x.s (i x) (a x) (j x) (t x / (20*x.s.Q))
      if back then source.reverse else source) := by
    cases back
    · exact u
    exact u.reverse
  let count : Form m (d+6) (fun x => x.s.next.P) :=
    (Form.use (f := fun x => x.s.next.P) Names.upperPackets).widen (by omega)
  let b := Test.both (p := fun _ => plain = true)
    (Flag.yes (Flag.bit (m := m) (d := d+9) plain)) ((Form.const 0).lt slot)
  let skip := Test.either ((count.le index).widen (by omega))
    (Test.either (((Form.const 3).le slot).widen (by omega)) b)
  exact choose (skip.widen (by omega)) off (run path ((r.mod span).widen (by omega)))

end Flight
end
end Gacs.Paper.Uniform.Live
