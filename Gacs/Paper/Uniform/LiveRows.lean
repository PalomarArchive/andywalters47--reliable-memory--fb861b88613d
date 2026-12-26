module

public import Gacs.Paper.Uniform.LiveWiring

/-! I → F. Both bands of a transported or voted
codeword use the same fixed slots. Only the peer source
may be selected dynamically. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Wiring
open Template
open scoped Classical
noncomputable section
variable {m d : ℕ} {v : Sample → Orders}
  {a : Sample → ℕ} {b : Sample → Bool}
  (x : Wiring m (d+1) v)

def copy (j r : ℕ) : Wiring m (d+1) (fun t => (v t).take j (none,r)) :=
  x.set j (Operation.fixed (.copy (none,r)))

def pair (j r : ℕ) : Wiring m (d+1) (fun t => (v t).pair j none r) :=
  (x.copy (low j) (low r)).copy (high j) (high r)

def side (j : ℕ) (k : Bool) (r : Form m (d+1) a) :
    Wiring m (d+1) (fun t => (v t).take j (some k,a t)) :=
  x.setPeer j (Link.remote (Flag.bit k) r)

def transfer (j : ℕ) (k : Bool) (r : Form m (d+1) a)
    (w : Wiring m (d+3) v) :
    Wiring m (d+3) (fun t => (v t).pair j (some k) (a t)) :=
  (w.side (low j) k (r.box (Flag.bit false))).side (high j) k (r.box (Flag.bit true))

def fill (j : ℕ) (b : Bool) : Wiring m (d+1) (fun t => (v t).constant j b) :=
  (x.set (low j) (Operation.fixed (.fill b))).set (high j) (Operation.fixed (.fill b))

def vote (j a b c : ℕ) : Wiring m (d+1) (fun t => (v t).majority j a b c) :=
  let gate (h : Bool) := Act.vote (none,Slot.box a h) (none,Slot.box b h) (none,Slot.box c h)
  (x.set (low j) (Operation.fixed (gate false))).set (high j) (Operation.fixed (gate true))

def closing : Wiring m (d+1) (fun t => finish (v t)) :=
  ((x.pair Slot.util Slot.hold).pair (Slot.display false) (Slot.temp false)).pair
    (Slot.display true) (Slot.temp true)

def overlay : Wiring m (d+1) (fun t => Live.overlay (v t)) :=
  let gate (h : Bool) := Act.xor (none,Slot.box Slot.hold h) (none,Slot.box drawSlot h)
  (x.set (low markedSlot) (Operation.fixed (gate false))).set (high markedSlot) (Operation.fixed (gate true))

def triple {g : Sample → ℕ} (j : Form m (d+1) g) (a b c : ℕ) (w : Wiring m (d+7) v) :
    Wiring m (d+11) (fun t => (v t).majority (g t) a b c) :=
  let gate (h : Bool) := Act.vote (none,Slot.box a h) (none,Slot.box b h) (none,Slot.box c h)
  (w.write (j.box (Flag.bit false)) (Operation.fixed (gate false))).write
    ((j.box (Flag.bit true)).widen (by omega)) (Operation.fixed (gate true))

end
end Gacs.Paper.Uniform.Live.Wiring
