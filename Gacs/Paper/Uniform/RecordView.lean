module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.record x.s format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure RecordView (d : ℕ) (v : ∀ x : Sample, D x.s) where
  core : Block d (fun x => Binary.cell x.s) (fun x => ((v x).core.val))
  ends : ∀ j, Signed d (fun x => ((v x).ends j).val)
  residence : Num d (fun x => (v x).residence.val)
  localPart : Block d (fun _ => Binary.localData) (fun x => ((v x).toLocal))

namespace RecordView
variable {d : ℕ}

def unpack (v : ∀ x : Sample, D x.s) (u : Block (d+8) (fun x => Binary.record x.s) v) :
    RecordView (d+11) v := by
  let r0 := split (fun x => Binary.cell x.s)
    (fun x => Binary.pair (Binary.both (Binary.address x.s))
      (Binary.pair (Binary.number (100*x.s.U+1)) Binary.localData))
    (fun x => ((v x).core.val, (v x).ends, (v x).residence, (v x).toLocal))
    ((shiftCell).widen (k := d+8) (by omega)) u
  let r1 := split (fun x => Binary.both (Binary.address x.s))
    (fun x => Binary.pair (Binary.number (100*x.s.U+1)) Binary.localData)
    (fun x => ((v x).ends, (v x).residence, (v x).toLocal))
    ((shiftEnds).widen (k := d+9) (by omega)) r0.2
  let r2 := split (fun x => Binary.number (100*x.s.U+1))
    (fun _ => Binary.localData)
    (fun x => ((v x).residence, (v x).toLocal))
    (shiftResidence.widen (k := d+10) (by omega)) r1.2
  exact {
    core := (r0.1).widen (k := d+11) (by omega)
    ends := fun j => (Block.address (separate (fun x => Binary.address x.s) (fun x => (v x).ends)
      ((shiftAddr).widen (k := d+10) (by omega)) r1.1 j)).widen (k := d+11) (by omega)
    residence := Block.fin r2.1
    localPart := r2.2
  }

def pack (v : ∀ x : Sample, D x.s) (t : RecordView (d+8) v) :
    Block (d+16) (fun x => Binary.record x.s) v := by
  let w0 : Block (d+12) (fun x => Binary.cell x.s) (fun x => (v x).core.val) :=
    ((t.core)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun x => Binary.both (Binary.address x.s)) (fun x => (v x).ends) :=
    together (fun x => Binary.address x.s) (fun x => (v x).ends)
      ((shiftAddr).widen (k := d+10) (by omega)) (fun j => (Signed.address (fun x => (v x).ends j) (t.ends j)).widen (k := d+10) (by omega))
  let w2 := combine (fun x => Binary.number (100*x.s.U+1))
    (fun _ => Binary.localData)
    (fun x => ((v x).residence, (v x).toLocal))
    (shiftResidence.widen (k := d+10) (by omega))
    ((Num.pack (fun x => (v x).residence) t.residence).widen (k := d+10) (by omega))
    (t.localPart.widen (k := d+10) (by omega))
  let r1 := combine (fun x => Binary.both (Binary.address x.s))
    (fun x => Binary.pair (Binary.number (100*x.s.U+1)) Binary.localData)
    (fun x => ((v x).ends, (v x).residence, (v x).toLocal))
    ((shiftEnds).widen (k := d+12) (by omega)) ((w1).widen (k := d+12) (by omega)) w2
  let r0 := combine (fun x => Binary.cell x.s)
    (fun x => Binary.pair (Binary.both (Binary.address x.s))
      (Binary.pair (Binary.number (100*x.s.U+1)) Binary.localData))
    (fun x => ((v x).core.val, (v x).ends, (v x).residence, (v x).toLocal))
    ((shiftCell).widen (k := d+14) (by omega)) ((w0).widen (k := d+14) (by omega)) r1
  exact r0

end RecordView
end
end Gacs.Paper.Uniform.Template
