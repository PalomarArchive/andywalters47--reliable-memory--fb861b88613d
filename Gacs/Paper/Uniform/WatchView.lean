module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.watch format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure WatchView (d : ℕ) (v : Sample → Control.Watch) where
  tick : Bit d (fun x => ((v x).tick))
  depth : ∀ j, Num d (fun x => ((v x).depth j).val)
  dying : ∀ j, Bit d (fun x => ((v x).dying j))
  death : Block d (fun _ => Binary.timer p₁) (fun x => ((v x).death))
  wish : ∀ j, Rank d (fun x => ((v x).wish j))
  req : ∀ j, Block d (fun _ => Binary.request) (fun x => ((v x).req j))
  healing : Num d (fun x => ((v x).healing).val)
  decaying : Bit d (fun x => ((v x).decaying))

namespace WatchView
variable {d : ℕ}

def unpack (v : Sample → Control.Watch) (u : Block (d+8) (fun _ => Binary.watch) v) :
    WatchView (d+15) v := by
  let r0 := split (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.both (Binary.depth)) (Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))))))
    (fun x => ((v x).tick, (v x).depth, (v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.bit))).widen (k := d+8) (by omega)) u
  let r1 := split (fun _ => Binary.both (Binary.depth))
    (fun _ => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit))))))
    (fun x => ((v x).depth, (v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.depth)))).widen (k := d+9) (by omega)) r0.2
  let r2 := split (fun _ => Binary.both (Binary.bit))
    (fun _ => Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))))
    (fun x => ((v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+10) (by omega)) r1.2
  let r3 := split (fun _ => Binary.timer p₁)
    (fun _ => Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit))))
    (fun x => ((v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.timer p₁))).widen (k := d+11) (by omega)) r2.2
  let r4 := split (fun _ => Binary.both (Binary.kind))
    (fun _ => Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))
    (fun x => ((v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.kind)))).widen (k := d+12) (by omega)) r3.2
  let r5 := split (fun _ => Binary.both (Binary.request))
    (fun _ => Binary.pair (Binary.number (healSpan+1)) (Binary.bit))
    (fun x => ((v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.request)))).widen (k := d+13) (by omega)) r4.2
  let r6 := split (fun _ => Binary.number (healSpan+1))
    (fun _ => Binary.bit)
    (fun x => ((v x).healing, (v x).decaying))
    (((fixedShift (Binary.number (healSpan+1)))).widen (k := d+14) (by omega)) r5.2
  exact {
    tick := (Block.bit r0.1).widen (k := d+15) (by omega)
    depth := fun j => ((separate (fun _ => Binary.depth) (fun x => (v x).depth)
      (((fixedShift (Binary.depth))).widen (k := d+10) (by omega)) r1.1 j).rename (fun _ => numberOf_depth _)).widen (k := d+15) (by omega)
    dying := fun j => (Block.bit (separate (fun _ => Binary.bit) (fun x => (v x).dying)
      (((fixedShift (Binary.bit))).widen (k := d+11) (by omega)) r2.1 j)).widen (k := d+15) (by omega)
    death := (r3.1).widen (k := d+15) (by omega)
    wish := fun j => (Block.rank (separate (fun _ => Binary.kind) (fun x => (v x).wish)
      (((fixedShift (Binary.kind))).widen (k := d+13) (by omega)) r4.1 j)).widen (k := d+15) (by omega)
    req := fun j => ((separate (fun _ => Binary.request) (fun x => (v x).req)
      (((fixedShift (Binary.request))).widen (k := d+14) (by omega)) r5.1 j)).widen (k := d+15) (by omega)
    healing := (Block.fin r6.1).widen (k := d+15) (by omega)
    decaying := (Block.bit r6.2).widen (k := d+15) (by omega)
  }

def pack (v : Sample → Control.Watch) (t : WatchView (d+8) v) :
    Block (d+26) (fun _ => Binary.watch) v := by
  let w0 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).tick) :=
    (Bit.pack (t.tick)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.both (Binary.depth)) (fun x => (v x).depth) :=
    together (fun _ => Binary.depth) (fun x => (v x).depth)
      (((fixedShift (Binary.depth))).widen (k := d+10) (by omega)) (fun j => ((t.depth j).rename (fun _ => (numberOf_depth _).symm)).widen (k := d+10) (by omega))
  let w2 : Block (d+12) (fun _ => Binary.both (Binary.bit)) (fun x => (v x).dying) :=
    together (fun _ => Binary.bit) (fun x => (v x).dying)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) (fun j => (Bit.pack (t.dying j)).widen (k := d+10) (by omega))
  let w3 : Block (d+12) (fun _ => Binary.timer p₁) (fun x => (v x).death) :=
    ((t.death)).widen (k := d+12) (by omega)
  let w4 : Block (d+12) (fun _ => Binary.both (Binary.kind)) (fun x => (v x).wish) :=
    together (fun _ => Binary.kind) (fun x => (v x).wish)
      (((fixedShift (Binary.kind))).widen (k := d+10) (by omega)) (fun j => (Rank.pack (t.wish j)).widen (k := d+10) (by omega))
  let w5 : Block (d+12) (fun _ => Binary.both (Binary.request)) (fun x => (v x).req) :=
    together (fun _ => Binary.request) (fun x => (v x).req)
      (((fixedShift (Binary.request))).widen (k := d+10) (by omega)) (fun j => ((t.req j)).widen (k := d+10) (by omega))
  let w6 : Block (d+12) (fun _ => Binary.number (healSpan+1)) (fun x => (v x).healing) :=
    (Num.pack (fun x => (v x).healing) (t.healing)).widen (k := d+12) (by omega)
  let w7 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).decaying) :=
    (Bit.pack (t.decaying)).widen (k := d+12) (by omega)
  let r6 := combine (fun _ => Binary.number (healSpan+1))
    (fun _ => Binary.bit)
    (fun x => ((v x).healing, (v x).decaying))
    (((fixedShift (Binary.number (healSpan+1)))).widen (k := d+12) (by omega)) ((w6).widen (k := d+12) (by omega)) w7
  let r5 := combine (fun _ => Binary.both (Binary.request))
    (fun _ => Binary.pair (Binary.number (healSpan+1)) (Binary.bit))
    (fun x => ((v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.request)))).widen (k := d+14) (by omega)) ((w5).widen (k := d+14) (by omega)) r6
  let r4 := combine (fun _ => Binary.both (Binary.kind))
    (fun _ => Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))
    (fun x => ((v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.kind)))).widen (k := d+16) (by omega)) ((w4).widen (k := d+16) (by omega)) r5
  let r3 := combine (fun _ => Binary.timer p₁)
    (fun _ => Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit))))
    (fun x => ((v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.timer p₁))).widen (k := d+18) (by omega)) ((w3).widen (k := d+18) (by omega)) r4
  let r2 := combine (fun _ => Binary.both (Binary.bit))
    (fun _ => Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))))
    (fun x => ((v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+20) (by omega)) ((w2).widen (k := d+20) (by omega)) r3
  let r1 := combine (fun _ => Binary.both (Binary.depth))
    (fun _ => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit))))))
    (fun x => ((v x).depth, (v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.both (Binary.depth)))).widen (k := d+22) (by omega)) ((w1).widen (k := d+22) (by omega)) r2
  let r0 := combine (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.both (Binary.depth)) (Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.timer p₁) (Binary.pair (Binary.both (Binary.kind)) (Binary.pair (Binary.both (Binary.request)) (Binary.pair (Binary.number (healSpan+1)) (Binary.bit)))))))
    (fun x => ((v x).tick, (v x).depth, (v x).dying, (v x).death, (v x).wish, (v x).req, (v x).healing, (v x).decaying))
    (((fixedShift (Binary.bit))).widen (k := d+24) (by omega)) ((w0).widen (k := d+24) (by omega)) r1
  exact r0

end WatchView
end
end Gacs.Paper.Uniform.Template
