module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.localData format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure LocalView (d : ℕ) (v : Sample → Control.Local) where
  watch : Block d (fun _ => Binary.watch) (fun x => ((v x).toWatch))
  markWait : Num d (fun x => ((v x).markWait).val)
  release : Num d (fun x => ((v x).release).val)
  slowWait : Num d (fun x => ((v x).slowWait).val)
  passive : Num d (fun x => ((v x).passive).val)
  growWait : ∀ j g, Num d (fun x => ((v x).growWait j g).val)
  marchWait : Num d (fun x => ((v x).marchWait).val)
  thawWait : Num d (fun x => ((v x).thawWait).val)
  syncWait : Num d (fun x => ((v x).syncWait).val)
  raise : Bit d (fun x => ((v x).raise))
  dir : Bit d (fun x => ((v x).dir))
  doomDepth : ∀ j, Num d (fun x => ((v x).doomDepth j).val)
  growDepth : ∀ j g, Num d (fun x => ((v x).growDepth j g).val)
  approval : ∀ j, Bit d (fun x => (v x).approval j)
  result : Block d (fun _ => Binary.result) (fun x => ((v x).result))

namespace LocalView
variable {d : ℕ}

def unpack (v : Sample → Control.Local) (u : Block (d+8) (fun _ => Binary.localData) v) :
    LocalView (d+18) v := by
  let r0 := split (fun _ => Binary.watch)
    (fun _ => Binary.pair (Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1))))) (Binary.pair (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))) (Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result)))))
    (fun x => ((v x).toWatch, ((v x).markWait, (v x).release, (v x).slowWait, (v x).passive), ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.watch)).widen (k := d+8) (by omega)) u
  let r1 := split (fun _ => Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))))
    (fun _ => Binary.pair (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))) (Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result))))
    (fun x => (((v x).markWait, (v x).release, (v x).slowWait, (v x).passive), ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))))).widen (k := d+9) (by omega)) r0.2
  let r2 := split (fun _ => Binary.number (Gap15.markDelay+1))
    (fun _ => Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1))))
    (fun x => ((v x).markWait, (v x).release, (v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (Gap15.markDelay+1))).widen (k := d+10) (by omega)) r1.1
  let r3 := split (fun _ => Binary.number (Control.releaseDelay+1))
    (fun _ => Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))
    (fun x => ((v x).release, (v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (Control.releaseDelay+1))).widen (k := d+11) (by omega)) r2.2
  let r4 := split (fun _ => Binary.number (p₂+1))
    (fun _ => Binary.number (p₁+1))
    (fun x => ((v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (p₂+1))).widen (k := d+12) (by omega)) r3.2
  let r5 := split (fun _ => Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))))
    (fun _ => Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result)))
    (fun x => (((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))))).widen (k := d+10) (by omega)) r1.2
  let r6 := split (fun _ => Binary.both (Binary.both (Binary.number (Gap15.growDelay+1))))
    (fun _ => Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))
    (fun x => ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1))))).widen (k := d+11) (by omega)) r5.1
  let r7 := split (fun _ => Binary.number (p₁+1))
    (fun _ => Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))
    (fun x => ((v x).marchWait, (v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.number (p₁+1))).widen (k := d+12) (by omega)) r6.2
  let r8 := split (fun _ => Binary.number (coolTime+1))
    (fun _ => Binary.number (128+1))
    (fun x => ((v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.number (coolTime+1))).widen (k := d+13) (by omega)) r7.2
  let r9 := split (fun _ => Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth))))
    (fun _ => Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result))
    (fun x => (((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth))))).widen (k := d+11) (by omega)) r5.2
  let r10 := split (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.bit) (Binary.both (Binary.depth)))
    (fun x => ((v x).raise, (v x).dir, (v x).doomDepth))
    ((fixedShift (Binary.bit)).widen (k := d+12) (by omega)) r9.1
  let r11 := split (fun _ => Binary.bit)
    (fun _ => Binary.both (Binary.depth))
    (fun x => ((v x).dir, (v x).doomDepth))
    ((fixedShift (Binary.bit)).widen (k := d+13) (by omega)) r10.2
  let r12 := split (fun _ => Binary.both (Binary.both (Binary.depth)))
    (fun _ => Binary.pair (Binary.both Binary.bit) Binary.result)
    (fun x => ((v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.both (Binary.both (Binary.depth)))).widen (k := d+12) (by omega)) r9.2
  let r13 := split (fun _ => Binary.both Binary.bit) (fun _ => Binary.result)
    (fun x => ((v x).approval, (v x).result))
    ((fixedShift (Binary.both Binary.bit)).widen (k := d+13) (by omega)) r12.2
  exact {
    watch := (r0.1).widen (k := d+18) (by omega)
    markWait := (Block.fin r2.1).widen (k := d+18) (by omega)
    release := (Block.fin r3.1).widen (k := d+18) (by omega)
    slowWait := (Block.fin r4.1).widen (k := d+18) (by omega)
    passive := (Block.fin r4.2).widen (k := d+18) (by omega)
    growWait := fun j g => (Block.fin (separate (fun _ => Binary.number (Gap15.growDelay+1)) (fun x => (v x).growWait j)
      ((fixedShift (Binary.number (Gap15.growDelay+1))).widen (k := d+13) (by omega)) (separate (fun _ => Binary.both (Binary.number (Gap15.growDelay+1))) (fun x => (v x).growWait)
      ((fixedShift (Binary.both (Binary.number (Gap15.growDelay+1)))).widen (k := d+12) (by omega)) r6.1 j) g)).widen (k := d+18) (by omega)
    marchWait := (Block.fin r7.1).widen (k := d+18) (by omega)
    thawWait := (Block.fin r8.1).widen (k := d+18) (by omega)
    syncWait := (Block.fin r8.2).widen (k := d+18) (by omega)
    raise := (Block.bit r10.1).widen (k := d+18) (by omega)
    dir := (Block.bit r11.1).widen (k := d+18) (by omega)
    doomDepth := fun j => ((separate (fun _ => Binary.depth) (fun x => (v x).doomDepth)
      ((fixedShift (Binary.depth)).widen (k := d+14) (by omega)) r11.2 j).rename (fun _ => numberOf_depth _)).widen (k := d+18) (by omega)
    growDepth := fun j g => ((separate (fun _ => Binary.depth) (fun x => (v x).growDepth j)
      ((fixedShift (Binary.depth)).widen (k := d+14) (by omega)) (separate (fun _ => Binary.both (Binary.depth)) (fun x => (v x).growDepth)
      ((fixedShift (Binary.both (Binary.depth))).widen (k := d+13) (by omega)) r12.1 j) g).rename (fun _ => numberOf_depth _)).widen (k := d+18) (by omega)
    approval := fun j => (Block.bit (separate (fun _ => Binary.bit) (fun x => (v x).approval)
      ((fixedShift Binary.bit).widen (k := d+14) (by omega)) r13.1 j)).widen (k := d+18) (by omega)
    result := (r13.2).widen (k := d+18) (by omega) }

def pack (v : Sample → Control.Local) (t : LocalView (d+8) v) :
    Block (d+32) (fun _ => Binary.localData) v := by
  let w0 : Block (d+12) (fun _ => Binary.watch) (fun x => (v x).toWatch) :=
    (t.watch).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.number (Gap15.markDelay+1)) (fun x => (v x).markWait) :=
    (Num.pack (fun x => (v x).markWait) (t.markWait)).widen (k := d+12) (by omega)
  let w2 : Block (d+12) (fun _ => Binary.number (Control.releaseDelay+1)) (fun x => (v x).release) :=
    (Num.pack (fun x => (v x).release) (t.release)).widen (k := d+12) (by omega)
  let w3 : Block (d+12) (fun _ => Binary.number (p₂+1)) (fun x => (v x).slowWait) :=
    (Num.pack (fun x => (v x).slowWait) (t.slowWait)).widen (k := d+12) (by omega)
  let w4 : Block (d+12) (fun _ => Binary.number (p₁+1)) (fun x => (v x).passive) :=
    (Num.pack (fun x => (v x).passive) (t.passive)).widen (k := d+12) (by omega)
  let w5 : Block (d+12) (fun _ => Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (fun x => (v x).growWait) :=
    together (fun _ => Binary.both (Binary.number (Gap15.growDelay+1))) (fun x => (v x).growWait)
      ((fixedShift (Binary.both (Binary.number (Gap15.growDelay+1)))).widen (k := d+10) (by omega)) (fun j => together (fun _ => Binary.number (Gap15.growDelay+1)) (fun x => (v x).growWait j)
      ((fixedShift (Binary.number (Gap15.growDelay+1))).widen (k := d+8) (by omega)) (fun g => (Num.pack (fun x => (v x).growWait j g) (t.growWait j g)).widen (k := d+8) (by omega)))
  let w6 : Block (d+12) (fun _ => Binary.number (p₁+1)) (fun x => (v x).marchWait) :=
    (Num.pack (fun x => (v x).marchWait) (t.marchWait)).widen (k := d+12) (by omega)
  let w7 : Block (d+12) (fun _ => Binary.number (coolTime+1)) (fun x => (v x).thawWait) :=
    (Num.pack (fun x => (v x).thawWait) (t.thawWait)).widen (k := d+12) (by omega)
  let w8 : Block (d+12) (fun _ => Binary.number (128+1)) (fun x => (v x).syncWait) :=
    (Num.pack (fun x => (v x).syncWait) (t.syncWait)).widen (k := d+12) (by omega)
  let w9 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).raise) :=
    (Bit.pack (t.raise)).widen (k := d+12) (by omega)
  let w10 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).dir) :=
    (Bit.pack (t.dir)).widen (k := d+12) (by omega)
  let w11 : Block (d+12) (fun _ => Binary.both (Binary.depth)) (fun x => (v x).doomDepth) :=
    together (fun _ => Binary.depth) (fun x => (v x).doomDepth)
      ((fixedShift (Binary.depth)).widen (k := d+10) (by omega)) (fun j => ((t.doomDepth j).rename (fun _ => (numberOf_depth _).symm)).widen (k := d+10) (by omega))
  let w12 : Block (d+12) (fun _ => Binary.both (Binary.both (Binary.depth))) (fun x => (v x).growDepth) :=
    together (fun _ => Binary.both (Binary.depth)) (fun x => (v x).growDepth)
      ((fixedShift (Binary.both (Binary.depth))).widen (k := d+10) (by omega)) (fun j => together (fun _ => Binary.depth) (fun x => (v x).growDepth j)
      ((fixedShift (Binary.depth)).widen (k := d+8) (by omega)) (fun g => ((t.growDepth j g).rename (fun _ => (numberOf_depth _).symm)).widen (k := d+8) (by omega)))
  let w13 : Block (d+12) (fun _ => Binary.result) (fun x => (v x).result) :=
    (t.result).widen (k := d+12) (by omega)
  let r0 := combine (fun _ => Binary.number (p₂+1))
    (fun _ => Binary.number (p₁+1))
    (fun x => ((v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (p₂+1))).widen (k := d+12) (by omega)) ((w3).widen (k := d+12) (by omega)) ((w4).widen (k := d+12) (by omega))
  let r1 := combine (fun _ => Binary.number (Control.releaseDelay+1))
    (fun _ => Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))
    (fun x => ((v x).release, (v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (Control.releaseDelay+1))).widen (k := d+14) (by omega)) ((w2).widen (k := d+14) (by omega)) ((r0).widen (k := d+14) (by omega))
  let r2 := combine (fun _ => Binary.number (Gap15.markDelay+1))
    (fun _ => Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1))))
    (fun x => ((v x).markWait, (v x).release, (v x).slowWait, (v x).passive))
    ((fixedShift (Binary.number (Gap15.markDelay+1))).widen (k := d+16) (by omega)) ((w1).widen (k := d+16) (by omega)) ((r1).widen (k := d+16) (by omega))
  let r3 := combine (fun _ => Binary.number (coolTime+1))
    (fun _ => Binary.number (128+1))
    (fun x => ((v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.number (coolTime+1))).widen (k := d+12) (by omega)) ((w7).widen (k := d+12) (by omega)) ((w8).widen (k := d+12) (by omega))
  let r4 := combine (fun _ => Binary.number (p₁+1))
    (fun _ => Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))
    (fun x => ((v x).marchWait, (v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.number (p₁+1))).widen (k := d+14) (by omega)) ((w6).widen (k := d+14) (by omega)) ((r3).widen (k := d+14) (by omega))
  let r5 := combine (fun _ => Binary.both (Binary.both (Binary.number (Gap15.growDelay+1))))
    (fun _ => Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))
    (fun x => ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait))
    ((fixedShift (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1))))).widen (k := d+16) (by omega)) ((w5).widen (k := d+16) (by omega)) ((r4).widen (k := d+16) (by omega))
  let r6 := combine (fun _ => Binary.bit)
    (fun _ => Binary.both (Binary.depth))
    (fun x => ((v x).dir, (v x).doomDepth))
    ((fixedShift (Binary.bit)).widen (k := d+12) (by omega)) ((w10).widen (k := d+12) (by omega)) ((w11).widen (k := d+12) (by omega))
  let r7 := combine (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.bit) (Binary.both (Binary.depth)))
    (fun x => ((v x).raise, (v x).dir, (v x).doomDepth))
    ((fixedShift (Binary.bit)).widen (k := d+14) (by omega)) ((w9).widen (k := d+14) (by omega)) ((r6).widen (k := d+14) (by omega))
  let auth : Block (d+12) (fun _ => Binary.both Binary.bit) (fun x => (v x).approval) :=
    together (fun _ => Binary.bit) (fun x => (v x).approval)
      ((fixedShift Binary.bit).widen (k := d+10) (by omega))
      (fun j => (Bit.pack (t.approval j)).widen (k := d+10) (by omega))
  let vote := combine (fun _ => Binary.both Binary.bit) (fun _ => Binary.result)
    (fun x => ((v x).approval, (v x).result))
    ((fixedShift (Binary.both Binary.bit)).widen (k := d+12) (by omega)) auth w13
  let r8 := combine (fun _ => Binary.both (Binary.both (Binary.depth)))
    (fun _ => Binary.pair (Binary.both Binary.bit) Binary.result)
    (fun x => ((v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.both (Binary.both (Binary.depth)))).widen (k := d+14) (by omega)) ((w12).widen (k := d+14) (by omega)) vote
  let r9 := combine (fun _ => Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth))))
    (fun _ => Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result))
    (fun x => (((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth))))).widen (k := d+16) (by omega)) ((r7).widen (k := d+16) (by omega)) ((r8).widen (k := d+16) (by omega))
  let r10 := combine (fun _ => Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))))
    (fun _ => Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result)))
    (fun x => (((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1)))))).widen (k := d+18) (by omega)) ((r5).widen (k := d+18) (by omega)) ((r9).widen (k := d+18) (by omega))
  let r11 := combine (fun _ => Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))))
    (fun _ => Binary.pair (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))) (Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result))))
    (fun x => (((v x).markWait, (v x).release, (v x).slowWait, (v x).passive), ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1)))))).widen (k := d+20) (by omega)) ((r2).widen (k := d+20) (by omega)) ((r10).widen (k := d+20) (by omega))
  let r12 := combine (fun _ => Binary.watch)
    (fun _ => Binary.pair (Binary.pair (Binary.number (Gap15.markDelay+1)) (Binary.pair (Binary.number (Control.releaseDelay+1)) (Binary.pair (Binary.number (p₂+1)) (Binary.number (p₁+1))))) (Binary.pair (Binary.pair (Binary.both (Binary.both (Binary.number (Gap15.growDelay+1)))) (Binary.pair (Binary.number (p₁+1)) (Binary.pair (Binary.number (coolTime+1)) (Binary.number (128+1))))) (Binary.pair (Binary.pair (Binary.bit) (Binary.pair (Binary.bit) (Binary.both (Binary.depth)))) (Binary.pair (Binary.both (Binary.both (Binary.depth))) (Binary.pair (Binary.both Binary.bit) Binary.result)))))
    (fun x => ((v x).toWatch, ((v x).markWait, (v x).release, (v x).slowWait, (v x).passive), ((v x).growWait, (v x).marchWait, (v x).thawWait, (v x).syncWait), ((v x).raise, (v x).dir, (v x).doomDepth), (v x).growDepth, (v x).approval, (v x).result))
    ((fixedShift (Binary.watch)).widen (k := d+22) (by omega)) ((w0).widen (k := d+22) (by omega)) ((r11).widen (k := d+22) (by omega))
  exact (r12).widen (k := d+32) (by omega)

end LocalView
end
end Gacs.Paper.Uniform.Template
