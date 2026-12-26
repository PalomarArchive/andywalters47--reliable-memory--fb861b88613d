module

public import Gacs.Paper.Uniform.LiveBank

/-! I → F. The fixed-count rows of gate bits and all
command digits share one scalar encoder. Each register
is priced once, independent of the chosen level. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
noncomputable section

structure RegisterOut (m d : ℕ) (v : Sample → Memory) where
  fresh : Flag m d (fun x => (v x).fresh)
  latch : Encoded m d (fun x => Store.latch x.s) (fun x => (v x).latch)
  rack : Encoded m d (fun x => Store.rack x.s) (fun x => (v x).rack)
  courier : Encoded m d (fun x => (Store.header x.s).optional.pair) (fun x => (v x).courier)
  command : ∀ i : Fin 3, Flag m d (fun x => (v x).votes.command i)
  joined : Form m d (fun x => (v x).votes.joined)
  broadcast : Form m d (fun x => (v x).votes.broadcast)
  order : Form m d (fun x => (v x).votes.order)
  retained : Flag m d (fun x => (v x).retained)
  drawn : Flag m d (fun x => (v x).drawn)
  narrow : ∀ i : Fin Ribbon.count, Flag m d (fun x => (v x).narrow i.val)

namespace RegisterOut

variable {m d : ℕ} {v : Sample → Memory}

def assemble (u : RegisterOut m (d+6) v) :
    Form m (d+8) (fun x => Store.store x.s (v x)) := by
  let tape := Form.fields (m := m) (w := fun _ => 1) (Form.const 2)
    Ribbon.count (fun x i => ((v x).narrow i.val).toNat) u.narrow
  let commands := Form.fields (m := m) (w := fun _ => 1) (Form.const 2)
    3 (fun x i => ((v x).votes.command i).toNat) u.command
  let q := (Names.wide m).widen (e := d+6) (by omega)
  let t9 := Form.cons (u.drawn.widen (e := d+7) (by omega))
    ((Sizes.bit m).widen (e := d+7) (by omega)) (tape.widen (by omega))
  let t8 := Form.cons (u.retained.widen (e := d+7) (by omega))
    ((Sizes.bit m).widen (e := d+7) (by omega)) t9
  let t7 := Form.cons (u.order.mod q)
    ((Sizes.order m).widen (e := d+7) (by omega)) t8
  let t6 := Form.cons (u.broadcast.mod q)
    ((Sizes.order m).widen (e := d+7) (by omega)) t7
  let t5 := Form.cons (u.joined.mod q)
    ((Sizes.order m).widen (e := d+7) (by omega)) t6
  let t4 := Form.cons commands
    ((Sizes.command m).widen (e := d+7) (by omega)) t5
  let t3 := Form.cons (u.courier.widen (e := d+7) (by omega))
    ((Sizes.courier m).widen (e := d+7) (by omega)) t4
  let t2 := Form.cons (u.rack.widen (e := d+7) (by omega))
    ((Sizes.rack m).widen (e := d+7) (by omega)) t3
  let t1 := Form.cons (u.latch.widen (e := d+7) (by omega))
    ((Sizes.latch m).widen (e := d+7) (by omega)) t2
  let t0 := Form.cons (u.fresh.widen (e := d+7) (by omega))
    ((Sizes.bit m).widen (e := d+7) (by omega)) t1
  exact t0

end RegisterOut
end
end Gacs.Paper.Uniform.Live
