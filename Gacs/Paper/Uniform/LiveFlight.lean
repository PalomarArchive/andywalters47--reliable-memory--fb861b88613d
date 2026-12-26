module

public import Gacs.Paper.Uniform.LiveTrip

/-! I → F. Elapsed time selects a leg of Copy. Overlapping
unequal widths use both legs via the printed spare interval.
The old mailbox is inactive on the second direct leg. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

structure Flight (m d : ℕ) (v : Sample → Option Leg) where
  route : Sample → Copy
  counter : Sample → ℕ
  path : Trip m d route
  tick : Form m d counter
  active : Flag m d (fun x => (v x).isSome)
  exact : ∀ x, v x = some ⟨route x,counter x⟩ ∨ v x = none

namespace Flight
variable {m d e : ℕ} {a b : Sample → Option Leg}

def widen (u : Flight m d a) (h : d ≤ e := by decide) : Flight m e a :=
  ⟨_,_,u.path.widen h,u.tick.widen h,u.active.widen h,u.exact⟩

def rename (u : Flight m d a) (h : ∀ x, a x = b x) : Flight m d b := (funext h) ▸ u

def off : Flight m (d+1) (fun _ => none) :=
  let q := Position.slim (Form.const (m := m) (d := d) 0) (Form.const 0)
  ⟨fun _ => ⟨lane 0 0,lane 0 0,0⟩,_,⟨q,q,Form.const 0⟩,Form.const 0,Flag.bit false,
    fun _ => Or.inr rfl⟩

def present {u : Sample → Copy} {t : Sample → ℕ} (c : Trip m (d+1) u) (n : Form m (d+1) t) :
    Flight m (d+1) (fun x => some ⟨u x,t x⟩) :=
  ⟨u,t,c,n,Flag.bit true,fun _ => Or.inl rfl⟩

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (u : Flight m d a) (v : Flight m d b) :
    Flight m (d+2) (fun x => if p x then a x else b x) :=
  ⟨_,_,Trip.choose (p := p) c u.path v.path,Form.choose (p := p) c u.tick v.tick,
    Flag.branch c Option.isSome u.active v.active,fun x => by
      by_cases h : p x <;> simp only [h,↓reduceIte]
      · exact u.exact x
      exact v.exact x⟩

variable {v : Sample → Copy} {t : Sample → ℕ}

def temp (Q : ℕ) (c : Copy) : Location :=
  let w := if c.src.place.w == 1 then c.dst else c.src
  lane (Slot.box Slot.buffer false) (if c.length ≤ w.start then 0 else Q-c.length)

def spare (y : Trip m (d+1) v) : Position m (d+12) (fun x => temp x.s.Q (v x)) :=
  let choose := Flag.yes (y.src.width.same (Form.const 1))
  let w := Position.choose choose (y.dst.widen (by omega)) (y.src.widen (by omega))
  let low := (y.length.widen (by omega)).le w.start
  let diff := ((Names.address m).widen (by omega)).sub y.length
  Position.slim (Form.const _) (Form.choose low (Form.const 0) (diff.widen (by omega)))

def run (y : Trip m (d+1) v) (n : Form m (d+1) t) :
    Flight m (d+18) (fun x => (v x).run x.s (t x)) := by
  let q := (Names.address m).widen (e := d+1) (by omega)
  let left := (Form.const 10).mul q
  let last := (Form.const 20).mul q
  let second := Test.flag (left.le (n.widen (by omega)))
  let tick := (n.widen (by omega)).mod left
  let mid := spare y
  let a : Trip m (d+12) (fun x => ⟨(v x).src,temp x.s.Q (v x),(v x).length⟩) :=
    ⟨y.src.widen (by omega),mid,y.length.widen (by omega)⟩
  let b : Trip m (d+12) (fun x => ⟨temp x.s.Q (v x),(v x).dst,(v x).length⟩) :=
    ⟨mid,y.dst.widen (by omega),y.length.widen (by omega)⟩
  let short := choose ((Flag.yes second).widen (e := d+12) (by omega))
    off (present (y.widen (by omega)) (tick.widen (by omega)))
  let long := choose ((Flag.yes second).widen (by omega))
    (present b (tick.widen (by omega))) (present a (tick.widen (by omega)))
  let active := choose ((Flag.yes y.direct).widen (by omega)) short long
  exact (choose ((last.le (n.widen (by omega))).widen (by omega)) off active).rename (by
    intro x
    simp only [Copy.run,Copy.route,temp,lane]
    split_ifs <;> rfl)

end Flight
end
end Gacs.Paper.Uniform.Live
