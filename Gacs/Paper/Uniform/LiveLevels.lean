module

public import Gacs.Paper.Uniform.LiveSpelling

/-! I → 19.5. Generate the two levels of sizes referred to
by the simulated cell's own parameter directory. K and a
are recovered by exact divisions. No next directory, table
or exponent has been placed on the old tape as advice. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Twelve Template
open scoped Classical
noncomputable section
variable (m : ℕ)

def R : Form m 1 (fun t => t.s.plan.R) := Form.use ratio
def K : Form m 3 (fun t => t.s.plan.K) := Form.use Names.scale

theorem packet_growth (s : Level) : s.next.P = s.P*s.plan.a :=
  pow_succ s.plan.a (s.n+1)

theorem block_growth (s : Level) : s.next.Q = s.Q*s.plan.R :=
  pow_succ s.plan.R (s.n+2)

def a : Form m 5 (fun t => t.s.plan.a) :=
  (Form.div (Form.use (f := fun t => t.s.next.P) Names.upperPackets)
    (Names.members m).widen).change (by
      intro t _
      rw [packet_growth]
      exact Nat.mul_div_cancel_left _ (Eleven.lengths t.s.plan t.s.n).2.2.1)

structure Scale (m : ℕ) (u : Sample → Level) where
  common : ∀ t, (u t).plan = t.s.plan
  q : Form m 8 (fun t => (u t).Q)
  p : Form m 8 (fun t => (u t).P)
  pp : Form m 8 (fun t => (u t).next.P)

def q₁ : Form m 2 (fun t => t.s.next.Q) :=
  ((Names.address m).mul (R m)).change (by intro x _; exact (block_growth _).symm)

def p₁ : Form m 4 (fun t => t.s.next.P) := Form.use Names.upperPackets
def p₂ : Form m 6 (fun t => t.s.next.next.P) :=
  ((p₁ m).widen.mul (a m)).change (by intro x _; exact (packet_growth _).symm)

def first : Scale m (fun t => t.s.next) :=
  ⟨fun _ => rfl,(q₁ m).widen,(p₁ m).widen,(p₂ m).widen⟩

def second : Scale m (fun t => t.s.next.next) :=
  ⟨fun _ => rfl,((q₁ m).mul (R m).widen).widen.change
      (by intro x _; exact (block_growth _).symm),
    (p₂ m).widen,((p₂ m).mul (a m).widen).widen.change
      (by intro x _; exact (packet_growth _).symm)⟩

namespace Scale
variable {m} {u : Sample → Level} (v : Scale m u)

def r : Form m 1 (fun t => (u t).plan.R) :=
  (R m).change (by intro t _; rw [v.common])
def k : Form m 3 (fun t => (u t).plan.K) :=
  (K m).change (by intro t _; rw [v.common])

def pre : Form m 10 (fun t => (u t).compute) :=
  ((v.k.mul v.r.widen).widen.mul v.pp).mul v.q.widen

def start : Form m 11 (fun t => (u t).process) := v.pre.add v.pre
def grow : Form m 12 (fun t => (u t).growing) :=
  v.start.add (((v.r.widen.mul v.pp).mul v.q.widen).widen)
def stop : Form m 13 (fun t => (u t).stop) :=
  v.grow.add (((Form.const 9).mul v.q).widen)
def U : Form m 14 (fun t => (u t).U) :=
  v.stop.add (((Form.const 4).mul v.q).widen)
def shrink : Form m 15 (fun t => Gap15.stopAt (u t)) :=
  v.U.sub (((Form.const Gap15.shrinkAges).mul v.q).widen)
def expand : Form m 16 (fun t => Gap15.growAt (u t)) :=
  v.shrink.sub (((Form.const Gap15.expandAges).mul v.q).widen)
end Scale
end
end Gacs.Paper.Uniform.Live.Desk
