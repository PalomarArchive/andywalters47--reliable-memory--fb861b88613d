module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureTrioErase
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
public import Gacs.Paper.Time19.PressureTrioIssued
public import Gacs.Paper.Time19.PressureTrioVacancy
public import Gacs.Paper.Time19.PressureTrioWake
public import Gacs.Paper.Time19.PressureTrioWakeGoal
public import Gacs.Paper.Time19.PressureTrioWins

@[expose] public section

-- kept: only what the growth proof uses
namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i : ℕ} {d : Bool}


theorem wideQ (e : Round g) : 160000000000000000 ≤ e.j.s.Q :=
  (Nat.pow_le_pow_left (huge g) 2).trans (Nat.pow_le_pow_right
    (show 1 ≤ e.j.s.plan.R from le_trans (by decide) (huge g)) (show 2 ≤ e.j.s.n+2 by omega))

/-- A lower germ really crosses to membership here. Only the physical
letters are specified. In particular the packet and decoder are unrestricted. -/
structure Cross (e : Round g) (o : ℤ) (v : Time) (d : Bool) (i : ℕ) (t : Time) : Prop where
  start : e.stop < t
  ends : t ≤ v
  stamp : switch e.j.h (Nineteen.place e.j.s o i) t
  low : (stateRow e.j.r e.j.h o e.stop i).age.val < e.j.s.U - 10496*e.j.s.Q
  site : ∀ r ∈ Set.Icc e.stop v, let f := stateRow e.j.r e.j.h o r i
    f.addr.val = i ∧ f.color = d ∧
    (r < t → f.kind = .germ) ∧ (t ≤ r → f.kind = .member)

def Written (e : Round g) (o : ℤ) (v : Time) :=
  2*e.j.s.high ≤ e.stop ∧ e.stop+Nineteen.lookback e.j.s ≤ v ∧
  v ≤ byFinish (installed g).plan e.j.n ∧
  ∃ d, ∀ i < e.j.s.Q, ∃ t, Cross e o v d i t

/-- First physical all-member date b. The last switch need not be central. -/
structure Window (e : Round g) (o : ℤ) (b : Time) : Prop where
  near : Chase.near (installed g).plan e.j.n e.x o
  after : (SelfOrg.start (installed g).plan e.j.n : Time) ≤ b
  floor : e.stop+Nineteen.lookback e.j.s ≤ b
  last : ∃ i < e.j.s.Q, ∃ d, Cross e o (b+900000000001*e.j.s.high) d i b
  run : Written e o (b+900000000001*e.j.s.high)
  young : ∀ t ∈ Set.Icc b (b+900000000001*e.j.s.high),
    members e.j.r e.j.h o t ∧ lowRow e.j.r e.j.h o t

def Capture : Prop :=
  ∀ g (e : Round g) o b, Window e o b →
    ∃ v ∈ Set.Icc b (b+900000000001*e.j.s.high), Written e o v ∧ captures e.j.r e.j.h o v

def Seen : Prop :=
  ∀ g (e : Round g) o v, Chase.near (installed g).plan e.j.n e.x o →
    (SelfOrg.start (installed g).plan e.j.n : Time) ≤ v → Written e o v →
    captures e.j.r e.j.h o v → ∀ d, Cradle.signedAt g e.j o v d →
    arrived (installed g).orbit e.j.w e.j.n e.x

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
