module

public import Gacs.Paper.Uniform.LiveParitySample

/-! §§13.3,19.1. From all actual age calls of the
literal after warmup, obtain its complete logical trace and
retention on the idle suffix. No check value is an input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {x : Trace} {a : Shape} {lo start len : ℕ}

def endAge (s : Level) (start : ℕ) := start+2*s.Q

structure Paid (s : Level) (a : Shape) (lo len : ℕ) : Prop extends Dedicated a lo where
  size : a.N = s.Q
  price : 2*s.Q+3*a.duration ≤ len

def service (s : Level) (a : Shape) (lo start len : ℕ) (x : Trace) :=
  ∀ i < s.Q, ∀ t, endAge s start ≤ count s i t → count s i t < start+len →
    ∀ k, own k → x (t+1) i k =
      actBit (source (x t) i) (x t i k)
        ((Syntax.execute a lo (count s i t-start) i {}).action k)

theorem gate (size : a.N = s.Q) (z : ℕ) (b : z < a.duration)
    (l : endAge s start + 3*z ≤ t) (h : t < endAge s start + 3*z+3)
    (init : Orders) :
    Syntax.execute a lo (t-start) i init =
      if t = endAge s start + 3*z+1 then a.phase lo z i else {} := by
  unfold endAge at *
  simp only [Syntax.execute,Syntax.stamp,size,ite_eq_right (show ¬t-start < 2*s.Q by omega)]
  split_ifs <;> first | rfl | omega | congr 2; omega

variable (o : Paid s a lo len) (p : service s a lo start len x)
include o p

theorem phase : a.Phase lo (trace s (endAge s start) x) 0 := by
  unfold Shape.Phase
  rw [o.size]
  apply steps
  · intro z b i u t l h k d
    have m : endAge s start + 3*z ≤ count s i t := by unfold count;unfold date at l;omega
    have r : count s i t < endAge s start + 3*z+3 := by unfold count;unfold date at h;omega
    have paid := o.price
    rw [p i u t (by omega) (by unfold endAge at r;omega) k d,gate o.size z b m r]
    unfold active
    split <;> rfl
  rw [← o.size]
  exact dedicated o.toDedicated

theorem rest (b : i < s.Q) (v : own k) :
    x (date s i (start+len)) i k = trace s (endAge s start) x a.duration i k := by
  unfold trace
  rw [read _ v]
  have paid := o.price
  apply steady _ (by unfold date endAge;omega)
  intro t l h
  have u : endAge s start + 3*a.duration ≤ count s i t := by
    unfold count;unfold date at l;omega
  rw [p _ b t (by omega) (by unfold count;unfold date at h;omega) _ v]
  unfold endAge at u
  simp only [Syntax.execute,Syntax.stamp,o.size,ite_eq_right (show ¬count s i t-start < 2*s.Q by omega),
    ite_eq_right (show ¬ ((count s i t-start-2*s.Q)%3=1 ∧
      (count s i t-start-2*s.Q)/3 < a.duration) by omega)]
  rfl


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

