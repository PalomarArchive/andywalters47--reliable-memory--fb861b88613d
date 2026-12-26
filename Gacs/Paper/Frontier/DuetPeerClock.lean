module

public import Gacs.Paper.Frontier.DuetWatchPitchGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

/-- An admitted side reading belongs to the very same colony. The
separation paid before initiation keeps its dependency in the cone. -/
theorem sideCredit {j₀ : Bool} 
    (cone : arrives j.s p₀ i t h) (lag : q+j.s.low/4 ≤ t) 
    (prior : ∀ n < j.s.Q, arrives j.s p₀ n q h → Meter (a:=a) j o n w q)
    (source : belonging j.A o (Gap15.near j.A (pitch j o i) j₀) q) :
    w + (posAge j (Gap15.near j.A (pitch j o i) j₀) q:Time)*j.s.low ≤ q := by
  obtain ⟨n,on,eq⟩ := Splice.spot source
  have link : (i:ℤ)+sign j₀ = (n:ℤ) := by
    have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    apply mul_right_cancel₀ pos.ne'
    apply add_left_cancel (a:=o)
    rw [add_mul,←add_assoc]
    change neighborSite j.s (pitch j o i) j₀ = pitch j o n
    rw [Twelve.site_eq]
    exact eq
  have near : Stage.around i 1 n := by
    unfold Stage.around
    cases j₀ <;> simp [sign] at link <;> omega
  rw [eq] at source ⊢
  exact prior n on (cone.side lag near) source

theorem peerClock (watch : Watch (a:=a) j o p₀ w h)
    (cone : arrives j.s p₀ i t h) (lag : q+j.s.low/4 ≤ t) 
    (prior : ∀ n < j.s.Q, arrives j.s p₀ n q h → Meter (a:=a) j o n w q)
    (now : belonging j.A o (pitch j o i) q) :
    nearYoung (j.inputAt (pitch j o i) q) := by
  let x := pitch j o i
  intro r adj mat _
  have eq := (j.nearby adj).2
  change Matched (j.data x q).core.val (((j.inputAt x q).side r).2.core.val) r at mat
  change ((j.inputAt x q).side r).2.core.val.age.val < _
  rw [eq] at mat ⊢
  have home := (Twelve.adjacent_origin x r (j.data x q).core.val.toHead
    (j.data (Ten.shift x r j.M.B) q).core.val.toHead).mpr mat.next
  unfold consistent at home
  rw [Twelve.site_eq] at home
  have source : belonging j.A o (Gap15.near j.A x r) q :=
    ⟨home.symm.trans now.1,mat.that.1⟩
  have bound := sideCredit cone lag prior source
  have upper := bound.trans_lt ((le_self_add.trans lag).trans cone.date |>.trans_lt watch.soon)
  by_contra! no
  exact upper.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr no) zero_le) w)
end
end Gacs.Paper.Frontier.Cradle.Glass

