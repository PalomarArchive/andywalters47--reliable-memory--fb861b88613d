module

public import Gacs.Paper.Frontier.RainGlassTimeline

/-! A physical row traced backward by 500 QH has a common earlier printing date 1033 QH before observation. The entire interval costs less than Compute. -/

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
structure CutDates (s : Level) (v w t h : Time) : Prop where
  floor : 2*s.high ≤ v
  back : v+267*s.high < w
  berth : w+1033*(s.Q:Time)*s.high = h
  end₀ : t+500*(s.Q:Time)*s.high = h
  fee : w+oldLag s s.Q = t
  price : h+s.high ≤ t+(512*s.Q:Time)*s.high
  scope : h ≤ v+reachSpan s

variable {D : Design} {r : Stage D δ}

theorem dates (s : Level) (late : 1200*(s.Q:Time)*s.high < h) :
    ∃ v w, CutDates s v w (h-500*(s.Q:Time)*s.high) h := by
  let M := (s.Q:Time)*s.high
  have high := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have q : (3:Time) ≤ s.Q := by exact_mod_cast (show 3 ≤ s.Q by have := (stages s).1;omega)
  have wide : 3*s.high ≤ M := mul_le_mul_of_nonneg_right q zero_le
  rw [mul_assoc] at late
  change 1200*M < h at late
  let w := h-1033*M
  let v := w-400*s.high
  have end₀ : h-500*M+500*M = h := tsub_add_cancel_of_le (by
    rify at wide high late ⊢; linarith only [wide,high,late])
  have berth : w+1033*M = h := tsub_add_cancel_of_le (by
    rify at wide high late ⊢; linarith only [wide,high,late])
  have back : v+400*s.high = w := tsub_add_cancel_of_le (by
    rify at wide high late berth ⊢; linarith only [wide,high,late,berth])
  have fee : oldLag s s.Q = 533*M := by unfold oldLag M;ring
  rw [mul_assoc]
  refine ⟨v,w,?_,?_,by rw [mul_assoc]; exact berth,by rw [mul_assoc];exact end₀,?_,?_,?_⟩
  · rify at wide high late berth back ⊢;linarith only [wide,high,late,berth,back]
  · rify at high back ⊢;linarith only [high,back]
  · rw [fee]
    change w+533*M = h-500*M
    rify at berth end₀ ⊢;linarith only [berth,end₀]
  · rw [mul_assoc]
    change h+s.high ≤ h-500*M+512*M
    rify at end₀ high wide ⊢;linarith only [end₀,high,wide]
  · unfold reachSpan
    rw [mul_assoc]
    change h ≤ v+10000000*M
    rify at berth back high wide ⊢;linarith only [berth,back,high,wide]

theorem CutDates.intact (dates : CutDates j.s v₀ w t h)
    (c : ClearHistory j o h) (body : FreshBody j o h) : Intact (a:=a) j o w h := by
  have paid := dates.berth
  have begin₀ := le_self_add.trans paid.le
  have vis := c.strip le_rfl dates.floor dates.scope
  refine ⟨begin₀,?_,fun k site u range => body.active k site u range.2
    (paid.ge.trans (add_le_add_left range.1 _)),?_⟩
  · have room : 400000000 ≤ j.s.plan.R :=
      Stage.Pending.room_of_width j.s a.margins.smallGap
    have k := j.s.plan.positive
    have l : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have bound : 1551*j.s.Q < j.s.compute := by
      apply Nat.mul_lt_mul_of_pos_right _ (by have := (stages j.s).1;omega)
      exact lt_of_lt_of_le (show 1551 < j.s.plan.R by omega)
        ((Nat.le_mul_of_pos_left _ k).trans (Nat.le_mul_of_pos_right _ l))
    refine paid.ge.trans_lt (add_lt_add_right ?_ _)
    calc
      _ ≤ 1034*(j.s.Q:Time)*j.s.high := by gcongr;norm_num
      _ = 517*(j.s.Q:Time)*(2*j.s.high) := by ring
      _ ≤ 517*(j.s.Q:Time)*(3*j.s.low) :=
        mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2 zero_le
      _ = ((1551*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr bound) (limits j.s).2.2.1
  intro i site y atY
  exact (vis.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 y
    ⟨le_self_add.trans (dates.back.le.trans atY.1.le),atY.2⟩
end
end Gacs.Paper.Frontier.Cradle.Glass


