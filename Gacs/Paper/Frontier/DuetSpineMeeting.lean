module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.S17.Relight.SlowMark
public import Gacs.Paper.Frontier.DuetSpineWardUse

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- The actual marking and two-phase Die budget guarantees a meeting
on the inward port of a held member, away from the clock warm-up. -/
theorem meeting (cnt : i+1 ≤ 75) (warm : beginRim j.s a ≤ w)
    (space : w+3200500*j.s.high ≤ v) (done : v ≤ b)
    (left : ∀ z ∈ Set.Icc w v, belonging j.A o (site j y D i) z) :
    ∃ c, w+42*j.s.high ≤ c ∧ c ≤ w+3200500*j.s.high ∧
      belonging j.A o (site j y D (i+1)) c ∧ j.contact (site j y D i) D c := by
  have aw : a ≤ w := le_self_add.trans warm
  have slack : w+42*j.s.high+3200300*j.s.high ≤ w+3200500*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run := R.run (i:=i) (by omega) aw (le_self_add.trans space) done
    (fun z h => (left z h).2)
  obtain ⟨c,clock,met⟩ := Slow.contact_in (dir:=D)
    ((R.safe _ (by omega)).narrow aw done) run le_self_add (slack.trans space)
    (fun z h => R.inside (by omega) (left z ⟨le_self_add.trans h.1,h.2.trans (slack.trans space)⟩))
  have wc := le_self_add.trans clock.1
  have cv := clock.2.trans (slack.trans space)
  exact ⟨c,clock.1,clock.2.trans slack,
    R.forward (by omega) (warm.trans wc) (cv.trans done) (left c ⟨wc,cv⟩) met,met⟩

/-- With the same observed ancestor at both visits, the later member
has an uninterrupted suffix. Its first settled joint persists. -/
theorem repeatCase (cnt : n ≤ 75) (warm : beginRim j.s a ≤ w)
    (time : c ∈ Set.Icc w v) (vt : v ≤ t) (done : t ≤ b)
    (space : c+markTime j.s (n-(i+1))+3200500*j.s.high ≤ v)
    (left : ∀ z ∈ Set.Icc w v, belonging j.A o (site j y D i) z)
    (first : Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) c n)
    (future : Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n) :
    belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v := by
  have ok := first.distance.1.trans cnt
  have cw := warm.trans time.1
  have arc := sameLine R cnt cw (time.2.trans vt) done first future
  let z := c+markTime j.s (n-(i+1))
  have wz : w ≤ z := time.1.trans le_self_add
  have zv : z ≤ v := le_self_add.trans space
  have lv (u) (h : u ∈ Set.Icc z v) := left u ⟨wz.trans h.1,h.2⟩
  obtain ⟨r,zr,rv,_,joint⟩ := R.meeting ok (warm.trans wz) space (vt.trans done) lv
  have cost : z+41*j.s.high ≤ r :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans zr
  exact ⟨(arc _ ⟨zv,vt⟩).current.2,
    R.pairHeld (by omega) (le_self_add.trans (warm.trans wz)) cost
      (rv.trans space) (vt.trans done) lv
      (fun u h => (arc _ ⟨h.1,h.2.trans vt⟩).current.2.2) joint⟩

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

