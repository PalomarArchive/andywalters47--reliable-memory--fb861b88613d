module

public import Deep23.Seed
public import Deep23.Margin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

set_option maxHeartbeats 2800000
set_option maxRecDepth 4300
namespace Deep
variable {r : Soundings.Row j e} {t : Time} {x : ℤ}

theorem processRoom (j : MachineStage g) :
    10000000000000000000000000000000000000000*j.s.Q ≤ j.s.process := by
  have R : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans
      (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have w : 10000000000000000000000000000000000000000*j.s.Q ≤ Residual.allot j.s :=
    Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ p))
  have k : Residual.allot j.s ≤ j.s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc j.s.plan.K,mul_assoc j.s.plan.K]
    exact Nat.le_mul_of_pos_left _ j.s.plan.positive
  exact (w.trans k).trans le_self_add

/-- Apply through W, since a second priced signal need not precede T. -/
theorem splitThrough (seed : Basin.Seeded r) (start : r.z+10000*j.s.high ≤ t)
    (before : t ≤ r.W) (short : t ≤ r.z+1000000000000000000000000000*halfRead j.s)
    (mem : belonging j.A r.o x t) :
    Turn.splitAt (s:=j.s) (20000000000000000000000000000*j.s.Q) (8000*j.s.Q)
      (j.data x t).core.val.age := by
  have Q := (stages j.s).1
  let N := 10000000000000000000000000000*j.s.Q
  have size := Thrust.large j
  have pos := Damage.positive j.s
  have warm : r.z+18*j.s.high+10*j.s.high ≤ r.z+10000*j.s.high := by
    rify at pos ⊢;linarith only [pos]
  have fee : 1000000000000000000000000000*halfRead j.s < (N:Time)*(j.s.low/4) := by
    have units : 0 < (j.s.Q:Time) := by exact_mod_cast (show 0 < j.s.Q by omega)
    have fast := (limits j.s).2.2.2.2
    unfold halfRead N
    push_cast
    rify at fast units pos ⊢
    nlinarith only [mul_pos units pos,mul_le_mul_of_nonneg_left fast units.le]
  have insideTime : t < r.z+10000*j.s.high+(N:Time)*(j.s.low/4) :=
    (short.trans_lt (add_lt_add_right fee _)).trans_le (add_le_add_left le_self_add _)
  have keep := Turn.stays (N:=N) (throughBadge r) warm
    (by unfold N;omega) (by omega) (secondSeed seed) N le_rfl t x before
      (start.trans le_self_add) insideTime mem
  change Turn.splitAt (s:=j.s) _ _ (j.data x t).core.val.age at keep
  unfold N at keep
  unfold Turn.splitAt at keep ⊢
  omega

theorem noPrice (seed : Basin.Seeded r) (date : t ≤ r.W)
    (start : r.z+500*halfRead j.s ≤ t)
    (close : r.W < r.z+500000000000000000000*halfRead j.s)
    (mem : belonging j.A r.o x t)
    (loud : j.s.process+1000000000000000*j.s.Q < (j.data x t).core.val.age.val)
    (top : (j.data x t).core.val.age.val ≤ Gap15.stopAt j.s) : False := by
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have lo : r.z+10000*j.s.high ≤ t := by
    rify at size pos start ⊢;linarith only [size,pos,start]
  have short : t ≤ r.z+1000000000000000000000000000*halfRead j.s :=
    (date.trans close.le).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have split := splitThrough seed lo date short mem
  have room := processRoom j
  have Q := stockWidth j
  unfold Turn.splitAt at split
  unfold Gap15.stopAt Gap15.shrinkAges at top
  omega

theorem longPrice {init : j.startBirth} (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : Harbor.installed j init) (survey : Survey j e)
    (quarter : Basin.Quarter r) (seed : Basin.Seeded r) :
    Newborn.originAt j e ∨ r.z+400000000000000000000*halfRead j.s ≤ r.T := by
  rcases lt_or_ge r.W (r.z+500000000000000000000*halfRead j.s) with close|paid
  · left
    obtain ⟨i,part,safe,inside⟩ := quarter
    have early : e.a+j.s.next.high < e.v := e.late
    obtain ⟨m,total⟩ := exists_add_of_le
      (early.le.trans le_self_add :
        e.a+j.s.next.high ≤ e.v+9000000000000000000000*halfRead j.s)
    have fee : e.a+m+j.s.next.high = e.v+9000000000000000000000*halfRead j.s := by
      rw [total]
      ac_rfl
    have hit : j.strike (Ten.shift e.x (!r.d) j.s.next.B) e.a r.W r.x r.z := by
      rw [←r.side]
      exact ⟨r.reachAt,r.start,r.recent,r.hit⟩
    obtain ⟨stock,home,growth,color₀⟩ := r.badge
    rcases deepPrice (g:=g) (j:=j) (e:=e) (d:=r.d) (i:=i) init clock finish survey
        (WingLine.tied j) (Nineteen.place j.s e.x r.k) part safe inside
        r.warm r.date r.early r.bound r.quiet stock home growth color₀ close hit
        le_self_add fee with ⟨⟨w,bid⟩,live⟩|⟨t,x,stop,start,mem,loud,top⟩
    · exact .inl ⟨(!r.d,w),bid,live⟩
    rw [←r.side] at mem
    exact (noPrice seed stop start close mem loud top).elim
  right
  have margin := r.signal.2.1
  have before := r.early
  have pos := Thrust.positive j
  rify at margin before paid pos ⊢
  linarith only [margin,before,paid,pos]

end Deep
end
end Gacs.Paper.Frontier.Cradle.Glass
