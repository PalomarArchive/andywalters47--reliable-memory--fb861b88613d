module

public import Mine.NearEdgeSlot
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! `NearEdgeSlots` from still windows. If every struck pitch is at least 3 from both ends, a `Shoal` opening
fits, and the pen and `Still.near_calm` already do the rest. If one of the last 3 pitches is struck, the opening is a
`Verge`, and the still window must also be swept of foreign members that overlap our row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d}
namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {i m n k : ℕ} {a b u t v : Time}

theorem near_slot_closed (s : r.length ≤ 21) (n : ℕ) : j.warmEnd (slot j v n) r ≤ slot j v (n+1) := by
  have width : (r.length:Time) ≤ 21 := by exact_mod_cast s
  rw [slot_step,warmEnd,serviceTail,ite_eq_left s]
  change slot j v n+5700*j.s.high+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+
    (179*j.s.high+170*j.s.high) ≤ _
  calc
    _ ≤ slot j v n+5700*j.s.high+21*(2174*j.s.high)+2772*j.s.high+
        (179*j.s.high+170*j.s.high) := by gcongr
    _ = _ := by ring

/-- One still window at an end, swept of overlapping foreign members, holds its slot. -/
theorem Still.verge_slot (z : e.Still r a v n) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Verge r) (room : n < 1000)
    (clean : j.Swept e.y r (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high))
    (rim : ¬j.RimLost e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)) :
    e.NearHeld r a (slot j v n) := by
  have low : slot j v n+3700*j.s.high ≤ purged j.A (slot j v n) := by
    change _ ≤ slot j v n+5700*j.s.high
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have top : j.warmEnd (slot j v n) r ≤ slot j v (n+1)+3700*j.s.high :=
    (near_slot_closed shape.short n).trans le_self_add
  have later : v+45490*j.s.high ≤ slot j v n := by unfold slot; exact le_self_add
  have last : j.warmEnd (slot j v n) r ≤ v+60000000*j.s.high := by
    refine (near_slot_closed shape.short n).trans ((slot_mono j v (show n+1 ≤ 1000 by omega)).trans ?_)
    unfold slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)=v+54520490*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have open' : purged j.A (slot j v n) ≤ j.warmEnd (slot j v n) r :=
    le_self_add.trans (after_rounds.trans le_self_add)
  refine q.verge_held f init big shape later last (fun k o w y => z.outside k o w ⟨y.1,y.2.trans top⟩)
    (fun k lk kr bad => z.held k lk kr (fell_mono low top bad)) ?_ (clean.shorter (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) top) ?_
  · rintro ⟨k,lk,kr,missing,w,date,live⟩
    refine z.same ⟨k,lk,kr,fun old => missing ?_,w,⟨low.trans_lt date.1,date.2.trans top⟩,live⟩
    exact stays_member (z.held k lk kr) le_rfl low (open'.trans top) old
  rintro ⟨x,w,t,lo,hi,start,wt,close,stop,rest⟩
  exact rim ⟨x,w,t,lo,hi,low.trans start,wt,close,stop.trans top,rest⟩

end RecoveryWindow
end Stage

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- No struck pitch is one of the last three at either end. -/
def offRim {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow) : Prop :=
  ∀ k < j.s.Q, e.scar k → 3 ≤ k ∧ k+3 < j.s.Q

/-- `NearLate` for strikes that touch pitches 3 to 21 from an end and none of the last three. -/
def NearBandLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → offRim e → ∃ r', e.Shoal r' ∧ e.planted r' a (j.warmEnd (slot j v 25) r') ∧
        ∃ G, e.LateBlame r' v G

/-- Strikes on the last three pitches: one still window, swept of foreign members that overlap our row. -/
def NearRimStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offRim e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        j.Swept e.y r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLost e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q → ∀ m, lip (j:=j) r' m →
          48 < (Seventeen.row j.A e.y (j.observeAt (slot j v n) r') m).age.on)

theorem near_edge_slots_of (band : NearBandLate) (rim : NearRimStill) : NearEdgeSlots := by
  intro g j init e req i v a b r rem tip dark edge
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have some' (r' : Rims j.s) (cover : e.nearClear r') : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  by_cases off : offRim e
  · obtain ⟨r',shape,out,G,blame⟩ := band g j init e req rem tip dark edge off
    obtain ⟨c,hc,still⟩ := still_of_stretch (m:=3) shape.pos shape.top out blame.quiet
    have calm := still.near_calm q paid init large shape (by omega) (by omega)
    refine ⟨r',shape.clear,some' r' shape.clear,3+c,by omega,
      near_calm_held q paid init large shape (by omega) calm,fun bad => ?_⟩
    have l := shape.pos
    have h := shape.top
    omega
  obtain ⟨r',shape,n,idx,still,clean,lost,old⟩ := rim g j init e req rem tip dark off
  exact ⟨r',shape.clear,some' r' shape.clear,n,idx,
    still.verge_slot q paid init large shape idx clean lost,old⟩

/-- relight's exact statement, with the edge input in its two parts. -/
theorem actual_of_edge_parts (one : LateL) (two : LongClocks) (a : NearLate) (b : NearBandLate)
    (b' : NearRimStill) (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_near_parts one two a (near_edge_slots_of b b') c d four
end GTargets
end
end Gacs.Paper.Frontier
