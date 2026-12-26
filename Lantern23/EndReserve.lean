module

public import Lantern23.HighSea

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

namespace HighSea
variable {p : Slot r init} {c h V : Time} {i : ℕ}
namespace ReadEnd
variable (q : ReadEnd p h V)
include q

theorem endReserve (i : ℕ) (on : i < j.s.Q) :
    (stateRow j.r j.h p.p.y V i).age.val < j.s.U-1 := by
  have span : h ≤ V := le_self_add.trans q.length.le
  have common := Nat.lt_of_succ_lt p.s.above.core.inner.2
  have Q := stockWidth j
  have back := pitch_distance (n:=j.s.Q) (q.full V ⟨span,le_rfl⟩).2.1 common _ on
    (by omega) (by omega)
  let u := V-j.s.high
  have hi := Damage.positive j.s
  have roomH : h+j.s.high ≤ V := by
    have wide := Span.wide j
    have len := q.length
    rify at wide len hi ⊢;linarith only [wide,len,hi]
  have su : h ≤ u := le_tsub_of_add_le_left (by rw [add_comm];exact roomH)
  have hV : j.s.high ≤ V := le_add_self.trans roomH
  have endu : u + j.s.high = V := tsub_add_cancel_of_le hV
  have uv : u < V := by rw [← endu];exact lt_add_of_pos_right _ hi
  have start := q.lo.trans su
  have before := p.s.above.young u ⟨start,uv.trans_le q.summit⟩
  unfold Stage.beforeEnd at before
  have drift := j.body_drift (n:=1) (p.s.above.life.during start uv.le q.summit)
    (by simpa only [Nat.cast_one,one_mul] using endu.ge)
    (fun t ht => (p.s.above.measured _ ⟨start.trans ht.1,ht.2.trans q.summit⟩).2.1)
  change (stateRow j.r j.h p.p.y V p.s.pivot).age.val ≤
    (stateRow j.r j.h p.p.y u p.s.pivot).age.val+2*1+2 at drift
  omega
#print axioms endReserve
