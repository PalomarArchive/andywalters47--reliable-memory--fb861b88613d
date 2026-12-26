module

public import Gacs.Paper.Frontier.DuetWatch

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

/-- A known high row cannot be preceded by young central rows as
recently as eighteen dwells ago. A column outside the actual island
would have to gain a quarter-colony of age during those few dwells. -/
theorem Linked.highBefore {w z c : Time} (l : Linked e w z)
    (s : Six.Schedule (completed e).window) (start : 3*j.s.high ≤ w)
    (dry : j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high))
    (past : w ≤ c) (before : c ≤ z) (short : z ≤ c+18*j.s.high)
    (low : ∀ t ∈ Set.Icc (seedAt j.s w) c,
      members j.r j.h e.x t ∧ j.belowAt e.x (j.s.Q/2) t) : False := by
  have room := room_of_width j.s (Assembly.receiver.room g)
  have sz := s.above.core.size
  have centre : j.s.Q/2 < j.s.Q := by omega
  have seed := seed_date start
  have warm := seed.le.trans past
  have begin₀ := le_self_add.trans warm
  obtain ⟨i,left,right,mid,free⟩ := openPitch e s
  have clear : j.cleanStrip e.x i 108 (seedAt j.s w) z := by
    intro k h t date
    exact shieldBack e dry (Nat.lt_of_succ_lt (Stage.around.inner mid h).2) (free k h)
      date.1 (date.2.trans l.next.le)
  have cost : z ≤ c+108*(j.s.low/4) := by
    have rate := (limits j.s).2.2.2.2
    rify at short rate ⊢
    linarith only [rate,short]
  have results := Stage.reserve_cone (j:=j) (o:=e.x) (m:=0) (n:=108)
    (Gap15.affordable room) mid (b:=c) warm
    (fun t date => ⟨(low t date).1,fun k h => by
      have on := Nat.lt_of_succ_lt (Stage.around.inner mid h).2
      have small := (low t date).2
      have dist := pitch_distance (s:=j.s) (n:=508) (low t date).1.2.1 centre k on
        (by unfold Stage.around at h;omega) (by unfold Stage.around at h;omega)
      unfold belowAt at small
      omega⟩)
    clear before (by rw [Nat.cast_ofNat];exact cost)
  have same : Stage.around i 0 i := ⟨le_rfl,le_rfl⟩
  have within : Stage.around i 108 i := same.weaken (by decide)
  have life : MemberRun j.A (point j e.x i) c z :=
    ⟨j.ground,before,fun t d => (results t ⟨begin₀.trans d.1,d.2⟩).1.life i same,
      fun t d => clear i within t ⟨begin₀.trans d.1,d.2⟩⟩
  have bound := j.body_drift life (n:=18) (by rw [Nat.cast_ofNat];exact short)
    (fun t d => (results t ⟨begin₀.trans d.1,d.2⟩).2 i same)
  change (stateRow j.r j.h e.x z i).age.val ≤ (stateRow j.r j.h e.x c i).age.val + 2*18+2 at bound
  have on := Nat.lt_of_succ_lt (Stage.around.inner mid within).2
  obtain ⟨row,first⟩ := low c ⟨begin₀,le_rfl⟩
  have a := pitch_distance (s:=j.s) (n:=400) row.2.1 centre i on (by omega) right
  have b := pitch_distance (s:=j.s) (n:=400) l.full.2.1 on (j.s.Q/2) centre right (by omega)
  have last := l.late
  change 4*j.s.U ≤ 4*(stateRow j.r j.h e.x z (j.s.Q/2)).age.val + 3*j.s.Q at last
  unfold belowAt at first
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

