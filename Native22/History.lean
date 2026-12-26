module

public import Native22.Pin
public import Blank22.Price
public import Barrier21.Result
public import Fork21.Margins

/-! The no-hit condition rules out every loss window between the
actual consecutive captures. The older raw content then has to be vacant. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand WorkBand.Cycle Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {c r : Time} {e : j.New}

theorem LastStamp.dry_link (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v)
    (safe : ∀ X q, ¬Damage.Hit j e.x c e.v X q)
    (current : captures j.r j.h e.x e.v) :
    linkedDates j.r j.h e.x c e.v ∧ RawPrint j e.x c = j.U.L.vacancy.vac := by
  rcases last.classify init e.wideAt current with ⟨r,cr,loss⟩|⟨link,vacant,_⟩
  · obtain ⟨u,gap,strike⟩ := last.barrier init spent cr loss.toGapDates
    rcases strike with ⟨X,q,reach,low,high,bad⟩|⟨X,q,reach,low,high,bad,_⟩
    · have fee : 7000000000*j.s.high ≤ halfRead j.s :=
        (mul_le_mul_of_nonneg_right (by norm_num : (7000000000:Time) ≤ 4000000000000)
          zero_le).trans (Blank.room j)
      have endAt := high.trans ((add_le_add_right fee _).trans (half_end gap.toGapDates))
      exact (safe X q ⟨reach,low,endAt.trans le_self_add,bad⟩).elim
    have first : c < q := (gap.after.trans le_self_add).trans_lt low
    exact (safe X q ⟨reach,first.trans_le le_self_add,high,bad⟩).elim
  exact ⟨link,vacant⟩

theorem LastStamp.dry_start (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (safe : ∀ X q, ¬Damage.Hit j e.x c e.v X q) :
    ∃ a, a+3*j.s.high = c ∧ j.clearBand e.x a e.v := by
  obtain ⟨X,z,cluster⟩ := Damage.cluster_exists last
  have first := cluster.old_enough init last
  obtain ⟨a,date⟩ := exists_add_of_le (show 3*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans first.le)
  rw [add_comm] at date
  refine ⟨a,date.symm,?_⟩
  intro y reach q start endAt bad
  refine safe y q ⟨reach,?_,endAt,bad⟩
  have pos := Damage.positive j.s
  rify at pos date start ⊢
  linarith only [pos,date,start]

end
end Gacs.Paper.Frontier.Cradle.Glass
