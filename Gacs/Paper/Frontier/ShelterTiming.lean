module

public import Gacs.Paper.Frontier.ShelterFlightGoal

/-! The protected strips need no initial low row. At the left gate
every pitch has time to thaw before reset. At the right gate the
last required Interpret event at pitch zero has already occurred. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

namespace Interval
theorem launch (room : 400000000 ≤ j.s.plan.R) (core : Core j.s i)
    (start : heightAt j o i a = beginRound j.s r)
    (finish : heightAt j o i b = endRound j.s r)
    (ab : a < b) (strip : j.RimStrip o a b i) :
    Passage j o a b i r ∧ resetAge j.s r + 16*j.s.Q < heightAt j o 0 b := by
  have on : i < j.s.Q := Nat.lt_of_succ_lt core.inner.2
  have zero := Nat.zero_lt_of_lt on
  have w := (interval j.s r room).2.2.2
  have size := core.size
  have time : a+j.s.high ≤ b := by
    by_contra! near
    have run : MemberRun j.A (point j o i) a b :=
      ⟨j.ground,ab.le,fun u h => ((strip.rows u h).2.2 i on).2,strip.safe i on⟩
    have advance := j.body_drift (n:=1) run (by simpa using near.le) (by
      intro u h
      change heightAt j o i u < j.s.U-1
      rcases h.2.eq_or_lt with eq|lt
      · have high := (roundRange j.s r room).2.2
        have spare := (Ballot.margin j.s room).2
        rw [eq,finish];omega
      · exact lt_trans (Nat.lt_succ_self _) (whole_early (strip.rows u h)
          strip.inside on (strip.low u ⟨h.1,lt⟩)))
    change heightAt j o i b ≤ heightAt j o i a + 2*1+2 at advance
    rw [start,finish] at advance
    unfold beginRound endRound Eval.unit at advance
    omega
  refine ⟨⟨strip,room,time,?_⟩,?_⟩
  · intro k body
    have p : heightAt j o k a ≤ heightAt j o i a + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows a ⟨le_rfl,ab.le⟩).2.1 on k body (by omega) (by omega)
    rw [start] at p
    unfold beginRound at p
    unfold resetAge
    omega
  have p : heightAt j o i b ≤ heightAt j o 0 b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (strip.rows b ⟨ab.le,le_rfl⟩).2.1 zero i on (by omega) (by omega)
  rw [finish] at p
  unfold endRound at p
  have room2 := (interval j.s r room).2.2.2
  unfold Eval.unit at room2
  unfold resetAge Eval.unit
  omega

end Interval
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

