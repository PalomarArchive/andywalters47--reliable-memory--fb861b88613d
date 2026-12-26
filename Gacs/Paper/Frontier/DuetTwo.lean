module

public import Gacs.Paper.Frontier.DuetGates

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

/-- Each of the six actual rewrites has at least two complete
rechecks on a real intact strip. The exceptional index may depend
on the rewrite. -/
theorem twoChecks : TwoGoal := by
  intro g j e s h
  let q := (completed e).window
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  choose a b runs using checkDates s h
  have far : Twenty.separated j.s (fun v => Six.padded j.s (a v) (b v)) := by
    apply Six.spaced (j:=j)
    intro v w le u du t dt
    exact Six.far s.above (runs v).2.1 (runs w).1
      (checkGap j.s h v w s.above.core.size le) du dt
  obtain ⟨bad,both⟩ := Twenty.good_two j.r j.h q.guarded far
  refine ⟨bad,?_⟩
  intro v ne
  have dry : ¬risk q (a v) (b v) := by
    rintro ⟨w,hit,left,right⟩
    exact Set.disjoint_left.mp (both v ne) (show w ∈ Six.padded j.s (a v) (b v)
      from ⟨left,right⟩) hit
  obtain ⟨enter,leave,span⟩ := runs v
  have lt := lt_of_le_of_lt le_self_add span
  have ok : a v + j.s.high ≤ b v := le_trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 62000000)) _) span.le
  have strip : j.RimStrip e.x (a v) (b v) s.pivot :=
    (Gate.sound s.above room enter leave lt dry).1
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  have size := s.above.core.size
  have early (x : ℕ) (on : x < j.s.Q) : heightAt j e.x x (a v) + 7000 < readAge j.s h v := by
    have bound : heightAt j e.x x (a v) ≤ heightAt j e.x s.pivot (a v) + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows (a v) ⟨le_rfl,lt.le⟩).2.1 pos x on (by omega) (by omega)
    have mark : heightAt j e.x s.pivot (a v) = startRead j.s h v := enter.age
    unfold readAge
    omega
  have deck := Six.deck strip room ok early
  have late (x : ℕ) (on : x < j.s.Q) : stored j.s h v < heightAt j e.x x (b v) := by
    have bound : heightAt j e.x s.pivot (b v) ≤ heightAt j e.x x (b v) + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows (b v) ⟨lt.le,le_rfl⟩).2.1 on s.pivot pos (by omega) (by omega)
    have mark : heightAt j e.x s.pivot (b v) = endPad j.s h v := leave.age
    have edge : stored j.s h v ≤ writeAge j.s h v + (localVisit j.s 0).code :=
      (stageEdges (Ribbon.receiver305 g) j deck h v).2.1
    unfold endPad at mark
    omega
  obtain ⟨c,dates⟩ := Six.cuts deck late
  exact ⟨⟨a v,b v,c,enter,leave,span,dry,deck,dates⟩⟩

#print axioms twoChecks

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

