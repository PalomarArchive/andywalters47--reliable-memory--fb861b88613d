module

public import Gacs.Paper.Frontier.RowStep
public import Gacs.Paper.Frontier.ShelterLate

/-! Each source sampled by an adjacency instruction agrees with
the pitch's guarded latch at reset in the selected intact pass. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

namespace Record
variable (p : Record e r) (d : Bool)

theorem same (on : i < j.s.Q) {n : ℕ} (pos : 0 < n) (small : n < 347*j.s.Q)
    (obs : spotted j e.x p.a p.b (slotStart j.s r d) i n v) :
    laneAt j e.x (tag (Ribbon.receiver305 g) j d) i v =
      (Post.memory j e.x i (p.run.boot i)).narrow (rowRail d) := by
  let date : Time := p.run.boot i
  have atBoot := p.run.launch i on
  have phase := obs.2
  have high := (spaced j.s r p.run.passage.room d).2
  have earlier : v ≤ date := by
    by_contra! bad
    have le := p.run.passage.strip.monotone on atBoot.warm.le bad.le obs.1.2
    change heightAt j e.x i (p.run.boot i) ≤ heightAt j e.x i v at le
    rw [atBoot.post] at le
    omega
  have ahead : slotStart j.s r d ≤ heightAt j e.x i v := by omega
  have cap := (interval j.s r p.run.passage.room).2.2.1
  have size := (stages j.s).1
  have row : Cycle.Legal.OnRow (rowRail d) := by
    have := Bool.toNat_le d
    unfold Legal.OnRow Adj.rowRail Slot.flag;omega
  exact (rowFromJob (Ribbon.receiver305 g) j p.run.passage on row (margin p d i on)
    (slotAfter j.s r d) obs.1.1 earlier atBoot.ends ahead (by
      change heightAt j e.x i (p.run.boot i) + 1 < j.s.process
      rw [atBoot.post];omega)).symm

end Record

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
