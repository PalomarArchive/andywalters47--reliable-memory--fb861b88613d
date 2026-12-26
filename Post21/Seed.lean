module

public import Post21.Pin
public import Reset21.Result
public import Gacs.Paper.Frontier.DuetImpactExcludes

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

structure Seed (j : MachineStage g) (o : ℤ) (b t a w : Time) (dye : Bool) : Prop where
  area : Coverage (g:=g) j o a t
  floor : 2*j.s.high ≤ a
  ready : a+267*j.s.high < w
  date : w+1033*(j.s.Q:Time)*j.s.high = b
  quote : b = a+1200*(j.s.Q:Time)*j.s.high
  voted : Splice.Voted j o a w dye
  done : b ≤ t

namespace Seed
variable (seed : Seed j o b t a w dye)
include seed

theorem past : a+j.s.high < w :=
  (add_le_add_right (le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 267)) _).trans_lt seed.ready

theorem stop : w ≤ t := le_self_add.trans (seed.date.le.trans seed.done)

theorem late : 4*j.s.high < b :=
  (le_add_self.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 267) zero_le) a)).trans_lt
    (seed.ready.trans_le (le_self_add.trans seed.date.le))

theorem coverage (start : w ≤ u) (stop : v ≤ t) :
    Coverage (g:=g) j o u v := by
  have base := le_self_add.trans (seed.past.le.trans start)
  exact ⟨fun low high => seed.area.paid (base.trans low) (high.trans stop),
    fun low high => seed.area.front (base.trans low) (high.trans stop)⟩

theorem view (low : a ≤ u) (high : u ≤ t) (on : i < j.s.Q) :
    viewed j.A (pitch j o i) u :=
  ((seed.area.paid low high (seed.floor.trans low) le_self_add).check i on _ (by simp)).2
    u ⟨le_rfl,le_rfl⟩

theorem column (mid : Stage.inside j.s i 1)
    (start : a ≤ v) :
    Seventeen.Locus.Column j.A (pitch j o i) v t ∧
      ∀ u ∈ Set.Icc v t, viewed j.A (pitch j o i) u := by
  have floor := seed.floor.trans start
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v t) :
      viewed j.A (pitch j o k) y := by
    apply seed.view (start.trans range.1) range.2
    unfold Stage.inside at mid
    omega
  have left : 0 < i := lt_trans Nat.zero_lt_one mid.1
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,clearAt i (by omega)⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
  · intro y range _
    exact clearAt i (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ (by omega) y range

theorem young (start : w ≤ v) (last : v ≤ t)
    (soon : v < w+(j.s.compute:Time)*j.s.low) (on : i < j.s.Q)
    (mem : belonging j.A o (pitch j o i) v) :
    posAge j (pitch j o i) v < j.s.compute := by
  let A := Ribbon.receiver305 g
  have ahead := seed.floor.trans (le_self_add.trans seed.past.le)
  have pw := le_self_add.trans seed.past.le
  have watch : Watch (a:=A) j o i w v := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l site z early cone
      exact seed.view (pw.trans early.le) (cone.date.trans last) site
    intro l site
    have stock := ((seed.voted l site).1.1 w seed.past le_rfl).1
    exact ⟨stock.live,stock.former⟩
  have paid := regrants A j watch i on v start (by simp [arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end Seed
end
end Gacs.Paper.Frontier.Cradle.Glass.Post
