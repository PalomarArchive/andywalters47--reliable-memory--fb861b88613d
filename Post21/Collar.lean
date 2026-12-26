module

public import Post21.Route
public import Gacs.Paper.Frontier.DuetImpactShoulders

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

def Collar (j : MachineStage g) (o : ℤ) (c t : Time) (scar : Fin 2 → ℕ) : Prop :=
  scar 0 = 0 ∧ ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      let i := Caller.offset j.s f k
      Stage.inside j.s i Curtain.radius ∧ j.cleanStrip o i Curtain.radius c t

theorem Route.collar (route : Route j e c X z x b) (fits : Fits (g:=g) j e scar) :
    Collar j e.x c e.v scar := by
  obtain ⟨edge,own⟩ := fits c route.last.recent
  refine ⟨edge,?_⟩
  intro f away k
  let i := Caller.offset j.s f k
  have h : Stage.inside j.s i 1000000000000000 := (own f away k).1
  have clean : j.cleanStrip e.x i 1000000000000000 c e.v := (own f away k).2
  have r : Curtain.radius = 1000000063 := rfl
  change Stage.inside j.s i Curtain.radius ∧ j.cleanStrip e.x i Curtain.radius c e.v
  constructor
  · unfold Stage.inside at h ⊢;omega
  intro n near
  exact clean n (by unfold Stage.around at near ⊢;omega)

theorem collarColumn (mid : Stage.inside j.s i Curtain.radius)
    (safe : j.cleanStrip o i Curtain.radius c t)
    (start : c+2*j.s.high ≤ v) (stop : w ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ u ∈ Set.Icc v w, viewed j.A (pitch j o i) u := by
  have floor : 2*j.s.high ≤ v := le_add_self.trans start
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v w) :
      viewed j.A (pitch j o k) y := by
    intro u before seen
    change y < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans range.1).trans_lt seen))
    have near : Stage.around i Curtain.radius k :=
      ⟨by have : 1 ≤ Curtain.radius := by decide
          omega,by have : 1 ≤ Curtain.radius := by decide
                   omega⟩
    have since : c ≤ u := by
      have pos := Damage.positive j.s
      have low := range.1
      rify at pos start seen low ⊢;linarith only [pos,start,seen,low]
    have guard := safe k near u ⟨since,before.trans (range.2.trans stop)⟩
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩
  have left : 0 < i := lt_of_le_of_lt (Nat.zero_le _) mid.1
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


end
end Gacs.Paper.Frontier.Cradle.Glass.Post
