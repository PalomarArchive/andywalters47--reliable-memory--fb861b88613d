module

public import Gacs.Paper.Frontier.DuetRidgeForeign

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

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

theorem localClean (mid : Stage.inside j.s i 1)
    (safe : j.cleanStrip o i 1 0 t)
    (floor : 2*j.s.high ≤ v) (stop : w ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ u ∈ Set.Icc v w, viewed j.A (pitch j o i) u := by
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v w) :
      viewed j.A (pitch j o k) y := by
    intro u before seen
    change y < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans range.1).trans_lt seen))
    have near : Stage.around i 1 k :=
      ⟨by omega,by omega⟩
    have guard := safe k near u ⟨zero_le,before.trans (range.2.trans stop)⟩
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩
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

/-- The mask at each surviving rail already covers the entire ancestry collar. -/
theorem covered : Covered := by
  intro g j o w t d m a clear floor past stop span mark f away k
  let i := Caller.offset j.s f k
  have mid : Stage.inside j.s i Curtain.radius := (clear.2 f away k).1
  have safe : j.cleanStrip o i Curtain.radius 0 t := (clear.2 f away k).2
  refine ⟨past,stop,span,?_⟩
  rintro x ⟨e,small,rfl⟩
  have buffer : 703 ≤ Curtain.radius := by decide
  unfold Stage.inside at mid
  rw [abs_le] at small
  let l := ((i:ℤ)+e).toNat
  have cast : (l:ℤ) = (i:ℤ)+e := by unfold l;omega
  have eq : pitch j o i + e*j.s.B = pitch j o l := by
    unfold pitch Nineteen.place
    rw [cast]
    ring
  change Seventeen.Locus.Column j.A (pitch j o i + e*j.s.B) a t ∧ _
  rw [eq]
  have side : Stage.inside j.s l 1 := by unfold Stage.inside;omega
  have clean : j.cleanStrip o l 1 0 t := by
    intro h within
    apply safe h
    unfold Stage.around at *
    omega
  obtain ⟨c,seen⟩ := localClean (j:=j) side clean floor le_rfl
  have site : l < j.s.Q := by unfold Stage.inside at side;omega
  exact ⟨c,seen,fun q h => (mark q h l site).1.live,
    (mark w ⟨le_self_add.trans past.le,le_rfl⟩ l site).2.1⟩

#print axioms covered
#print axioms noForeign

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

