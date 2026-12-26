module

public import Gacs.Paper.Frontier.DuetInherit
public import Gacs.Paper.Frontier.DuetSealGoal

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

/-- A terminal pitch cannot be replaced by a young pitch through
a narrow end interval. Each candidate donor and each surviving
call must draw on the previous, one-pitch wider, slice. -/
theorem sealedCone : SealedCone := by
  intro g j e a c i n k tail atK bound t date cost ownK
  have funds := affordable (room_of_width j.s (Assembly.receiver.room g))
  have slack : stopAt j.s + 36*j.s.Q < j.s.U-1 := by
    have l := funds.fit.2.2
    have := (stages j.s).1
    unfold shrinkAges at l
    omega
  induction n generalizing k t with
  | zero =>
    simp only [byTime,Nat.cast_zero,zero_mul,add_zero] at cost
    exact tail.sealed _ ⟨date.1,cost⟩ k atK ownK
  | succ n ih =>
    have wide : Stage.around i 108 k := atK.weaken (by omega)
    have on := Stage.around.inner tail.inside wide
    have ok := Nat.lt_of_succ_lt on.2
    have start := own tail.row ok
    apply inherited funds ((tail.bundle k wide).short date.2) ownK date.1
      (date.2.trans tail.budget) slack start
      (tail.sealed _ ⟨le_rfl,tail.bound⟩ k wide start) tail.cold
    intro v low used y near h
    have earlier : byTime j.s c v n := cost.spend used
    have d : v ∈ Set.Icc a e.u := ⟨low, le_self_add.trans (used.trans date.2)⟩
    rcases near with rfl|⟨side,rfl⟩
    · exact ih (atK.weaken (by omega)) (by omega) v d earlier h
    cases side
    · cases k with
      | zero => omega
      | succ m =>
        rw [(j.pitch_next e.x m).2] at h ⊢
        exact ih (k:=m) (by unfold Stage.around at atK ⊢;omega) (by omega) v d earlier h
    · rw [(j.pitch_next e.x k).1] at h ⊢
      exact ih (k:=k+1) (by unfold Stage.around at atK ⊢;omega) (by omega) v d earlier h

#print axioms sealedCone

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

