module

public import Gacs.Paper.S17.LaneStart

/-! §16.4 → §20.2. Sustain all directional contacts using the observed physical history at the two outside pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15
namespace Stage.Closed
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed)
variable {side dir : Bool} {i : ℕ}

/-- The entire 127-pitch line including both sentries fits
inside the one protected 134-pitch band. -/
theorem beam_bounds (side dir : Bool) (i : ℕ) (k : i ≤ Twelve.reach) :
    e.lane side-63*j.s.B ≤ e.ray side dir i ∧
    e.ray side dir i ≤ e.lane side+63*j.s.B := by
  have cap : (i:ℤ)*j.s.B ≤ 63*j.s.B :=
    mul_le_mul_of_nonneg_right (by unfold Twelve.reach delta at k; omega) (by positivity)
  have scale : j.M.B = j.s.B := rfl
  have nn : 0 ≤ (i:ℤ)*j.s.B := by positivity
  unfold ray Ten.shift
  rw [scale]
  split <;> omega

/-- Every exposed read needed by the clock proof lies
inside the free band, with the full guard at both dates. -/
theorem guard_ray (quiet : e.free side) (d : e.beginWatch ≤ a)
    (limit : b+3*j.M.P.upper ≤ e.v) (k : i ≤ Twelve.reach)
    (h : t ∈ Set.Icc a b) : guard j.M j.h (e.ray side dir i) t true := by
  obtain ⟨l,r⟩ := e.beam_bounds side dir i k
  exact e.guarded quiet l r (d.trans h.1) ((add_le_add_left h.2 _).trans limit)

/-- Prior visible warm contacts and same-date membership
suffice for every bond. This includes a pending early read. -/
theorem bonded (f : Gap15.funded j.s) (quiet : e.free side) (d : e.beginWatch ≤ a)
    (limit : t+3*j.M.P.upper ≤ e.v) (span : a+2*j.M.P.upper ≤ t)
    (seen : ∀ w ∈ Set.Ico a t, e.Beam side w)
    (ends : ∀ r i, i ≤ Twelve.reach → member j.A (e.ray side r i) t) :
    e.Beam side t := by
  have run (dir : Bool) (i : ℕ) (k : i ≤ Twelve.reach) :
      MemberRun j.A (e.ray side dir i) a t := by
    refine ⟨j.ground,le_self_add.trans span,?_,fun w h => e.guard_ray quiet d limit k h⟩
    rintro w ⟨lo,hi⟩
    rcases hi.eq_or_lt with rfl|h
    · exact ends _ _ k
    exact (seen w ⟨lo,h⟩).cells _ _ k
  refine ⟨ends,?_⟩
  intro dir i k
  exact j.glue_at (r:=dir) f (run dir i k.le)
    (by rw [e.ray_next]; exact run dir (i+1) k) span
    (fun _ h => (seen _ h).bonds _ _ k)

/-- An ordinary interior cannot perish first. A pending read
sees the original paired members, clear of their terminal cut.
For each outer sentry only continued membership is needed. -/
theorem keep (f : Gap15.funded j.s) (quiet : e.free side) (d : e.beginWatch ≤ a)
    (limit : t+3*j.M.P.upper ≤ e.v) (span : a+2*j.M.P.upper ≤ t)
    (seen : ∀ w ∈ Set.Ico a t, e.Beam side w)
    (heads : ∀ w ∈ Set.Ico a t,
      Twelve.reach < e.reading side w ∧ e.reading side w+j.s.Q < j.s.U)
    (outward : ∀ r, member j.A (e.ray side r Twelve.reach) t) :
    e.Beam side t := by
  apply e.bonded f quiet d limit span seen
  intro dir i k
  rcases k.eq_or_lt with rfl|inside
  · exact outward _
  refine j.survives_between (a:=a) ?_
    (fun _ l => (seen _ l).cells _ _ inside.le)
    (fun _ l => e.before_cut (seen _ l) inside.le (heads _ l).1 (heads _ l).2)
    (fun r _ l => e.both (seen _ l) inside r)
    (fun _ l => e.guard_ray quiet d limit inside.le l)
  rw [two_mul,←add_assoc] at span
  exact le_self_add.trans span

end Stage.Closed

end
end Gacs.Paper.Frontier
