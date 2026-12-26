module

public import Gacs.Paper.Frontier.CradleRollback

/-! A terminal nonmember needs real time to arrive. A last continuous mature strip cannot already start at the first two lower calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

open Uniform.Live
variable {d : Bool}

theorem markLag (R : Rise p δ) (funds : funded (lower R).s) (init : (lower R).startBirth)
    (near : inner R o) (date : byStart R t) (last : Mark (lower R) o t d (12000*(lower R).s.Q)) :
    1200*((lower R).s.Q:Time)*(lower R).s.high < t := by
  let r := lower R
  change funded r.s at funds
  have size := (stages r.s).1
  have big : 5400*r.s.Q+12000*r.s.Q+1 < r.s.U := by
    have paid := funds.cover
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  have old : Mature (atCell r.A ⟨o,t⟩) (12000*r.s.Q) := by
    simpa only [pitch,Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using
      (last 0 (by change 0 < r.s.Q;omega)).1
  by_contra! small
  have early : t < ((5400*r.s.Q+1:ℕ):Time)*r.s.low := calc
    _ ≤ 1200*r.s.Q*r.s.high := small
    _ = 600*r.s.Q*(2*r.s.high) := by ring
    _ ≤ 600*r.s.Q*(3*r.s.low) := mul_le_mul_of_nonneg_left (limits r.s).2.2.2.2 zero_le
    _ = ((1800*r.s.Q:ℕ):Time)*r.s.low := by push_cast; ring
    _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) (limits r.s).2.2.1
  have bound : |o-R.x| ≤ 207*Lift21.big p.plan R.n :=
    near.trans (by unfold Lift21.big;omega)
  have m := young r init (by change 5400*r.s.Q+1 < r.s.U;omega)
    (blanket R bound date) early ((p.present _ _).mpr old.live.1) old.live
  have speed : (r.data o t).core.val.age.val ≤ 5400*r.s.Q := m.2
  have age := old.age
  change r.s.U-1 ≤ (r.data o t).core.val.age.val+12000*r.s.Q at age
  omega

theorem stepBack (h : Ramp r o u d (k+1))
    (first : ∀ n < k+1, ¬Ramp r o u d n) :
    ¬ Mark r o k d (12000*r.s.Q) := by
  intro ready
  apply first k (by omega)
  refine ⟨(Nat.cast_le.mpr (Nat.le_succ _)).trans h.1,?_⟩
  intro w time
  rcases lt_or_ge w (↑(k+1:ℕ)) with early|late
  · have eq : ⌊w⌋₊ = k := by
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr early)) (Nat.le_floor time.1)
    intro i site
    have atI : atCell r.A ⟨pitch r o i,w⟩ = atCell r.A ⟨pitch r o i,k⟩ := by
      apply congrArg (fun z => (r.cell z).2.core.val)
      change r.h (pitch r o i) w = r.h (pitch r o i) k
      rw [r.gridline (pitch r o i) w,eq]
    dsimp only
    rw [atI]
    exact ready i site
  exact h.2 w ⟨late,time.2⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

