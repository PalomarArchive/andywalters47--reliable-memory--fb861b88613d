module

public import Gacs.Paper.S17.FinalGrow
public import Gacs.Paper.S17.GateMeter
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Charge minimum-height corrections on real asynchronous schedules. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- A uniform lower height floor can advance until it reaches
the cap descending from the actual far position. The minimizing
position need not be the same at successive reads. -/
theorem obligated {f : ℕ → ℤ} (h : slope f 20) {i : ℕ} (le : i < 20)
    {N M : ℤ} (floor : ∀ n : ℕ, n ≤ 20 → min N (M - n) ≤ f n)
    (short : f i < min (N+1) (M-i)) : Seventeen.fits f i := by
  have p := floor (i+1) le
  have g := h i le
  refine ⟨by omega,?_⟩
  by_cases z : i = 0
  · exact .inl z
  have prev := h (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at prev
  have := floor (i-1) (by omega)
  exact .inr (by omega)

/-- Elapsed-time payment of m units of floor height.
At the m-th step the preceding visible read must be in the
previous paid interval. It can use any legal pending phase. -/
def reachTick (j : Stage p d) (u : Time) (m : ℕ) := u + m*(2*j.s.high)

namespace Duel
variable (q : Duel j x k a b)
include q

/-- Each pair of upper periods gives one unit of progress
unless the computed cap has already been reached. -/
theorem floor_at (r : Bool) (settled : a+2772*j.s.high+j.s.high ≤ u)
    (m : ℕ) (done : reachTick j u m ≤ t) (tail : t+266*j.s.high ≤ b) :
    let far := up j x k a r u 20
    ∀ i : ℕ, i ≤ 20 → min (far - 20 + m) (far + 20 - i) ≤ up j x k a r t i := by
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  dsimp only
  induction m generalizing t with
  | zero =>
    have last : t ≤ b := le_self_add.trans tail
    have ut : u ≤ t := le_self_add.trans done
    have f := q.grows r (n:=20) le_rfl settled ut last
    intro i il
    have z := floor_height (q.incline r ⟨start.trans ut,last⟩) il
    omega
  | succ m ih =>
    have last : t ≤ b := le_self_add.trans tail
    intro i il
    have ut : u ≤ t := le_self_add.trans done
    have far := q.grows r (n:=20) le_rfl settled ut last
    by_cases top : i=20
    · subst i; omega
    have ir : i < 20 := by omega
    have advance : reachTick j u m + 2*j.s.high ≤ t := by
      simpa only [reachTick,Nat.cast_succ,add_mul,one_mul,←add_assoc] using done
    have next : u ≤ reachTick j u m := le_self_add
    have line := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 44)).2)
    have run := line.during (start.trans next) (le_self_add.trans advance) last
    obtain ⟨w,go,before,_,op⟩ := run.latest advance
    have paid := (add_le_add_left before.le _).trans tail
    have low := ih go paid
    have ow := next.trans go
    have later : a+2772*j.s.high ≤ w := (le_self_add.trans settled).trans ow
    have eq := q.produced r il later before.le last op
    have law := q.grows r il (settled.trans ow) before.le last
    by_contra! breach
    have short : up j x k a r w i < min
        (up j x k a r u 20-20+(m:ℤ)+1) (up j x k a r u 20+20-i) := by omega
    have fit := obligated (q.incline r ⟨start.trans ow,before.le.trans last⟩) ir low short
    have act := eq.1 ⟨q.minimum_acts r ir later (before.le.trans last) fit,
      q.actuator r ir later paid⟩
    have := low i il
    omega

end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier

