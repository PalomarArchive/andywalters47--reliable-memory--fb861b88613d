module

public import Gacs.Paper.Frontier.ShelterAscent

/-! The protected pitch cannot jump over a gate. Even if age
decreases during healing we use the first crossing, and the
ordinary drift bound holds over the entire interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

structure Gate (i : ℕ) (t : Time) (k : ℕ) (a : Time) : Prop where
  lo : e.u < a
  hi : a < t
  age : heightAt j e.y i a = k
  earlier : ∀ u, e.u ≤ u → u < a → heightAt j e.y i u < k

variable {e} {n m : ℕ}

theorem Ascent.pass (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    (low : j.s.compute ≤ n) (top : n ≤ j.s.growing) :
    ∃ a, Gate e i t n a := by
  have start : heightAt j e.y i e.u < n := by
    have := z.start
    have pay := compute j.s room
    omega
  have stop : n < heightAt j e.y i t := by
    have late := z.summit
    have large := z.core.size
    change n < (stateRow j.r j.h e.y t i).age.val
    unfold Stage.beforeEnd Level.U Level.stop at late
    omega
  let P := fun c => (j.A.F c).age.val < n
  obtain ⟨a,ua,last,_,high,earlier⟩ := Seventeen.firstExit (P:=P) (x:=point j e.y i)
    j.ground.regular.right j.ground.regular.finite z.life.first start (not_lt.mpr stop.le)
  have exactAge : heightAt j e.y i a ≤ n := by
    by_contra! big
    have run := z.life.during le_rfl ua.le last
    obtain ⟨b,c,ub,ca,call,before,_⟩ := sourceAt run
      (fun u l => (z.measured _ ⟨l.1,l.2.trans last⟩).2.1)
      n 0 (fun _ => ()) (fun _ => ()) (by
        intro g i l change
        obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g run l change
        exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
      start big
    exact (show heightAt j e.y i b < n from earlier b ub.le (call.before.trans_le ca)).ne before
  have eq := exactAge.antisymm (le_of_not_gt high)
  exact ⟨a,ua,lt_of_le_of_ne last (fun same => stop.ne (same ▸ eq.symm)),eq,earlier⟩

theorem Gate.ordered (x : Gate e i t m a) (y : Gate e i t n b) (step : m < n) :
    a < b := by
  rcases lt_trichotomy a b with ok|eq|reverse
  · exact ok
  · subst b; exact False.elim (step.ne (x.age.symm.trans y.age))
  · exact False.elim (step.asymm (y.age ▸ x.earlier b y.lo.le reverse : n < m))

theorem Gate.distant (z : Ascent e i t) (x : Gate e i t m a) (y : Gate e i t n b)
    (step : m + 124000002 < n) : a + 62000000*j.s.high < b := by
  have order := x.ordered y (by omega)
  by_contra! close
  have drift := j.body_drift (n:=62000000)
    (z.life.during x.lo.le order.le y.hi.le) (by rw [Nat.cast_ofNat]; exact close)
    (fun u l => (z.measured u ⟨x.lo.le.trans l.1,l.2.trans y.hi.le⟩).2.1)
  change heightAt j e.y i b ≤ heightAt j e.y i a + 2*62000000+2 at drift
  rw [x.age,y.age] at drift
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

