module

public import Gacs.Paper.Frontier.Toll
public import Gacs.Paper.Frontier.WorkBandRise

/-! §19.4. On thawed columns the March countdown, including both partial endpoints, limits the local age consumed by physical mail. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

def spent (j : Stage D δ) (z : j.L.S) :=
  132*(j.A.F z).age.val + used (j.c.wait z)

/-- Retain the paid three-halves dwell ratio for the two licensed
renewals. Only two possible endpoint calls are free. -/
theorem twiceCalls (r : MemberRun j.A x u t) (g : PairGrid j.A.h x x u t)
    (bound : t ≤ u+(n:Time)*j.s.high) : 2*g.n ≤ 3*n+4 := by
  by_contra! bad
  have step : (g.n-2)+1 < g.n := by omega
  have q := le_of_add_le_add_left
    ((interior_toll g r _ step).trans ((g.point step.le).2.1.trans bound))
  have pos := j.A.M.P.pos
  have ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower := (limits j.s).2.2.2.2
  change ((↑(g.n-2:ℕ):Time)*j.A.M.P.lower) ≤ (n:Time)*j.A.M.P.upper at q
  have c := mul_le_mul_of_nonneg_left ratio (zero_le : (0:Time) ≤ n)
  have nlt : ((↑(3*n:ℕ):Time)*j.A.M.P.lower) <
      ((↑(2*(g.n-2):ℕ):Time)*j.A.M.P.lower) :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_natCast] at c q nlt
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at nlt
  linarith only [q,c,nlt]

theorem paid (run : MemberRun j.A x u t)
    (free : ∀ w ∈ Set.Icc u t, (j.A.F (j.A.h x w)).frozen.val = 0)
    (limit : t ≤ u+(n:Time)*j.s.high) :
    264*Ballot.ageAt j x t ≤ 264*Ballot.ageAt j x u + 3*n+266 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have step (k) (l : k < g.n) :
      spent j (j.A.h x (g.date (k+1))) ≤ spent j (j.A.h x (g.date k)) + 1 := by
    by_cases c : j.A.h x (g.date (k+1)) = j.A.h x (g.date k)
    · rw [c]; omega
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g run l c
    have h := g.point l.le
    have old : (j.A.F (j.A.h x v)).kind = .member := by
      rw [eq]
      exact run.live _ ⟨h.1,h.2.1⟩
    have cold : (j.A.F (j.A.h x v)).frozen.val = 0 := by
      rw [eq]
      exact free _ ⟨h.1,h.2.1⟩
    have l' := g.point (i:=k+1) l
    obtain ⟨cost,rate⟩ := Stage.price_update (j.physical (atTime j.A.h v) x _ e.called)
      old (run.live _ ⟨l'.1,l'.2.1⟩) cold
    let a := (j.A.F (j.A.h x v)).age
    let b := (j.A.F (j.A.h x (g.date (k+1)))).age
    change excess a b (j.c.wait (j.A.h x v)) (j.c.wait (j.A.h x (g.date (k+1)))) = 0 at cost
    change (b.val:ℤ) - a.val ≤ offset a b at rate
    rw [←eq]
    change 132*b.val + _ ≤ 132*a.val + _ + 1
    unfold excess at cost
    norm_num [p₁,p₀] at cost
    omega
  have bound (k) (l : k ≤ g.n) : spent j (j.A.h x (g.date k)) ≤ spent j (j.A.h x u) + k := by
    induction k with
    | zero => rw [g.first,Nat.add_zero]
    | succ k ih =>
      have := ih (Nat.le_of_succ_le l)
      have := step k l
      omega
  have cap := twiceCalls run g limit
  have total := bound g.n le_rfl
  rw [g.last] at total
  have bottom : used (j.c.wait (j.A.h x u)) < 132 := used_lt _
  unfold spent at total
  change 264*(j.A.F (j.A.h x t)).age.val ≤ 264*(j.A.F (j.A.h x u)).age.val + 3*n+266
  omega

theorem pay (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
    (warm : EarlyStrip.margin j lo ≤ u) (later : u ≤ t) (last : t ≤ hi)
    (limit : t ≤ u+(n:Time)*j.s.high) :
    264*heightAt j o i t ≤ 264*heightAt j o i u + 3*n+266 := by
  refine paid ((b.run on).during (le_self_add.trans warm) later last) ?_ limit
  intro w span
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have date : lo+2817*j.s.high < w := by
    refine lt_of_lt_of_le ?_ (warm.trans span.1)
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (2817:Time)<2820) pos) _
  have row := b.strip.rows w ⟨le_self_add.trans date.le,span.2.trans last⟩
  exact j.thawed_rim b.strip.dry b.strip.safe (fun _ h => (b.strip.rows _ h).cohort)
    date (span.2.trans last) (j.rim_self on) (j.row_resident row on)

end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



