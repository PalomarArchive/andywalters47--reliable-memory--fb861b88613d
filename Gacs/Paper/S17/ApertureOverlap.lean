module

public import Gacs.Paper.S17.AperturePending

/-! §17.2. Start the clock comparison even for two installations less than two dwells apart. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool}

/-- Even overlapping births start a legitimate seam. On the
earlier column the latest output is either its own grant with
a full March count, or an update seeing the other site dark. -/
theorem exposed_start (run : MemberRun j.A x a b)
    (at₀ : switch j.h x a) (credit : 3 < (j.countAt x a).val)
    (time : t ∈ Set.Icc a b) (soon : t < a+2*j.A.M.P.upper)
    (inside : ¬endCell r (j.A.F (j.A.h x t)).toHead)
    (blind : ∀ z, t < z+2*j.A.M.P.upper → z < t →
      ¬seenLetter j.M.L (j.A.h (near j.A x r) z))
    (f : funded j.s) :
    j.OpeningClock x r t b ∧ j.outstanding x r t b := by
  have live (v) (ts : v ∈ Set.Icc a b) : (j.A.F (j.A.h x v)).kind.live := by
    rw [show (j.A.F (j.A.h x v)).kind = .member from run.live _ ts]
    trivial
  have earlier (i) (ai : a ≤ i) (it : i ≤ t) :
      ¬endCell r (j.A.F (j.A.h x i)).toHead := by
    unfold endCell index at inside ⊢
    change ¬(j.markAt x i).addr.val % (j.s.Q:ℤ) = endAddr j.s r
    rw [j.stored f run ai (it.trans time.2), ←j.stored f run time.1 time.2]
    exact inside
  have start : (j.markAt x t).frozen.val ≠ 0 ∨ 3 < (j.countAt x t).val := by
    obtain ⟨s,st,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x t
    rcases (last a time.1 at₀).eq_or_lt with eq₀|e
    · right
      subst s
      unfold countAt
      rw [eq]
      exact credit
    obtain ⟨u,call⟩ := run.read_switch e (st.trans time.2) sw
    have au : a ≤ u := le_of_not_gt (fun p => call.stable _ p e at₀)
    have ut := call.before.trans_le st
    have pin := (marked_donor (j:=r) j.memberUpdates call.called
      (run.live _ ⟨au,ut.le.trans time.2⟩) (live _ ⟨e.le,st.trans time.2⟩)
      (earlier _ au ut.le) (blind _ (soon.trans_le (add_le_add_left au _)) ut)).1
    left
    unfold markAt
    rw [eq]
    exact pin
  have old (v) (ts : v ∈ Set.Ioc t b) (u) (call : PhysicalRead j.A x u v) (u₀ : u < t) :=
    blind u ((ts.1.trans call.short).trans_le
      (add_le_add_right (le_trans le_add_self (two_mul _).ge) _)) u₀
  refine ⟨⟨start,old⟩,?_⟩
  intro v ts u call u₀ changed
  have eq := call.held t u₀.le ts.1
  have m : (j.A.F (j.A.h x u)).kind = .member := by
    rw [←eq]
    exact run.live _ time
  have n : ¬endCell r (j.A.F (j.A.h x u)).toHead := by rwa [←eq]
  have after : v ∈ Set.Icc a b := ⟨time.1.trans ts.1.le,ts.2⟩
  exfalso
  apply changed
  by_cases frost : (j.A.F (j.A.h x u)).frozen.val = 0
  · have rich := start.resolve_left (fun h => h (by unfold markAt;rw [eq];exact frost))
    unfold countAt at rich
    rw [eq] at rich
    exact cold_fixed (j.physical (atTime j.A.h u) x _ call.called) m (run.live _ after) frost rich
  exact ((marked_donor j.memberUpdates call.called m (live v after)
    n (old _ ts _ call u₀)).2 frost).2.2.2
end Stage

end
end Gacs.Paper.Frontier
