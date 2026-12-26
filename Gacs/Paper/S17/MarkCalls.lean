module

public import Gacs.Paper.S17.LossChoice
public import Gacs.Paper.S17.Quench

/-! §17.2 → first-loss Decay. The 3.2-million mark cannot be newly charged through a recovery window. Include partial endpoint dwells and arbitrary countdown phases. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Control
open Ten (Input)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a b : Time}

/-- Every strictly interior date of the one-column grid is
a real switch. Only the outer dates may cut a holding interval. -/
theorem interior_call {n : ℕ} (g : PairGrid A.h x x a b) (k : 0 < n) (l : n < g.n) :
    switch A.h x (g.date n) := by
  have after := g.strict _ _ k l.le
  have before := g.strict _ _ l le_rfl
  rw [g.first] at after
  rw [g.last] at before
  rcases (g.point l.le).2.2 with a|e|f|f
  · exact (after.ne a.symm).elim
  · exact (before.ne e).elim
  · exact f
  exact f

/-- Count the complete lower dwells since the first interior
switch, with no charge for the two clipped endpoints. -/
theorem interior_toll (g : PairGrid A.h x x a b) (r : MemberRun A x a b)
    (n : ℕ) (k : n+1 < g.n) : a+(n:Time)*A.M.P.lower ≤ g.date (n+1) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using (g.point k.le).1
  | succ n ih =>
    have h : n+1 < g.n := by omega
    have sep := r.separated_calls (g.point h.le).1 (g.strict _ _ (Nat.lt_succ_self _) k.le)
      (g.point k.le).2.1 (interior_call (A:=A) g (by omega) h)
      (interior_call (A:=A) g (by omega) k)
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left (ih h) _).trans sep

/-- The inspected history consumes at most 150002 clock
slots in the 100000-upper-period recovery allowance. -/
theorem short_grid (g : PairGrid A.h x x a b) (r : MemberRun A x a b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) (short : b ≤ a+100000*A.M.P.upper) :
    g.n ≤ 150002 := by
  by_contra total
  have k : 150001+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g r _ k).trans ((g.point k.le).2.1.trans short))
  have pos := A.M.P.pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_zero,
    NNReal.coe_ofNat,NNReal.coe_natCast] at ratio q pos
  norm_num at q
  linarith

variable {i : Input (Control.S s)} {d : Control.D s}

def markCredit (d : Control.D s) := reloadCost d.markWait

/-- The countdown can lose at most one unit of credit per
switch, even when the old timer is a corrupted zero. -/
theorem mark_paid (p : Follows i d) (old : i.center.2.kind.live) (live : d.kind.live) :
    markCredit i.center.2 ≤ markCredit d + 1 := by
  have eq := congrArg (fun y => y.2.2.1) (p.service old live)
  rw [←service_eq] at eq
  change (waitStep (decide (Gap15.slowMark (read i) i.center.2.markWait)) i.center.2.markWait).2 = d.markWait at eq
  unfold markCredit
  rw [←eq]
  have k := i.center.2.markWait.isLt
  have n : 0 < Gap15.markDelay := by decide
  unfold waitStep
  split_ifs <;> simp only [reloadCost,loaded,n.ne'] <;> split_ifs <;> omega

/-- Freshly revived members cannot carry a decaying bit or
a nearly expired old timer from their latent predecessor. -/
theorem mark_fresh (p : Follows i d) (l : i.center.2.kind = .latent)
    (m : d.kind = .member) : d.decaying = false ∧ markCredit d = Gap15.markDelay := by
  obtain ⟨w,rfl⟩ := p.on (by simp [m])
  have no : ¬Control.continuing i (change i) := fun g => g.1.2 l
  have z (d : Control.D s) : (put d w).decaying = d.decaying := by unfold put;split <;> rfl
  unfold markCredit
  rw [z,put_markWait]
  simp only [assembled,ite_eq_right no]
  exact ⟨trivial,rfl⟩

/-- Above the final count the only ways to acquire a
new mark are to expose an exhausted member or see a larger
neighboring Healing field while unexposed. -/
theorem early_mark (p : Follows i d) (old : i.center.2.kind.live) (live : d.kind.live)
    (cold : i.center.2.decaying = false) (hot : d.decaying = true) (high : 1 < markCredit i.center.2) :
    (anyExposed (read i) ∧ Gap15.exhausted (read i).center) ∨
    (¬anyExposed (read i) ∧ Fourteen.higher (read i)) := by
  have eq := congrArg (fun y => y.2.1) (p.service old live)
  change (Gap15.repairControl (read i) i.center.2.markWait).2.1 = d.decaying at eq
  rw [hot] at eq
  by_cases e : anyExposed (read i)
  · have c := (Gap15.slow_mark _ _ e).2.1.mp eq
    have price : i.center.2.markWait.val ≠ 1 := by
      intro d
      simp [markCredit,reloadCost,d] at high
    exact .inl ⟨e,(c.resolve_left (by change i.center.2.decaying ≠ true; simp [cold])).resolve_left price⟩
  right
  refine ⟨e,?_⟩
  by_contra miss
  rw [Gap15.clear_mark _ _ e miss] at eq
  contradiction

end
end Gacs.Paper.Seventeen
