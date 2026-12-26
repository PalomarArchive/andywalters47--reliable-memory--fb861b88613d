module

public import Gacs.Paper.S17.GateDepth

/-! §17.2. The same survival hypothesis required of a persistent
discrepancy discharges early tip decay. No timing assumption on the
contents of the corrupted countdown. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}



variable {y : ℤ}

def rawEdge (j : Stage p d) (x : ℤ) (u : Time) :=
  anyExposed (Control.read (j.readControl x u))

/-- Every actual transition with a persistent exposure retains a
preexisting Decay. The first reading can precede the supplied mark. -/
theorem mark_sticks (run : MemberRun j.A y a b)
    (edge : ∀ v ∈ Set.Icc a b, rawEdge j y v)
    (after : a+j.s.high ≤ t) (last : t ≤ b) (hot : j.flagged y t = true) :
    j.flagged y b = true := by
  have early : a ≤ t := le_self_add.trans after
  have r := run.during early last le_rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y r.first
  have at' (n : ℕ) (le : n ≤ g.n) : j.flagged y (g.date n) = true := by
    induction n with
    | zero => rwa [g.first]
    | succ n ih =>
      change n < g.n at le
      have v := ih le.le
      by_cases c : j.A.h y (g.date (n+1)) = j.A.h y (g.date n)
      · unfold Stage.flagged; rw [c]; exact v
      obtain ⟨u,e,eq⟩ := PairGrid.active (A:=j.A) g r le c
      have on := g.point (i:=n+1) le
      have au : a ≤ u := le_of_add_le_add_right ((after.trans on.1).trans e.short.le)
      have here := edge u ⟨au,e.before.le.trans on.2.1⟩
      have w := j.physical (atTime j.A.h u) y _ e.called
      have old := run.active ⟨au,e.before.le.trans on.2.1⟩
      have alive := r.active ⟨on.1,on.2.1⟩
      have e' : (j.readControl y u).center.2.decaying = true := by
        change j.flagged y u = true
        unfold Stage.flagged
        rw [eq]
        exact v
      have b' := congrArg (fun z => z.2.1) (w.service old alive)
      rw [← Control.service_eq] at b'
      change (Control.controlStep (j.readControl y u)).2.1 = j.flagged y (g.date (n+1)) at b'
      rw [← b']
      have cc : (Control.read (j.readControl y u)).center.decaying = true := e'
      unfold rawEdge at here
      simp only [Control.controlStep,Control.service,
        show Gap15.slowMark (Control.read (j.readControl y u)) (j.readControl y u).center.2.markWait from .inl here,ite_true,cc,Bool.true_or]
  simpa only [g.last] using at' _ le_rfl

/-- If the disputed edge still exists 266 high dwells later,
its member cannot already be decaying. -/
theorem paid_tip (run : MemberRun j.A y a b)
    (edge : ∀ v ∈ Set.Icc a b, rawEdge j y v)
    (after : a+j.s.high ≤ t) (last : t+266*j.s.high ≤ b) :
    j.flagged y t = false := by
  by_contra! h
  have hot := Bool.eq_true_of_not_eq_false h
  have early : a ≤ t := le_self_add.trans after
  have late : t ≤ b := le_self_add.trans last
  have r := (run.during early late le_rfl).run
  let cost := fun z => if (j.cell z).2.kind.live then Fourteen.left (j.cell z).2.death else 0
  have die : Fourteen.acts j.M j.A.h y t b cost := by
    intro w z tw wb act
    have m : (j.readControl y w).center.2.kind = .member := run.live w ⟨early.trans tw,wb⟩
    have n : (j.readControl y w).center.2.kind.live := by simp [m,Kind.live]
    have flag := mark_sticks (run.during le_rfl (early.trans tw) wb)
      (fun _ g => edge _ ⟨g.1,g.2.trans wb⟩) after tw hot
    have f := j.physical (atTime j.A.h w) y z act
    by_cases p : (j.cell z).2.kind.live
    · right
      have drop := f.charges m p (edge _ ⟨early.trans tw,wb⟩) flag
      simp only [cost,p,ite_true]
      change Fourteen.left (j.cell z).2.death <
        (if (j.readControl y w).center.2.kind.live then Fourteen.left (j.readControl y w).center.2.death else 0)
      rw [ite_eq_left n,Fourteen.drops _ (by decide : 0 < p₁) drop]
      omega
    exact Or.inl (ite_eq_right p)
  have z := Fourteen.ready r (N:=2*p₁+1) (work:=cost) (fun u => by
    unfold cost
    split
    · exact (Fourteen.range _ (by decide : 0 < p₁)).2
    exact Nat.zero_le _) die (by rw [show 2*p₁+1=265 by decide, tau]; norm_num; exact last)
  have m : (j.cell (j.A.h y b)).2.kind.live := run.active ⟨early.trans late,le_rfl⟩
  unfold cost at z
  rw [ite_eq_left m] at z
  exact Nat.ne_of_gt (Fourteen.range _ (by decide : 0 < p₁)).1 z

end
end Gacs.Paper.Frontier.Stage.Chain

