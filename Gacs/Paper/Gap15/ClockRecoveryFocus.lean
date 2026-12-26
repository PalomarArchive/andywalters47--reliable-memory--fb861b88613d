module

public import Gacs.Paper.Gap15.ClockRecoveryReport

/-! G · §17.2 → §20.2. In the ongoing clock leave no bare high-age exception. Require the physical split to trace either to actual contrary program panels or to an actual late interruption with a replacement, direct hit or transfer at the split itself. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



def disputed (w b a t : Time) :=
  e.panelDispute (seedAt j.s w) t ∨
    w < b ∧ j.s.process ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.val + j.s.Q ∧
    ∃ i, i+1 < j.s.Q ∧
      (stateRow j.r j.h e.y t i).doomed ≠ (stateRow j.r j.h e.y t (i+1)).doomed ∧
      (e.diverted w b a t i ∨ e.diverted w b a t (i+1))

inductive Focus (w : Time) : Prop
  | first (t : Time) (cut : e.dissentAt w t e.v) (dispute : e.panelDispute (seedAt j.s w) t)
  | divide (b u a t : Time) (k : ℕ) (jump : b ≤ u) (close : u ≤ b+36*j.s.high)
      (dry : j.clearBand e.y u e.v) (how : b = w ∨ e.After w b u)
      (late : u+j.s.high ≤ a) (core : Core j.s k) (run : e.Restart w b a t k)
      (whereFrom : e.evidence w b a t) (branch : e.disputed w b a t)
  | terminal (t b u : Time) (danger : e.NearCut w t b u)

theorem focus (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (d : e.Record e.v w v) (start : 3*j.s.high ≤ w)
    (pre : e.Obstacle w) : e.Focus w := by
  cases pre with
  | first t cut source => exact .first t cut source
  | terminal t b u late => exact .terminal t b u late
  | divide b u before jump close dry how after =>
    obtain ⟨a,k,hi,low,core,base,t,split,source⟩ := after
    have r : e.Restart w b a t k :=
      ⟨how.imp_right (·.run),before,jump.trans (le_self_add.trans hi),low,base,split⟩
    have young : j.belowAt e.y (j.s.Q/2) b := by
      rcases how with eq|old
      · subst b
        have middle : Core j.s (j.s.Q/2) := ⟨core.size,le_self_add,le_self_add⟩
        obtain ⟨members,cold⟩ := d.settled_before start w
          ⟨le_self_add.trans (seed_date start).le,le_rfl⟩
        exact middle.early members cold
      have paid := old.young
      unfold reserveAt at paid
      unfold belowAt
      omega
    have reports := r.report d f room debt start young
    refine .divide b u a t k jump close dry how hi core r reports ?_
    rcases source with ⟨i,on,age⟩|panels
    · obtain ⟨past,risk⟩ := r.price f (room_of_width j.s room)
        (d.settled_before start) start (d.guard room debt) on age
      exact (reports.explains split.2.2.2.2).imp_right fun why => ⟨past,risk,why⟩
    exact Or.inl fun _ law => (panels _ law).widen ((r.order start).1.trans r.back)

end Stage.Pending

end
end Gacs.Paper.Frontier
