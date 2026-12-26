module

public import Gacs.Paper.S17.GateHeat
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

/-! §17.2. One clock per site suffices. Use the actual consecutive-read
rule for credit and the observed-dwell bound rather than synchronous ticks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}



namespace Duel
variable (q : Duel j x k a b)
include q

variable {v : j.L.S → Control.Gate.Timer}

omit q in
/-- A uniform upper bound for every rank, through the rear of
the last intended correcting site. -/
theorem short_arms (h : n ≤ 20) :
    rankAt j a n + 129*j.s.high ≤ a+2772*j.s.high := by
  have w : (n:Time) ≤ 20 := by exact_mod_cast h
  change a+(↑(20:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+
    (n+1:Time)*(2*j.s.high)+129*j.s.high ≤ _
  calc
    _ ≤ a+(↑(20:ℕ):Time)*((↑(128+1:ℕ)+1:Time)*j.s.high)+
      ((20:Time)+1)*(2*j.s.high)+129*j.s.high := by gcongr
    _ = a+2771*j.s.high := by norm_num;ring
    _ ≤ _ := by gcongr; norm_num

/-- Every successful opposite delivery gives an eligible timer that
saturates by the charged date, including an arbitrary first partial call. -/
theorem saturated (r : Bool) (l : n ≤ 20) (flow : followsMeter j v)
    (after : a+2772*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    (v (j.h (pointAt j x k r n) t)).val = Control.Gate.limit := by
  have paid₀ := (short_arms (j:=j) l).trans after
  have early : a ≤ rankAt j a n := le_self_add.trans rank_after
  have end₀ : t ≤ b := le_self_add.trans paid
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have run : MemberRun j.A (pointAt j x k r n) (rankAt j a n) t :=
    (q.life _ on).during early (le_self_add.trans paid₀) end₀
  let debt := fun z => if (j.cell z).2.kind = .member then 128-(v z).val else 0
  have paidStep : Fourteen.acts j.M j.h (pointAt j x k r n) (rankAt j a n) t debt := by
    intro u z l₀ r₀ fz
    have w := q.begins r l flow l₀ ((add_le_add_left r₀ _).trans paid)
    have start : (j.cell (j.h (pointAt j x k r n) u)).2.kind = .member :=
      run.live u ⟨l₀,r₀⟩
    by_cases live : (j.cell z).2.kind = .member
    · have shift := flow _ _ _ fz (run.live u ⟨l₀,r₀⟩) live
        (fun d => (q.view_sides r (by omega : n ≤ 42) ⟨early.trans l₀,r₀.trans end₀⟩ d).1)
      unfold authorizes eye at w
      have e : (v z).val = min 128 ((v (j.h (pointAt j x k r n) u)).val + 1) := by
        rw [shift,Control.Gate.clock,decide_eq_true w]
        rfl
      simp only [debt,start,live,ite_true,e]
      omega
    exact Or.inl (ite_eq_right live)
  have l0 := Fourteen.ready run.run (N:=128) (work:=debt)
    (fun z => by unfold debt;split <;> omega) paidStep (by rw [tau];norm_num;exact paid₀)
  have live : (j.cell (j.A.h (pointAt j x k r n) t)).2.kind = .member :=
    run.live t ⟨run.first,le_rfl⟩
  simp only [debt,live,ite_true] at l0
  change (v (j.A.h (pointAt j x k r n) t)).val = 128
  have cap : (v (j.A.h (pointAt j x k r n) t)).val < 129 :=
    (v _).isLt
  omega

/-- The actuator and the far rear are both charged. This preserves
the exact existing first minimum date. -/
theorem actuator_ready (r : Bool) (l : n < 20) (flow : followsMeter j v)
    (after : a+2772*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.Gate.ready (eye j x k r n t) (slot j v (pointAt j x k r n) t) := by
  have now : a+2772*j.s.high ≤ t := after
  have late : rankAt j a n ≤ t := le_self_add.trans ((short_arms l.le).trans now)
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans now,le_self_add.trans paid⟩
  refine ⟨q.begins r l.le flow late paid,q.saturated r l.le flow now paid,r,
    (q.earlier_sign r l.le late range.2).1.1,?_⟩
  have e := (q.arm r (by omega : n < 44) range).1
  change (v (j.h (Gap15.near j.A (pointAt j x k r n) (!r)) t)).val = _
  rw [e]
  exact q.saturated r l flow now paid

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

