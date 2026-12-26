module

public import Gacs.Paper.S17.Relight.GrantDanger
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

/-! §17.2. Prevent age zero from wrapping backwards at an open
member pair. This uses measured clocks on the outward port and
the current 14.23 sign test, even when that port is not a sibling. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k m : ℕ}
  {a t : Time}

def earlyPorts {s : Level} (i : Ten.Input (Control.S s)) :=
  ∀ r, ¬endCell r (Control.cells i).center.toHead →
    2*((Control.cells i).side r).age.val < s.U

theorem represents_own {s : Level} (z : Cell s) : represents z z.age.val := by
  unfold represents
  exact Int.cast_natCast _

/-- Among the two matched endpoints tested by Heal-sync, the
outward one has strictly positive lifted height above age zero. -/
theorem rising_only {s : Level} {i : Ten.Input (Control.S s)}
    (ports : earlyPorts i) (start : (Control.cells i).center.age.val = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,m,h⟩ := outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have young := ports r m
  have offset' := delta_lift (represents_own (Control.cells i).center)
    (represents_own ((Control.cells i).side r)) (by omega) (by omega)
  rw [jump,offset',signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega

/-- Away from a death call and a terminal write, a member remains
one with at most one extra age. The only additional premise over
the raw local execution is the early-age test on the actual ports. -/
theorem first_half_write {i : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (e : Control.Follows i z) (m : i.center.2.kind = .member)
    (safe : ¬Control.charged i) (early : (Control.cells i).center.age.val < j.s.U-1)
    (young : earlyPorts i) :
    z.kind = .member ∧ z.repair.age.val ≤ (Control.cells i).center.age.val + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  have no : ¬Control.ending i := fun k => early.ne k.1
  have k : z.kind = .member := by
    rw [e.kind,Control.change,ite_eq_right l.1,ite_eq_right l.2,
      Control.living,Control.timerOut,ite_eq_right safe]
    dsimp only
    rw [ite_eq_right no]
    exact m
  refine ⟨k,?_⟩
  rcases ordinary_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset rev.2 rev.1).2
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,_⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        by_cases ready : Control.permitted i
        · rw [ite_eq_left ready,adjusted,rising_only young rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [ite_eq_right ready,(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  exact False.elim (early.ne cut.1)

/-- Every tested interior port really sees the named first-half
member, including at the two positions facing the disputed link. -/
theorem Band.early_ports (z : Band j x k a t) (f : funded j.s)
    (on : m < j.s.Q) (young : frontRow j x (atTime j.h t)) :
    earlyPorts (j.readControl (Nineteen.place j.s x m) t) := by
  intro r open₀
  let y := Nineteen.place j.s x m
  let c := j.readControl y t
  have l := z.owns m on
  have dt : t ∈ Set.Icc a t := ⟨l.first,le_rfl⟩
  have mid : (m:ℤ) ≠ endAddr j.s r := by
    intro eq
    apply open₀
    change index (plate j x t m).toHead = _
    rw [index,z.pos f dt on,Int.emod_eq_of_lt (by omega) (by exact_mod_cast on),eq]
  have peer : ∃ n, n < j.s.Q ∧ Gap15.near j.A y r = Nineteen.place j.s x n := by
    cases r
    · cases m with
      | zero => exact False.elim (mid rfl)
      | succ m => exact ⟨m,Nat.lt_of_succ_lt on,(j.pitch_next x m).2⟩
    change (m:ℤ) ≠ (j.s.Q:ℤ)-1 at mid
    exact ⟨m+1,by omega,(j.pitch_next x m).1⟩
  obtain ⟨n,hn,eq⟩ := peer
  have p₀ := (z.owns n hn).live t dt
  rw [←eq] at p₀
  have port : c.side r = j.cell (j.h (Gap15.near j.A y r) t) :=
    (j.contact_at (l.live _ dt) p₀ (l.tests _ dt)).2
  change 2*(c.side r).2.repair.age.val < _
  rw [port,eq]
  exact (young n hn).2

/-! The same step read on the shifted clock. -/
section shifted
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

def earlyPortsOn {s : Level} (i : Ten.Input (Control.S s)) :=
  ∀ r, ¬endCell r (Control.cells i).center.toHead →
    2*((Control.cells i).side r).age.on < s.U

theorem rising_onlyOn {s : Level} {i : Ten.Input (Control.S s)}
    (ports : earlyPortsOn i) (start : (Control.cells i).center.age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,m,h⟩ := outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have young := ports r m
  have offset' := delta_liftOn (represents_self (Control.cells i).center)
    (represents_self ((Control.cells i).side r)) (by omega) (by omega)
  rw [jump,offset',signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega

/-- The two-dwell induction needs just a surviving member for the clock estimate. -/
theorem clock_limit {i : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (e : Control.Follows i z) (m : i.center.2.kind = .member)
    (k : z.kind = .member) (_early : (Control.cells i).center.age.on < j.s.U-1)
    (young : (Control.cells i).center.age.on = 0 → earlyPortsOn i) :
    z.repair.age.on ≤ (Control.cells i).center.age.on + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  rcases on_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset (x:=z.repair.age.shown) (y:=(Control.cells i).center.age.shown) rev.2 rev.1).2
  rw [shown_offset] at wrong
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,f⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        by_cases ready : Control.permitted i
        · rw [ite_eq_left ready,adjusted,rising_onlyOn (young rev.1) rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [ite_eq_right ready,(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  rw [f] at age
  change z.repair.age = Control.zeroAge j.s at age
  have one := (cut_offset (x:=(Control.cells i).center.age) (y:=Control.zeroAge j.s) cut.1 rfl).1
  rw [age] at wrong
  exact False.elim (by have := one.symm.trans wrong; revert this; decide)

end shifted

end
end Gacs.Paper.Frontier.Stage.Chain
