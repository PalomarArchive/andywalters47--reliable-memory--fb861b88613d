module

public import Finish.Plain
public import Finish.Opening
public import Gacs.Paper.S17.ReserveClock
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

/-! §17.2 → §20.2. Use the six-Q age reserve for physical recovery. Completed pairs request this service only on a disputed short dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable [Gacs.Paper.Frontier.Shift]
variable (e : j.RecoveryWindow)

/-- In a late window no undamaged site that has been a member since a carries a mark. Nothing is asked with the
stored clock. -/
def unspread (a : Time) : Prop :=
  ∀ k < j.s.Q, ¬e.scar k → ∀ w ∈ Set.Icc a e.v, MemberRun j.A (Nineteen.place j.s e.y k) a w →
    serene (j.occupant (Nineteen.place j.s e.y k) w)

theorem unspread_still (h : Gacs.Paper.Frontier.Shift.back = 0) (a : Time) : e.unspread a :=
  fun _ _ _ _ _ _ => .inl h

/-- The protected pitch is at least six Q below the cut up
through the entire requested recovery window. -/
structure Urgent (i : ℕ) (v a b : Time) : Prop extends e.Incident i v a b where
  safeAge : ∀ w ∈ Set.Icc e.u (v+60000000*j.s.high), j.beforeEndOn e.y i w
  deep : Gacs.Paper.Frontier.Shift.back = 0 ∨
    ∀ w ∈ Set.Icc a (v+60000000*j.s.high), 2*j.s.Q ≤ (stateRow j.r j.h e.y w i).age.on
  quiet : e.unspread a
  window : Gacs.Paper.Frontier.Shift.back = 0 ∨ Gacs.Paper.Frontier.Shift.late j.s

/-- Sites held from the landing on frame the strike. -/
theorem Urgent.framed {e : j.RecoveryWindow} {i : ℕ} {v a b r T : Time} (q : e.Urgent i v a b) (R : Rims j.s)
    (clear : ∀ k < j.s.Q, k < R.L ∨ R.R ≤ k → ¬e.scar k)
    (held : ∀ k < j.s.Q, k < R.L ∨ R.R ≤ k → ∀ w ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y k) w)
    (rT : r ≤ T) : e.framed v r :=
  ⟨R,clear,a,q.land.dates,fun k on o w h => held k on o w ⟨h.1,h.2.trans rT⟩⟩

/-- Local physical obligation for a guarded capture. The ordinary
row is needed on just one open-right pair of lower dwells. -/
def recovery := ∀ {i v a b}, e.Urgent i v a b → e.lit v

end RecoveryWindow

namespace Closed
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
variable (e : j.Closed)

/-- A first approach to the terminal region pays the simulated
lower period in full. If that does not happen, the historical
switch lemma forces such an approach anyway. -/
theorem paid_duration (room : 400000000 ≤ j.s.plan.R) (safe : handover j.r j.h)
    (repair : e.window.recovery) : e.u+j.s.next.low ≤ e.v := by
  by_contra! short
  have grid := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h grid j.ground.regular safe
  have first := captured_first grid visible e.centered.1 e.centered.2
  obtain ⟨z,eq⟩ := e.window.window_start (e.window.opening_of_capture first)
  obtain ⟨k,site,shield⟩ := e.window.select_patch room eq.ge
  have paid {u : Time} (h : u ∈ Set.Icc e.u e.v)
      (ready : ∀ w ∈ Set.Ico e.u u, j.beforeEndOn e.y k w) : e.window.costed k u := by
    apply e.window.costed_incident (Gap15.affordable room) _ site (e.window.opening_of_capture first) eq shield h
      (fun w g => (ready w g).below)
    intro w r s l g
    exact repair ⟨g,fun t date => ready t ⟨date.1,date.2.trans_lt l⟩,.inl rfl,e.window.unspread_still rfl _,.inl rfl⟩
  have late : ∃ w ∈ Set.Icc e.u e.v, ¬j.beforeEndOn e.y k w := by
    by_contra! allEarly
    have complete (u : Time) (h : u ∈ Set.Icc e.u e.v) :=
      paid h (fun w d => allEarly w ⟨d.1,d.2.le.trans h.2⟩)
    obtain ⟨w,date,cut⟩ := e.forced_late site safe (fun u h _ => complete u h)
    exact cut (allEarly w date).below
  refine short.not_ge (paid_threshold (i:=k) (site.space.smaller (by decide))
    (shield.sub (by decide) (le_self_add.trans eq.le) le_rfl)
    (site.young first.2.1.now.1 first.2.1.now.2) ?_ late)
  intro w h b
  have q := paid h b
  exact ⟨q.1.plain,q.2.1⟩

end Closed
end Stage

end
end Gacs.Paper.Frontier
