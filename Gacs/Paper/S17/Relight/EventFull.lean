module

public import Gacs.Paper.S17.Relight.EventGoal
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

/-! §17.2. A full retained row needs only one late meeting per edge. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



variable {r : Rims j.s} {u : Time}

/-- Recover the initial membership of every pitch from the services
performed inside an interval where the set of members never grows. -/
theorem full_slot (f : funded j.s) (fixed :
    Support.Fixed j e.y r (purged j.A u) (j.warmEnd u r))
    (front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r)) :
    e.occupied (purged j.A u) (j.warmEnd u r) := by
  have done := front.placed j.fills j.writesFace (j.protocol f)
    (after_rounds.trans le_self_add) (le_refl (j.warmEnd u r))
  exact fun k h => fixed.run h ⟨fixed.order,le_rfl⟩ (done k h).1

/-- A single mature contact anywhere before the two final dwells
works. The neighboring edges do not need to meet at a commonOn date. -/
theorem occupied.lock {m z : Time} (full : e.occupied m z)
    (f : funded j.s) (on : k+1 < j.s.Q)
    (meet : m+41*j.s.high ≤ u) (earlier : u ≤ t) (stop : t ≤ z)
    (edge : joint j.A e.y u k) : joint j.A e.y t k := by
  have mt : m ≤ t := le_self_add.trans (meet.trans earlier)
  have l := (full k (Nat.lt_of_succ_lt on)).during le_rfl mt stop
  have h := (full _ on).during le_rfl mt stop
  have good : j.contact (Seventeen.baseAt j.A e.y k) true u := by
    unfold contact
    rw [forward_site]
    exact edge
  rw [←forward_site] at h
  have got := Lasting.permanent f l h meet earlier good
  unfold contact at got
  rw [forward_site] at got
  exact got

/-- The interior row is ordinary for the required two dwells as
soon as each of its exposed edges has met once after maturation. -/
theorem ready_row (q : e.Urgent i v a b) (f : funded j.s)
    (shape : e.Lane r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (full : e.occupied (purged j.A u) (j.warmEnd u r))
    (kept : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (joint₀ : ¬e.splitPair r (purged j.A u) (j.observeAt u r)) : e.lit v := by
  apply q.observed_by f (lt_of_lt_of_le (by decide) shape.l) (by have := shape.h;omega) shape.cover later last seen
  intro t date
  have first : purged j.A u ≤ t :=
    le_self_add.trans (after_rounds.trans (le_self_add.trans date.1))
  have placed n (on : n < j.s.Q) :
      (Seventeen.row j.A e.y t n).kind = .member ∧ (Seventeen.row j.A e.y t n).addr.val = (n:ℤ) := by
    have m := (full _ on).live t ⟨first,date.2⟩
    exact ⟨m,kept.aligned n on t first date.2 m⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro n on
    simp [(placed _ on).1,Kind.live]
  · intro n on
    by_cases c : n+1 < r.L ∨ r.R ≤ n
    · have l : a ≤ t := le_self_add.trans (q.land.near.le.trans
        (q.land.drySide.le.trans (le_self_add.trans (later.trans (le_self_add.trans first)))))
      exact q.ridge_joint f shape.cover on c ⟨l,date.2.trans (last.trans q.room.le)⟩
        (fun n c w h => seen n c w ⟨h.1,h.2.trans date.2⟩)
    have opportunity : ∃ w ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r),
        joint j.A e.y w n := by
      by_contra! missing
      exact joint₀ ⟨n,on,by omega,by omega,missing⟩
    obtain ⟨w,⟨date₀,due⟩,actual⟩ := opportunity
    exact full.lock f on date₀ (due.trans date.1) date.2 actual
  intro n on
  rw [Twelve.index,(placed n on).2,Int.emod_eq_of_lt (by omega) (by omega)]
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
