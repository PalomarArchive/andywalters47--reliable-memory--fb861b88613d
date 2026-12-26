module

public import Gacs.Paper.Frontier.DuetContinuityGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

/-- The grant following a disruption reads the next site after
its own disruption. Every such step uses one unit of the real
healing register and there is no time to clear the debit. -/
theorem Line.force (m : Line (g:=g) j o x D a t p q τ) {n : ℕ}
    (cap : i+n ≤ 43) (start : τ i ≤ v) (stop : v ≤ t)
    (span : v ≤ p+11000000000*j.s.high)
    (cost : loadAt j.fields ⟨(ray j.s x D).place i,v⟩ ≤ n)
    (yes : belonging j.A o ((ray j.s x D).place i) v) : False := by
  have fund := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have law := j.protocol fund
  induction n generalizing i v with
  | _ =>
    have cnt : i ≤ 43 := by omega
    have small : i ≤ 120 := by omega
    have col := ((m.scan i small).1.short stop)
    have broken : ¬Seventeen.Locus.Column.unbroken j.A ((ray j.s x D).place i) a v := by
      intro h
      exact m.disturbed i cnt (fun l b => h l ⟨b.1,b.2.trans start⟩)
    have lim : v ≤ a+attribSpan j.s :=
      (stop.trans m.span).trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _)
    obtain ⟨u,b,k,grant⟩ := col.broken law.table j.orders (within_J lim) (by
      have prior := law.table.budget.cover
      unfold lossJ at prior
      omega) yes broken
    have next := grant.parent law.table col
    have dir : k = D := by
      have z := (grant.grant.issued (grant.kept b ⟨le_rfl,grant.latest⟩).2 law.heal).2.2.1
      have d := z.2.2.1
      change directionOK k (j.fields.repair _).toActor.toCell at d
      rw [j.fields.actor] at d
      exact m.direct.side small col.width next d
    subst k
    have after : τ i < u := by
      by_contra! h
      rcases lt_or_ge (τ i) b with l|l
      · exact (m.atSource i cnt).1 (grant.idle law ⟨h,l⟩)
      exact (m.atSource i cnt).2 (grant.kept _ ⟨l,start⟩).2
    have first := (m.allDates i cnt).1.trans_lt (after.trans grant.prior)
    have bound := span.trans_lt (add_lt_add first (beforeRelease j.s))
    have paid := (grant.price col law j.clearClock).resolve_right bound.not_ge
    have back : Gap15.near j.A ((ray j.s x D).place i) D = (ray j.s x D).place (i+1) := by
      unfold Gap15.near
      rw [col.width]
      cases D <;> simp [Locus.ray,Ten.shift,sign] <;> ring
    rw [back] at paid next
    first
    | omega
    | rename_i n ih
      have go : τ (i+1) ≤ u :=
        le_of_not_gt fun early => m.through i (by omega) u ⟨after,early.le⟩ next.2
      have uv := grant.prior.le.trans grant.latest
      exact ih (i:=i+1) (by omega) go (uv.trans stop) (uv.trans span) (by omega) next

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

