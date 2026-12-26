module

public import Gacs.Paper.Time19.PressureRecentOffer

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem Counting.sameGate (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c t)
    (early : u ≤ t) (st : stands e c i u) (small : datedAge e c i t ≤ datedAge e c k u) :
    beforeSize (col e.j c i.val t) := by
  obtain ⟨f,book⟩ := ok.rules
  have old := ok.before early
  have hi := (h.range seed old st).2
  have latest := ok.clear.stay seed ok.cap st early le_rfl
  have span := h.read.mature seed old
  have after := agesForward seed ok.cap ok.clear st early
  have start : (Stamp.series e.j.s.plan.R f (datedAge e c k u)).start < datedAge e c i t := by
    rw [←book _ early k h.read.1,h.read.raw seed old]
    change (col e.j c k.val u).core.val.stageStart.val < _
    omega
  obtain ⟨a,d⟩ := Stamp.back small start
  have sharp := a.trans_lt start
  rw [←book _ le_rfl i latest] at sharp
  rw [←book _ le_rfl i latest,←book _ early k h.read.1,Pressure.raw sharp,h.read.raw seed old] at a d
  have first : (col e.j c i.val t).core.val.stageStart = (col e.j c k.val u).core.val.stageStart :=
    Fin.ext a
  have last : (col e.j c i.val t).core.val.stageEnd = (col e.j c k.val u).core.val.stageEnd :=
    Fin.ext d
  refine ⟨latest.on,?_⟩
  rw [threshold,first,last]
  exact (Nat.add_le_add_right small _).trans_lt h.read.before.2

theorem backSpan.price (s : Level) (m : ℕ) : 2*s.high + 2*s.high ≤ backSpan s m := by
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:Time) ≤ 4) le_add_self) zero_le

theorem noNewBid (seed : Seeded) (ok : Ordered e c b) (h : Counting e c k u)
    (ub : u ≤ b) (qb : q ≤ b) (st : stands e c i q)
    (price : u ≤ q+2*e.j.s.high) (small : datedAge e c i q ≤ datedAge e c k u)
    (old : u ≤ q → stands e c i u) : (col e.j c i.val q).sprout.wish r ≠ .germ := by
  have prior : beforeSize (col e.j c i.val q) := by
    rcases le_total u q with early|prior
    · exact h.sameGate seed (ok.before qb) early (old early) small
    have active := ok.clear.stay seed ok.cap st prior ub
    have width := le_self_add.trans (backSpan.price e.j.s (radius e c k u))
    exact (calmAt_proof seed g e c u (ok.before ub) k h i active q prior
      (price.trans (add_le_add_right width _))).2.1
  intro yes
  exact prior.2.not_ge (wishPast seed (nearGuard (ok.clear i q qb st).1) (qb.trans ok.cap) st.on yes)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
