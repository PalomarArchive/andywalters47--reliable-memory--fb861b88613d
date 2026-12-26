module

public import Gacs.Paper.Time19.PressureSameFront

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

theorem flagSource (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (st : stands e c i b) :
    ∃ u ≤ b, stands e c k u ∧ flag e c i b = flag e c k u ∧
      b ≤ u+(drift e.j.s i:Time)*(2*e.j.s.high) := by
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, drift e.j.s i = n →
      ∀ t ≤ b, stands e c i t → ∃ u ≤ t, stands e c k u ∧ flag e c i t = flag e c k u ∧
        t ≤ u+(n:Time)*(2*e.j.s.high) from this _ i rfl b le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j depth t tb live
    by_cases same : j.val = center e.j.s
    · obtain rfl : j = k := Subtype.ext (same.trans mid.symm)
      exact ⟨t,le_rfl,live,rfl,le_self_add⟩
    obtain ⟨z,r,h⟩ := lineage seed g e c t (tb.trans ok.cap) (ok.clear.earlier tb) j live same
    obtain ⟨q,dt,_,price,old,eq,_⟩ := copied seed (tb.trans ok.cap) (ok.clear.earlier tb) live h
      (fun s _ l => ok.paired s (l.trans tb) j z r)
    have step := h.drift live
    obtain ⟨w,early,core,bit,charge⟩ := ih (drift e.j.s z) (by omega) z rfl q
      (dt.le.trans tb) old
    refine ⟨w,early.trans dt.le,core,eq.trans bit,price.le.trans ?_⟩
    exact (add_le_add_left charge _).trans_eq (by rw [←depth,step];push_cast;ring)

theorem flagNow (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (core : stands e c k b) (st : stands e c i b)
    (mature : (stamp (col e.j c k.val b).core.val).start + drift e.j.s i < datedAge e c k b) :
    flag e c i b = flag e c k b := by
  obtain ⟨t,tb,old,eq,gap⟩ := flagSource seed ok mid st
  rw [eq]
  by_contra diff
  obtain ⟨u,ub,pulse,since,_⟩ := tapRead seed ok.cap ok.clear mid tb old diff
  have span := spanMarch seed ok.cap ok.clear old tb (drift e.j.s i)
    (gap.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 25) zero_le) zero_le) _))
  have before : datedAge e c k t ≤ datedAge e c k u :=
    since.elim (agesForward seed (ub.trans ok.cap) (ok.clear.earlier ub) old)
      (fun h => (datedAge.eq h).ge)
  obtain ⟨f,book⟩ := ok.rules
  have back : (Stamp.series e.j.s.plan.R f (datedAge e c k b)).start < datedAge e c k u := by
    rw [←book _ le_rfl k core]
    omega
  have prior := agesForward seed ok.cap ok.clear pulse.1 ub
  obtain ⟨start,_⟩ := Stamp.back prior back
  have young := start.trans_lt back
  rw [←book _ ub k pulse.1] at young
  rw [Pressure.raw young] at young
  exact young.ne (congrArg Fin.val pulse.2.1.symm)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
