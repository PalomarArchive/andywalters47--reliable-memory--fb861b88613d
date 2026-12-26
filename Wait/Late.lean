module

public import Wait.Everywhere

/-! CLAUDE_1, 22 December 2026. §16.4 → §20.2. A strike near the cut. The run
before it and the run after it are already a paid pair unless the later row
belongs to a new period, votes apart, or never opens. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)
variable {w t b u v a : Time} {k : ℕ}

/-- The later row really started over: it is far younger than the row
before the strike, and it is no longer young at the end. -/
def startedOver (t a s : Time) (k : ℕ) :=
  (stateRow j.r j.h e.y (EarlyStrip.margin j a) k).age.val + bridgeLimit j.s <
      (stateRow j.r j.h e.y t (j.s.Q/2)).age.val ∧
    bridgeLimit j.s < (stateRow j.r j.h e.y s k).age.val

/-- What a late strike can still leave. -/
def lateRest (t u : Time) :=
  e.dim (max u e.u) ∨ ∃ a k, max u e.u + j.s.high ≤ a ∧ a ≤ windowEnd j.s (max u e.u) ∧
    e.twoWarm a e.v k ∧ ((∃ s, e.splitVote a s k) ∨
      (e.u ≤ u ∧ ∃ s, s ≤ e.v ∧ Doom.pricedEnd j e.y s e.v ∧ e.interval a s k ∧
        a+(1344*j.s.Q:Time)*j.s.high ≤ s ∧ e.startedOver t a s k))

theorem NearCut.close_date {e : j.Pending} (n : e.NearCut w t b u) :
    u ≤ t+((2000000000000*j.s.Q+1000000000008+1+2*j.s.Q+36:ℕ):Time)*j.s.high := by
  have eq : (Nineteen.lookback j.s:Time) = (2*j.s.Q:Time)*j.s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  have hb : b ≤ splitEnd j.s t + j.s.high + (2*j.s.Q:Time)*j.s.high := by
    rcases n.prefixRow.2.2.1 with h|⟨_,h⟩
    · exact h.trans (le_self_add.trans le_self_add)
    · have := h.le
      unfold Doom.horizon Doom.expiry at this
      rwa [eq] at this
  refine (n.close.trans (add_le_add_left hb _)).trans (le_of_eq ?_)
  unfold splitEnd splitSpan
  push_cast
  ring

theorem width_large (room : Lift21.wideEnough ≤ j.s.plan.R) : 1000000000000 ≤ j.s.Q :=
  (by norm_num : 1000000000000 ≤ 160000000000000000).trans
    (Stage.WindowCost.wide_row j.s (room_of_width j.s room))

theorem NearCut.window (room : Lift21.wideEnough ≤ j.s.plan.R) {e : j.Pending}
    (n : e.NearCut w t b u) : windowEnd j.s u + ((2820+1344*j.s.Q:ℕ):Time)*j.s.high ≤
      t+(bridgeLimit j.s:Time)*j.s.high := by
  have q := width_large (j:=j) room
  unfold windowEnd
  refine (add_le_add_left (add_le_add_left n.close_date _) _).trans ?_
  rw [add_assoc,add_assoc,←add_mul,←add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  suffices 2000000000000*j.s.Q+1000000000008+1+2*j.s.Q+36+(3000000000000*j.s.Q+(2820+1344*j.s.Q)) ≤ bridgeLimit j.s by
    exact_mod_cast this
  unfold bridgeLimit
  omega

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem late_rest (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (n : e.NearCut w t b u) : e.lateRest t u := by
  have budget := paid_area (a:=e.u) (u:=e.u) j.s room (le_self_add.trans le_self_add)
  have wt : w ≤ t := n.prefixRow.2.1.1
  have tu : t ≤ u := n.prefixRow.1.trans n.jump
  have end' : windowEnd j.s (max u e.u) ≤ e.v := by
    rcases max_choice u e.u with h|h
    · rw [h]; exact (le_self_add.trans (n.window room)).trans n.time.le
    · rw [h]; exact budget.1.trans (budget.2.trans debt.1.1.le)
  have dry : j.clearBand e.y (max u e.u) e.v :=
    fun z m x l r => n.tail z m x ((le_max_left u e.u).trans_lt l) r
  by_cases regular : e.opens (max u e.u) (windowEnd j.s (max u e.u))
  swap
  · exact .inl (e.dim_of_missing (room_of_width j.s room) (le_max_right _ _) end'
      (fun z m x l r => dry z m x l (r.trans (add_le_add_left end' _))) regular)
  obtain ⟨a,k,lo,hi,seed⟩ := opens.extend e regular end'
  refine .inr ⟨a,k,lo,hi,seed,?_⟩
  have ua : u ≤ a := (le_max_left _ _).trans (le_self_add.trans lo)
  rcases d.second f room (wt.trans (tu.trans ua)) lo dry seed with ⟨s,sv,paid,run,stop⟩|h
  swap
  · exact .inl h
  right
  have ahead : e.u < u := by
    by_contra! back
    rw [max_eq_right back] at hi
    exact debt.2.1 ⟨a,s,k,hi.trans budget.1,paid.limit,run⟩
  rw [max_eq_left ahead.le] at hi
  have gap : a+(1344*j.s.Q:Time)*j.s.high ≤ s := by
    rcases stop with h|h
    · subst s
      refine le_trans ?_ ((add_le_add_left hi _).trans ((n.window room).trans n.time.le))
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ zero_le
      push_cast
      exact le_add_self
    refine le_trans ?_ h.1
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ zero_le
    unfold lead
    push_cast
    exact le_add_self
  refine ⟨ahead.le,s,sv,paid,run,gap,?_⟩
  have span := hi.trans (le_self_add.trans (n.window room))
  have start : seedAt j.s w ≤ e.u+(bridgeLimit j.s:Time)*j.s.high :=
    le_self_add.trans ((seed_date cost).le.trans (le_self_add.trans early))
  have late : EarlyStrip.margin j a ≤ s := by
    rcases stop with h|h
    · subst s
      refine le_trans ?_ ((add_le_add_left hi _).trans ((n.window room).trans n.time.le))
      unfold EarlyStrip.margin
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ zero_le
      push_cast
      exact le_self_add
    refine le_trans ?_ h.1
    unfold EarlyStrip.margin
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ zero_le
    unfold lead
    push_cast
    exact le_trans (by norm_num : (2820:Time) ≤ 2822) le_self_add
  by_contra no
  apply debt.2.2
  refine ⟨seedAt j.s w,t,a,s,j.s.Q/2,k,start,paid.limit,n.prefixRow.2.1.2,run,
    tu.trans ua,span,late,?_⟩
  unfold startedOver at no
  unfold adjacentPeriods
  by_contra! both
  exact no both

end Record
end Stage.Pending
end
end Gacs.Paper.Frontier

#print axioms Gacs.Paper.Frontier.Stage.Pending.Record.late_rest
