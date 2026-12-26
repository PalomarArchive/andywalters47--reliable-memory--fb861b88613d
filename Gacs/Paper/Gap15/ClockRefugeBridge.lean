module

public import Gacs.Paper.Gap15.ClockRefugeLink

/-! G · §16.4 → §20.2. A low two-dwell restart beyond a short interruption either pays the wait or forces a real late obstruction on the restarted side. A short remainder is paid directly by the left strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {c : Time}

theorem short_width (s : Level) :
    62000000 ≤ (bridgeLimit s:Time) := by
  have q := (stages s).1
  suffices v : 62000000 ≤ bridgeLimit s by exact_mod_cast v
  unfold bridgeLimit
  omega

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem room_of_width (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    400000000 ≤ s.plan.R :=
  (by decide : 400000000 ≤ Lift21.wideEnough).trans room

theorem no_pair {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved)
    (lo : o+j.s.high ≤ a) (hi : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high)
    (warm : a+2*j.s.high ≤ b) (left : e.interval a b m)
    (jump : b ≤ u)
    (clear : u+j.s.high ≤ c) (span : c ≤ b+61000000*j.s.high)
    (both : ∃ t, t ≤ e.v ∧ Doom.pricedEnd j e.y t e.v ∧ e.interval c t n ∧
      (t = e.v ∨ (c + (lead j.s:Time)*j.s.high ≤ t ∧ ¬j.belowAt e.y n t))) : False := by
  obtain ⟨t,tv,last,right,stop⟩ := both
  have bc := jump.trans (le_self_add.trans clear)
  have cap : b+62000000*j.s.high ≤ b+(bridgeLimit j.s:Time)*j.s.high :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (short_width j.s) zero_le)
  have hi' := (margin_price j.s span).trans cap
  have late : EarlyStrip.margin j c ≤ t := by
    rcases stop with h|h
    · subst t
      exact le_of_not_gt (fun short => unpaid.2.1 ⟨a,b,m,hi,short.le.trans hi',left⟩)
    refine le_trans ?_ h.1
    unfold EarlyStrip.margin
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ zero_le
    unfold lead
    push_cast
    exact le_trans (by norm_num : (2820:Time) ≤ 2822) le_self_add
  have compare := e.protected_comparison band f (room_of_width j.s room)
    lo warm left right bc span late tv
  exact unpaid.2.2 ⟨a,b,c,t,m,n,hi,last.limit,left,right,bc,
    le_self_add.trans hi',late,compare⟩


theorem bridge_obstruction (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved)
    (lo : e.u+j.s.high ≤ a) (hi : a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high)
    (warm : a+2*j.s.high ≤ b) (left : e.interval a b m)
    (jump : b ≤ u) (dry : j.clearBand e.y u e.v)
    (clear : u+j.s.high ≤ c) (span : c ≤ b+61000000*j.s.high)
    (w : e.twoWarm c e.v n) : e.lateObstruction c e.v n := by
  have start := ((le_self_add.trans lo).trans (le_self_add.trans warm)).trans jump
  exact (e.warm_piece f room dry start le_rfl clear w).resolve_left
    (e.no_pair e.band f room unpaid lo hi warm left jump clear span)


end Stage.Pending

end
end Gacs.Paper.Frontier
