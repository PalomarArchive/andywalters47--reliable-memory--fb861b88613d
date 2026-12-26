module

public import Gacs.Paper.Gap15.ClockGuardLoss
public import Gacs.Paper.S17.ReserveClock

/-! G · §16.4 → §20.2. Retain a central band one hundred million pitches each way at the same six-width threshold as §17.2. The cut is excluded even if every permitted change advanced the clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


def serviceBand (b : Time) (i : ℕ) :=
    ∀ w ∈ Set.Icc b (b+62000000*j.s.high),
      j.Strip e.y i 100000000 w ∧ j.beforeEnd e.y i w

theorem retained_width (s : Level) :
    62000000*s.high ≤ (↑(900000000:ℕ):Time)*(s.low/4) := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
    NNReal.coe_natCast] at ratio ⊢
  norm_num
  linarith only [ratio,NNReal.coe_nonneg s.low]

theorem protected_service {o : Time} (band : j.protectedBand e.y e.a o e.v)
    (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (lo : o+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b)
    (left : e.interval a b m) (young : e.reserveAt b m)
    (end' : b+62000000*j.s.high ≤ e.v) :
    ∃ i, Core j.s i ∧ e.serviceBand b i := by
  obtain ⟨i,core,clean⟩ := e.refuge band room
  have first := e.body f left
  have old := first.rows b ⟨le_self_add.trans warm,le_rfl⟩
  have mi := Nat.lt_of_succ_lt first.inside.2
  have ii := Nat.lt_of_succ_lt core.inner.2
  have gap := pitch_distance (s:=j.s) (n:=j.s.Q) old.2.1 mi i ii
    (by omega) (by omega)
  have band := clean.sub le_rfl lo end'
  have shield := reserve_cone (m:=100000000) (n:=900000000) f core.space warm
    (first.reserve_seed core left.2.1) band le_self_add
    (add_le_add le_rfl (retained_width j.s))
  refine ⟨i,core,?_⟩
  intro w h
  have gain := first.forward_drift core warm h.2 h.1 (band.sub le_rfl le_rfl h.2)
  refine ⟨(shield w ⟨(le_self_add.trans warm).trans h.1,h.2⟩).1,?_⟩
  have sz := core.size
  unfold reserveAt at young
  unfold beforeEnd
  omega


end Stage.Pending

end
end Gacs.Paper.Frontier
