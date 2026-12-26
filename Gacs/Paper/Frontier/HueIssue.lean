module

public import Gacs.Paper.Frontier.HuePrice
public import Gacs.Paper.Uniform.LiveResumeRange

/-! §§14.16, 20.2. A body with a complete young row pays for almost a whole work period before any of its cells is old enough
to send a growth arm. No color, capture or later survival of the body is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage.RimStrip
variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a b u : Time} {i k : ℕ}

theorem issue_price (strip : j.RimStrip o a b i) (start : a+2*j.s.high = u) (order : u ≤ b)
    (young : lowRow j.r j.h o u) (on : k < j.s.Q)
    (old : Gap15.growAt j.s < (j.A.F (j.h (Nineteen.place j.s o k) b)).age.val) :
    u + ((132*(Gap15.growAt j.s-4*j.s.Q)-154 : ℕ):Time)*j.s.low ≤ b := by
  let y := Nineteen.place j.s o k
  let t := a+2820*j.s.high
  have big : 10000 ≤ j.s.Q := by
    have := reach_modulus j.s
    omega
  have au : a ≤ u := le_self_add.trans start.le
  have warm : a+j.s.high ≤ u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have ut : u ≤ t := start.ge.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2820) zero_le))
  have run : MemberRun j.A y u b :=
    ⟨j.ground,order,fun v h => ((strip.rows v ⟨au.trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => strip.safe _ on _ ⟨au.trans h.1,h.2⟩⟩
  have init : (j.A.F (j.h y u)).age.val ≤ 3*j.s.Q :=
    _root_.Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled.allLow (strip.rows u ⟨au,order⟩).2.1 young k on
  have drift (v : Time) (uv : u ≤ v) (vt : v ≤ t) (vb : v ≤ b) :
      (j.A.F (j.h y v)).age.val < 4*j.s.Q := by
    have h := j.body_drift (n:=2820) (run.during le_rfl uv vb)
      (by simpa only [t,Nat.cast_ofNat] using vt.trans (add_le_add_left au (2820*j.s.high)))
      (fun _ pos => (strip.before_cut on (warm.trans pos.1) (pos.2.trans vb)).2)
    omega
  rcases le_total b t with early|late
  · have none : 132*(Gap15.growAt j.s-4*j.s.Q)-154 = 0 := by
      have := drift b order early le_rfl
      change _ < (j.A.F (j.h y b)).age.val at old
      omega
    rw [none,Nat.cast_zero,zero_mul,add_zero]
    exact order
  have paid := strip.price on le_rfl late le_rfl
  refine (add_le_add ut (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le)).trans paid
  have := drift t ut le_rfl late
  change _ < (j.A.F (j.h y b)).age.val at old
  change _ ≤ 132*((j.A.F (j.h y b)).age.val-(j.A.F (j.h y t)).age.val)-154
  omega

#print axioms issue_price
end Stage.RimStrip
end
end Gacs.Paper.Frontier
