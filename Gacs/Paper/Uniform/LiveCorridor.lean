module

public import Gacs.Paper.Uniform.LiveArgument

/-! I → 19.5. Backtrace the short Arg handoff in one
decoding round. The left supplier's last switch may have
run as early as two ages before this reader, or as late
as one age after. The longer the causal chain, the more
of the interior of the assigned slot is used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Geometry
open Nine Template
noncomputable section
variable (g : Geometry) (k : ℕ)

def hops := g.base + k - k%g.word

theorem source : g.base + k - g.hops k = k%g.word := by
  have h := Nat.mod_le k g.word
  unfold hops; omega

theorem distance (h : k < 3*g.word) : g.hops k < g.reach := by
  unfold hops reach; omega

theorem earlier {i : ℕ} (h : i < g.hops k) : g.base + k - i ≠ k%g.word := by
  unfold hops at h; omega

structure Path (g : Geometry) (k : ℕ) (t : ℕ → ℕ) : Prop where
  right : k < 3*g.word
  atEnd : t 0 = g.middle k
  gap : ∀ i, i < g.hops k → t i ≤ t (i+1) + 2 ∧ t (i+1) ≤ t i + 1

namespace Path
variable {g k} {t : ℕ → ℕ} (p : Path g k t)
include p

theorem drift (i : ℕ) (h : i ≤ g.hops k) :
    g.middle k ≤ t i + 2*i ∧ t i ≤ g.middle k + i := by
  induction i with
  | zero => rw [p.atEnd]; omega
  | succ i ih =>
    have := p.gap i h
    specialize ih (by omega)
    omega

theorem epoch (i : ℕ) (h : i ≤ g.hops k) : t i / g.slot = k := by
  obtain ⟨l,r⟩ := p.drift i h
  have a := g.distance k p.right
  have v : 0 < g.slot := by unfold slot; omega
  have low : k*g.slot ≤ t i := by
    unfold middle at l
    omega
  have high : t i < (k+1)*g.slot := by
    unfold middle at r
    rw [Nat.succ_mul]
    unfold slot at *
    omega
  have u := (Nat.div_lt_iff_lt_mul v).2 high
  have d := (Nat.le_div_iff_mul_le v).2 low
  omega

end Path

end
end Gacs.Paper.Uniform.Live.Desk.Geometry
