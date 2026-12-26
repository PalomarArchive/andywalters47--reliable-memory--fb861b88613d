module

public import Cont.Turned17
public import Cont.Turned12

/-! **The conversion and the fresh row without the hypotheses `Hush.plain`, `Row`, `Low`.** `Clean.turned4` and
`Clean.fresh_row2` are `Clean.turned3` and `Clean.fresh_row` from: the candidate rule `Order`, `Cold`, `Calm`, a full linked
arm of one color with all retire bits false on the first stretch, `wide` and `span`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z l : ℤ} {a N n q e : ℕ} {D : Bool}

/-- **A full linked arm in which a first cell converts becomes a row of claims.** -/
theorem Clean.turned4 (C : Clean j z a N) (O : Order j z a N D) (Cd : Cold j z a N D) (Cm : Calm j z a N D)
    (Wv : Wave j z a N D)
    {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (l0 : 0 ≤ l) (lQ : l < j.s.Q) (c : claim j z l (date a n)) :
    ∀ m, n+533*(j.s.Q*highN j.s) ≤ m → m ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a m) := by
  obtain ⟨R,Lw,Qt⟩ := C.row_plain O Cd Cm Wv sH fill link eS hue bits wide span N le_rfl
  have filled (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (q : ℕ) (qN : q ≤ N) : mixedAt j z D k (date a q) := by
    obtain ⟨i,iQ,rfl⟩ := spot_onto (j := j) k0 kQ D
    exact ((C.layered R Cd Qt Lw sH fill link q qN).1 i iQ).elim (fun x => .inl x.2.2) (fun x => .inr x.2.2)
  intro m nm mN k k0 kQ
  refine C.stays R Cd Qt Lw sH fill link k0 kQ nm mN ?_
  exact C.wave (by omega) (fun k k0 kQ => filled k k0 kQ n (by omega)) l0 lQ c
    (fun k k0 kQ i _ y => (filled k k0 kQ i (by omega)).elim (fun x => x.live) (fun x => x.live)) k k0 kQ

/-- **The new row is fresh** from its last conversion (arm cell at position i₀ at date q, all claims at q+1) for
2 * 10^12 upper dwells. -/
theorem Clean.fresh_row2 (C : Clean j z a N) (O : Order j z a N D) (Cd : Cold j z a N D) (Cm : Calm j z a N D)
    (Wv : Wave j z a N D)
    {s i₀ : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (sq : s ≤ q) (x : tArm j z a N D i₀ q) (all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (q+1)))
    (qn : q+1 ≤ n) (near : n ≤ q+1+2000000000000*highN j.s) (nN : n ≤ N) : fresh j z a n := by
  obtain ⟨R,Lw,Qt⟩ := C.row_plain O Cd Cm Wv sH fill link eS hue bits wide span N le_rfl
  exact C.fresh_row R Cd Qt Lw sH fill link wide sq x all qn near nN

end
end Gacs.Paper.SteadyBirth
