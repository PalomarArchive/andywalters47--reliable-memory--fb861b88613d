module

public import Cont.Turned23

/-! **The conversion and the fresh row without the hypothesis `Calm`.** `Clean.turned6` and `Clean.fresh_row4` are
`Clean.turned5` and `Clean.fresh_row3` with `Rim` and `Calm` replaced by: no wish toward an inner side on the first stretch
(`quiet`), the outside conditions `Shore` (reads of the cells at pitch 0 and Q-1, side beyond the end), and `Spry` (no arm
cell of the row is expired; inside the row, not proved, see `Mine.Turned23`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z l : ℤ} {a N n q e : ℕ} {D : Bool}

/-- **A full linked arm in which a first cell converts becomes a row of claims.** -/
theorem Clean.turned6 (C : Clean j z a N) (O : Order j z a N D) (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (wave0 : Wave j z a (s+15*highN j.s) D) (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (pins : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).frozen.val = 0)
    (deep : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i m dir)
    (quiet : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, SteadyBirth.inner j (spot j D i) dir → tMute j z a D i m dir)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (l0 : 0 ≤ l) (lQ : l < j.s.Q) (c : claim j z l (date a n)) :
    ∀ m, n+533*(j.s.Q*highN j.s) ≤ m → m ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a m) := by
  obtain ⟨_,_,Qt,Cd,_⟩ := C.row_calm O Sh Sp sH fill link wave0 eS hue bits pins deep quiet wide span N le_rfl
  exact C.turned4 O Cd Qt.calm Qt.wave sH fill link eS hue bits wide span l0 lQ c

/-- **The new row is fresh** from its last conversion (arm cell at position i₀ at date q, all claims at q+1) for
2 * 10^12 upper dwells. -/
theorem Clean.fresh_row4 (C : Clean j z a N) (O : Order j z a N D) (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    {s i₀ : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (wave0 : Wave j z a (s+15*highN j.s) D) (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (pins : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).frozen.val = 0)
    (deep : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i m dir)
    (quiet : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, SteadyBirth.inner j (spot j D i) dir → tMute j z a D i m dir)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (sq : s ≤ q) (x : tArm j z a N D i₀ q) (all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (q+1)))
    (qn : q+1 ≤ n) (near : n ≤ q+1+2000000000000*highN j.s) (nN : n ≤ N) : fresh j z a n := by
  obtain ⟨_,_,Qt,Cd,_⟩ := C.row_calm O Sh Sp sH fill link wave0 eS hue bits pins deep quiet wide span N le_rfl
  exact C.fresh_row2 O Cd Qt.calm Qt.wave sH fill link eS hue bits wide span sq x all qn near nN

end
end Gacs.Paper.SteadyBirth
