module

public import Gacs.Paper.S17.Front

/-! §17.2. Shorten the last charged pulse sweep. Only pins of
height strictly below Δ can become donors to another position. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {j k : Bool} {a t : Time} {p : Patch s M h j k a t}


variable {d i : ℕ}

def earlierPin (M : Rob S D) (a : Time) (i : ℕ) :=
  sweepTime M a 20 + (↑i+1:Time)*(2*M.P.upper)

/-- After the wrong marks have drained, a received mark can only
come from the side of the exposure. -/
theorem transmissible (m : i+1+delta ≤ p.n)
    {u : Time} (l : sweepTime M a 20 ≤ u) (b : u ≤ t) (r : Bool)
    (e : receives (rows (p.view i u)) r) :
    r = j ∨ 20 < Fourteen.height ((p.view i u).side r).frozen := by
  obtain ⟨v,g,d⟩ := p.donor i (by omega) _ (le_trans (show a ≤ sweepTime M a 20
    from le_self_add) l) b r e
  have n := swept p 20 v (by have dd : delta = 21 := rfl; omega) (by decide) u l b
  have k₀ := e.2.1
  have m₀ := e.2.2
  change running ((p.view i u).side r).frozen at k₀
  change points ((p.view i u).side r).frozen r at m₀
  rw [d] at k₀ m₀ ⊢
  by_contra y
  rw [not_or,not_lt] at y
  obtain ⟨y,short⟩ := y
  apply n
  unfold foul label frost rightMark Fourteen.height
  simp only
  unfold running at k₀
  unfold points at m₀
  refine ⟨by split at m₀ <;> omega,?_,?_⟩
  · exact short
  intro z
  have x := z.1
  cases j <;> cases r <;> simp [points] at m₀ x y <;> omega

/-- Within the exposure window, the transmitted signs and the
actual frozen distances have the correct values everywhere. -/
theorem early_arrival (f : Front p d) (i : ℕ) (m : i ≤ d) (v : Time)
    (l : earlierPin M a i ≤ v) (r : v ≤ t) :
    carries j k i (label p.f (h (p.place i) v)) := by
  have g := f.space
  have x : a ≤ sweepTime M a 20 := le_self_add
  induction i generalizing v with
  | zero =>
    have y : sweepTime M a 20 + 2*M.P.upper ≤ v := by simpa [earlierPin] using l
    obtain ⟨u,b,z,q₀,w⟩ := pulse_read (p := p) (i := 0) (Nat.zero_le _) x y r
    rw [w]
    apply carries.propped
    rw [starts _ _ (p.onlyTip _ (by omega) u (x.trans b) (z.trans r))
      (f.tip u (x.trans b) (z.trans r))]
    cases j <;> norm_num [carries,rightMark,freshPulse,Fourteen.height,points,mark,sign]
  | succ i ih =>
    have y : earlierPin M a i + 2*M.P.upper ≤ v := by
      simpa only [earlierPin,Nat.cast_succ,add_mul,one_mul,← add_assoc] using l
    have k₁ : sweepTime M a 20 ≤ earlierPin M a i := le_self_add
    obtain ⟨u,b,z,q₀,w⟩ := pulse_read (p := p) (i := i+1) (by omega) (x.trans k₁) y r
    obtain ⟨⟨m₀,l₀⟩,e⟩ := ih (by omega) u b (z.trans r)
    obtain ⟨c,b',a₀⟩ := f.path i m u (x.trans (k₁.trans b)) (z.trans r)
    have d₀ := f.width
    have q : receives (rows (p.view (i+1) u)) j := by
      refine ⟨c,?_,?_⟩
      · change running ((p.view (i+1) u).side j).frozen
        rw [b']
        change running (label p.f (h (p.place i) u)).pin
        unfold Fourteen.height at e
        unfold running
        rw [← Int.natCast_natAbs,e]
        have wide : Twelve.reach = 3*delta := rfl
        omega
      change points ((p.view (i+1) u).side j).frozen j
      rw [b']
      exact m₀
    rw [w]
    apply carries.propped
    rw [forward _ _ a₀ q fun d e' => (transmissible (by omega) (k₁.trans b) (z.trans r) d e').imp_right
      fun far => lt_of_le_of_lt (by rw [b']; exact e.le.trans (by have dd : delta = 21 := rfl; omega)) far]
    have o := directed _ _ q.2.1 q.2.2
    refine ⟨⟨o.2,?_⟩,?_⟩
    · change ((p.view (i+1) u).side j).raise = k
      rw [b']
      exact l₀
    change Fourteen.height (transfer _ _ q.2.1) = i+1+1
    rw [o.1]
    change Fourteen.height ((p.view (i+1) u).side j).frozen + 1 = _
    rw [b']
    exact congrArg (·+1) e

end
end Gacs.Paper.Seventeen

