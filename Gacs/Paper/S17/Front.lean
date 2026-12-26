module

public import Gacs.Paper.S17.Sweep

/-! Lemma 17.2 part 4. Physical relay of the agreed correction
sign through an arbitrary sequence of reads of an intact arm. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {j k : Bool} {a t : Time} {p : Patch s M h j k a t}

structure Front (p : Patch s M h j k a t) (d : ℕ) : Prop where
  space : d + 1 + delta ≤ p.n
  width : d < delta
  tip : ∀ u, a ≤ u → u ≤ t → discrepancy (rows (p.view 0 u)) j
  path : ∀ i, i < d → ∀ u, a ≤ u → u ≤ t →
    paired (rows (p.view (i+1) u)) j ∧
    (p.view (i+1) u).side j = p.f.value (h (p.place i) u) ∧
    ∀ r, ¬discrepancy (rows (p.view (i+1) u)) r

def reaches (M : Rob S D) (a : Time) (i : ℕ) :=
  sweepTime M a delta + (↑i+1:Time)*(2*M.P.upper)

def carries (j k : Bool) (i : ℕ) (z : Frost) :=
  rightMark j k z ∧ Fourteen.height z.pin = i+1

variable {d i : ℕ}

theorem carries.propped {z : Frost} (c : carries j k i z) (q : Option Bool) :
    carries j k i (propped q z) := by
  rwa [propped_ne]
  intro zero
  have g := c.2
  unfold Fourteen.height at g
  omega

/-- At least two upper periods into the interval the visible state
comes from an actual observation within those two periods. -/
theorem pulse_read (b : i ≤ p.n) {u v : Time} (x : a ≤ u)
    (e : u+2*M.P.upper ≤ v) (r : v ≤ t) :
    ∃ y, u ≤ y ∧ y ≤ v ∧ ∃ q, label p.f (h (p.place i) v) =
      propped q (emit (p.view i y) (p.f.delay (h (p.place i) y))) := by
  have q := p.checks i b
  have m : u+M.P.upper ≤ v := by
    rw [two_mul,← add_assoc] at e
    exact le_self_add.trans e
  have up : Fourteen.up M h (p.place i) v := by
    intro z l g
    exact q.occupied _ (x.trans (le_of_add_le_add_right (m.trans g))) (l.trans r)
  have obs : observed M h (p.place i) v := by
    intro z l g
    exact q.checks _ (x.trans (le_of_add_le_add_right (m.trans g.le))) (l.trans r)
  obtain ⟨y,l,g,c⟩ := last_read q.passed q.regular q.finite up obs (le_add_self.trans m)
  have a₀ := le_of_add_le_add_right (e.trans g.le)
  have y₀ : y ≤ v := le_self_add.trans l
  exact ⟨y,a₀,y₀,p.rule i b _ (x.trans a₀) (y₀.trans r) _ c⟩

/-- After the near wrong marks have drained, a received mark comes from
the side of the exposure or is far from its own tip. -/
theorem direction (m : i+1+delta ≤ p.n)
    {u : Time} (l : sweepTime M a delta ≤ u) (b : u ≤ t) (r : Bool)
    (e : receives (rows (p.view i u)) r) :
    r = j ∨ delta < Fourteen.height ((p.view i u).side r).frozen := by
  obtain ⟨v,g,d⟩ := p.donor i (by omega) _ (le_trans (show a ≤ sweepTime M a delta
    from le_self_add) l) b r e
  have n := swept p delta v (by omega) (by decide) u l b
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
theorem arrival (f : Front p d) (i : ℕ) (m : i ≤ d) (v : Time)
    (l : reaches M a i ≤ v) (r : v ≤ t) :
    carries j k i (label p.f (h (p.place i) v)) := by
  have g := f.space
  have x : a ≤ sweepTime M a delta := le_self_add
  induction i generalizing v with
  | zero =>
    have y : sweepTime M a delta + 2*M.P.upper ≤ v := by simpa [reaches] using l
    obtain ⟨u,b,z,q,w⟩ := pulse_read (p := p) (i := 0) (Nat.zero_le _) x y r
    rw [w]
    apply carries.propped
    rw [starts _ _ (p.onlyTip _ (by omega) u (x.trans b) (z.trans r))
      (f.tip u (x.trans b) (z.trans r))]
    cases j <;> norm_num [carries,rightMark,freshPulse,Fourteen.height,points,mark,sign]
  | succ i ih =>
    have y : reaches M a i + 2*M.P.upper ≤ v := by
      simpa only [reaches,Nat.cast_succ,add_mul,one_mul,← add_assoc] using l
    have k₁ : sweepTime M a delta ≤ reaches M a i := le_self_add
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
    rw [forward _ _ a₀ q fun d e' => (direction (by omega) (k₁.trans b) (z.trans r) d e').imp_right
      fun far => lt_of_le_of_lt (by rw [b']; exact e.le.trans (by omega)) far]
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
