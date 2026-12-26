module

public import Gacs.Paper.S17.GatePressure

/-! Markers beyond `delta` drain in one call each under the far-marker rule, so wrong marks up to height 62
are gone 41 pairs of dwells after the library's sweep at `delta`. Ported from `S17/Sweep`, `S17/GatePressure`. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section
open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {j k : Bool} {a t : Time} {p : Patch s M h j k a t} {d i : ℕ}

/-- Once wrong marks up to d ≥ delta are absent here and at every sender, one call removes those at d+1. -/
theorem far_clean {u : Input (Marked s)} {p : Counter coolTime} (big : delta ≤ d) (g : source u j k)
    (c : ∀ r, receives (rows u) r → ¬foul j k d (frost (u.side r) (loaded coolTime)))
    (old : ¬foul j k d (frost u.center p)) : ¬foul j k (d+1) (emit u p) := by
  unfold emit
  split
  · rename_i y
    exact (drain_bounds _ _ _ _).1.mp (fresh_zero false g y)
  split
  · rename_i y
    exact (drain_bounds _ _ _ _).1.mp (fresh_zero true g y)
  split
  · rename_i y
    exact clean_copy y.1.2.1 y.1.2.2 (c false y.1)
  split
  · rename_i y
    exact clean_copy y.2.1 y.2.2 (c true y)
  intro bad
  obtain ⟨short,same⟩ := clear_kept bad.1
  have low : Fourteen.height (frost u.center p).pin ≤ delta := not_lt.mp short
  refine old ⟨same ▸ bad.1,low.trans big,fun q => bad.2.2 ⟨?_,?_⟩⟩
  · rw [same]; exact q.1
  rw [clear_near short]; exact q.2

def longSweep (M : Rob S D) (a : Time) (m : ℕ) := sweepTime M a delta + (m:Time)*(2*M.P.upper)

theorem swept_long (p : Patch s M h j k a t) (m i : ℕ) (b : i+(delta+m) ≤ p.n)
    (cap : delta+m < Twelve.reach)
    (u : Time) (l : longSweep M a m ≤ u) (r : u ≤ t) :
    ¬foul j k (delta+m) (label p.f (h (p.place i) u)) := by
  induction m generalizing i u with
  | zero => exact swept p delta i b (by decide) u (by simpa [longSweep] using l) r
  | succ m ih =>
    have start : a ≤ longSweep M a m := le_self_add.trans le_self_add
    have y : longSweep M a m + 2*M.P.upper ≤ u := by
      simpa only [longSweep,Nat.cast_succ,add_mul,one_mul,← add_assoc] using l
    obtain ⟨e,g,f,q₀,w⟩ := pulse_read (p := p) (i := i) (by omega) start y r
    have ae := start.trans g
    have et := f.trans r
    rw [w]
    refine mt (propped_foul cap).mp ?_
    refine far_clean (d := delta+m) (by omega) (p.onlyTip i (by omega) e ae et) ?_ ?_
    · intro dir s₀
      obtain ⟨n,o,q⟩ := p.donor i (by omega) e ae et dir s₀
      rw [q]
      exact ih n (by omega) (by omega) e g et
    rw [p.reads i (by omega) e ae et]
    exact ih i (by omega) (by omega) e g et

structure LongFront (p : Patch s M h j k a t) (d : ℕ) : Prop where
  space : d+1+62 ≤ p.n
  width : d ≤ 62
  tip : ∀ u, a ≤ u → u ≤ t → discrepancy (rows (p.view 0 u)) j
  path : ∀ i, i < d → ∀ u, a ≤ u → u ≤ t →
    paired (rows (p.view (i+1) u)) j ∧
    (p.view (i+1) u).side j = p.f.value (h (p.place i) u) ∧
    ∀ r, ¬discrepancy (rows (p.view (i+1) u)) r

def longPin (M : Rob S D) (a : Time) (i : ℕ) :=
  longSweep M a 41 + (↑i+1:Time)*(2*M.P.upper)

/-- After the wrong marks have drained, a received mark can only
come from the side of the exposure. -/
theorem long_transmissible (m : i+1+62 ≤ p.n)
    {u : Time} (l : longSweep M a 41 ≤ u) (b : u ≤ t) (r : Bool)
    (e : receives (rows (p.view i u)) r) :
    r = j ∨ 62 < Fourteen.height ((p.view i u).side r).frozen := by
  obtain ⟨v,g,d⟩ := p.donor i (by omega) _ (le_trans (show a ≤ longSweep M a 41
    from le_self_add.trans le_self_add) l) b r e
  have n := swept_long p 41 v (by have dd : delta = 21 := rfl; omega) (by decide) u l b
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
theorem long_arrival (f : LongFront p d) (i : ℕ) (m : i ≤ d) (v : Time)
    (l : longPin M a i ≤ v) (r : v ≤ t) :
    carries j k i (label p.f (h (p.place i) v)) := by
  have g := f.space
  have x : a ≤ longSweep M a 41 := le_self_add.trans le_self_add
  induction i generalizing v with
  | zero =>
    have y : longSweep M a 41 + 2*M.P.upper ≤ v := by simpa [longPin] using l
    obtain ⟨u,b,z,q₀,w⟩ := pulse_read (p := p) (i := 0) (Nat.zero_le _) x y r
    rw [w]
    apply carries.propped
    rw [starts _ _ (p.onlyTip _ (by omega) u (x.trans b) (z.trans r))
      (f.tip u (x.trans b) (z.trans r))]
    cases j <;> norm_num [carries,rightMark,freshPulse,Fourteen.height,points,mark,sign]
  | succ i ih =>
    have y : longPin M a i + 2*M.P.upper ≤ v := by
      simpa only [longPin,Nat.cast_succ,add_mul,one_mul,← add_assoc] using l
    have k₁ : longSweep M a 41 ≤ longPin M a i := le_self_add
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
        have wide : Twelve.reach = 63 := rfl
        omega
      change points ((p.view (i+1) u).side j).frozen j
      rw [b']
      exact m₀
    rw [w]
    apply carries.propped
    rw [forward _ _ a₀ q fun d e' => (long_transmissible (by omega) (k₁.trans b) (z.trans r) d e').imp_right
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
