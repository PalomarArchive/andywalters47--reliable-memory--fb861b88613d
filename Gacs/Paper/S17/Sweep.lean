module

public import Gacs.Paper.S17.Discharge

/-! Lemma 17.2(4). Clear stale signs in physical time from the
same history and actual observation intervals. Each inductive
step loses one site from the available rear margin. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {j k : Bool} {a t : Time}

structure Fields (s : Level) (S : Type) where
  value : S → Marked s
  delay : S → Counter coolTime

def label (f : Fields s S) (x : S) := frost (f.value x) (f.delay x)

structure Patch (s : Level) (M : Rob S D) (h : History ℤ S) (j k : Bool) (a t : Time) where
  f : Fields s S
  n : ℕ
  place : ℕ → ℤ
  view : ℕ → Time → Input (Marked s)
  checks : ∀ i, i ≤ n → IntervalChecks M h (place i) a t
  reads : ∀ i, i ≤ n → ∀ u, a ≤ u → u ≤ t →
    (view i u).center = f.value (h (place i) u)
  rule : ∀ i, i ≤ n → ∀ u, a ≤ u → u ≤ t → ∀ z,
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) (place i)) z →
      ∃ q, label f z = propped q (emit (view i u) (f.delay (h (place i) u)))
  onlyTip : ∀ i, i ≤ n → ∀ u, a ≤ u → u ≤ t → source (view i u) j k
  donor : ∀ i, i < n → ∀ u, a ≤ u → u ≤ t → ∀ r, receives (rows (view i u)) r →
    ∃ y, y ≤ i+1 ∧ (view i u).side r = f.value (h (place y) u)

theorem propped_foul {d : ℕ} (cap : d < reach) {q : Option Bool} {z : Frost} :
    foul j k d (propped q z) ↔ foul j k d z := by
  rcases propped_cases q z with e|⟨r,e,zero,eq⟩
  · rw [e]
  refine ⟨fun g => ?_,fun g => absurd zero g.1⟩
  have := g.2.1
  rw [eq,farMark_height] at this
  omega

theorem propped_drain {d : ℕ} (cap : d < reach) {q : Option Bool} {z : Frost} :
    drain j k d (propped q z) = drain j k d z := by
  rcases propped_cases q z with e|⟨r,e,zero,eq⟩
  · rw [e]
  rw [(drain_bounds _ _ _ _).1.mpr (fun g => g.1 zero),(drain_bounds _ _ _ _).1.mpr]
  intro g
  have := g.2.1
  rw [eq,farMark_height] at this
  omega

/-- Restriction of the physical tests to any smaller time interval
retains the same deterministic checks. -/
theorem inside {x : ℤ} {b u : Time} (p : IntervalChecks M h x a t)
    (c : a ≤ b) (e : u ≤ t) : IntervalChecks M h x b u :=
  ⟨p.passed,p.regular,p.finite,fun _ r y => p.occupied _ (c.trans r) (y.trans e),
    fun _ r y => p.checks _ (c.trans r) (y.trans e)⟩

def sweepTime (M : Rob S D) (a : Time) (d : ℕ) :=
  a + (d:Time)*tau (coolTime+1) M.P.upper

/-- After d delayed clearances there is no wrong mark with
length at most d anywhere retaining d cells of margin. This
includes initial nonzero fields with arbitrary timer phases. -/
theorem swept (p : Patch s M h j k a t) (d i : ℕ) (b : i+d ≤ p.n) (cap : d < reach)
    (u : Time) (l : sweepTime M a d ≤ u) (r : u ≤ t) :
    ¬foul j k d (label p.f (h (p.place i) u)) := by
  induction d generalizing i u with
  | zero => exact radius_zero _ _ _
  | succ d ih =>
    let w : S → ℕ := fun z => drain j k (d+1) (label p.f z)
    have c : a ≤ sweepTime M a d := le_self_add
    have tr : sweepTime M a d + tau (coolTime+1) M.P.upper ≤ u := by
      simpa only [sweepTime,Nat.cast_succ,add_mul,one_mul,← add_assoc] using l
    have z := inside (p.checks i (by omega)) c r
    apply (drain_bounds _ _ _ _).1.mp
    apply ready z (work := w) (fun z => (drain_bounds j k (d+1) (label p.f z)).2) _ tr
    intro e y g f u₀
    have ae := c.trans g
    have et := f.trans r
    unfold w
    obtain ⟨q,law⟩ := p.rule i (by omega) e ae et y u₀
    rw [law,propped_drain cap]
    have cc : ∀ dir, receives (rows (p.view i e)) dir →
        ¬foul j k d (frost ((p.view i e).side dir) (loaded coolTime)) := by
      intro dir s₀
      obtain ⟨n,o,m⟩ := p.donor i (by omega) e ae et dir s₀
      rw [m]
      exact ih n (by omega) (by omega) e g et
    have v := reduced _ (p.f.delay (h (p.place i) e)) (p.onlyTip i (by omega) e ae et) cc
    rw [p.reads i (by omega) e ae et] at v
    exact v

end
end Gacs.Paper.Seventeen
