module

public import Gacs.Paper.S17.ApertureOverlap

/-! §17.2. Protect a first meeting through measured commands even across overlapping grants. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {dir : Bool} {u : Time}

/-- The observations needed of a new lifetime, including the
two dwell blackout before a real birthday. -/
structure FreshRun (j : Stage p d) (x : ℤ) (t : Time) : Prop where
  born : switch j.A.h x t
  count : 3 < (j.countAt x t).val
  dim : ∀ z, t < z+2*j.A.M.P.upper → z < t → ¬seenLetter j.M.L (j.A.h x z)

/-- The service call can precede the start of the watched
prefix. The prefix's own front tests still supply the blackout. -/
theorem fresh_run (f : funded j.s) (test : FrontTests j.A x a b)
    (h : a < t) (k : t ≤ b) (r : Restored j.A x dir u t v) :
    j.FreshRun x t := by
  have m : (atCell j.A ⟨x,t⟩).kind = .member := r.held _ ⟨le_rfl,r.ordered⟩
  let P := j.protocol f
  obtain ⟨_,clean,_⟩ := past_ready test h k r.before.le r.short
  obtain ⟨latent,due,_,_,_⟩ := r.born.issued m P.heal
  have dim := preceding P.wait j.ground clean latent due r.born.2.2.2 P.ratio
  exact ⟨r.started,activation_margin (j.physical (atTime j.A.h u) x _ r.born.1) latent m,
    fun z l h => dim z (r.before.trans l) h⟩

/-- Once a genuine younger column meets another column born
less than two dwells earlier, the two remain in contact up to
the last instant of common tested membership. -/
theorem fresh_lock (f : funded j.s) (old : MemberRun j.A x a b)
    (young : MemberRun j.A (near j.A x dir) t b)
    (at₀ : a ≤ t) (first : a+2*j.A.M.P.upper ≤ t ∨ j.FreshRun x a)
    (second : j.FreshRun (near j.A x dir) t)
    (hit : u ∈ Set.Icc t b) (meet : j.contact x dir u) : j.contact x dir b := by
  have pre := old.during at₀ young.first le_rfl
  have h := j.open_match (pre.live _ hit) (young.live _ hit) meet
  have inward : ¬endCell dir (j.A.F (j.A.h x t)).toHead := by
    have interior := not_end h
    unfold endCell index at interior ⊢
    rw [j.stored f pre hit.1 hit.2] at interior
    exact interior
  have start : j.OpeningClock x dir t b ∧ j.outstanding x dir t b := by
    rcases le_or_gt (a+2*j.A.M.P.upper) t with late|early
    · exact prior_start old late young.first inward second.dim f
    have date := first.resolve_left early.not_ge
    exact exposed_start old date.born date.count ⟨at₀,young.first⟩ early inward second.dim f
  exact joined_until f pre young start.2 (j.after_birth second.born)
    start.1 (active_start second.count second.born) hit meet
end Stage

end
end Gacs.Paper.Frontier
