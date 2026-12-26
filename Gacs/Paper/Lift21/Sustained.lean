module

public import Gacs.Paper.Lift21.CallsTime

/-! D → 21.10. On a continuing contest a favorable pair of retained choices displaces the opposed end through 14.16. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

variable {s : Level} {L : ℕ}

/-- One real sequence of reads of the same contested site.
The center and both neighbors are the old-letter arguments to
the local execution at each call. -/
structure Exchange (s : Level) where
  input : ℕ → Ten.Input (Sprout s)
  j : Bool
  timer : ℕ → Timer p₁
  ratio : Time
  date : ℕ → Time

namespace Exchange
variable (v : Exchange s)

/-- Read and service facts required on a segment of overlap.
The two bits enter as values propagated from the centers. -/
structure Seen (L : ℕ) (a b c d t : Time) (donor target : Bool) : Prop where
  opened : t ≤ v.date 0 ∧ v.date 0 ≤ t+4*s.high
  spacing : ∀ k < responseCalls, v.date k ≤ v.date (k+1) ∧
    v.date (k+1) ≤ v.date k+s.high
  ratio : v.ratio ≤ 3/2
  initial : (v.input 0).center.kind = .germ ∨ (v.input 0).center.kind = .latent
  localStep : Service v.input v.j v.timer v.ratio
  reads : ∀ k < responseCalls, uncaptured v.input v.j k →
    v.date k ∈ Set.Icc t (t+stride s L/64) →
    Face L a b c d (v.date k) (v.input k) v.j v.ratio ∧
    (((v.input k).side v.j).dominant = donor) ∧
    ((v.input k).center.kind = .germ → (v.input k).center.dominant = target)

/-- A successful read produces a new sibling from the old donor,
with its age, size, and the actual next letter of this trace. -/
def added := ∃ k < responseCalls, enteredAt v.input v.j k ∧
  (v.input (k+1)).center.kind = .germ ∧
  (v.input (k+1)).center.size = ((v.input k).side v.j).size ∧
  siblings (v.input (k+1)).center.toCell ((v.input k).side v.j).toCell v.j

variable {v} {a b c d t : Time} {donor target : Bool}

/-- Favorable bits and a common interval of growth imply actual
entry for this sequence. No outcome or death time is postulated. -/
theorem Seen.entry (e : v.Seen L a b c d t donor target)
    (l : 0 < L) (room : 75*(p₂+1) ≤ s.plan.R)
    (inside : ∀ z ∈ Set.Icc t (t+stride s L/64),
      interiorDate (stride s L) a b z ∧ interiorDate (stride s L) c d z)
    (x : donor = true) (y : target = false) : v.added := by
  have dates := read_dates l room e.opened.1 e.opened.2 e.spacing
  have p (k : ℕ) (h : k < responseCalls) (u₀ : uncaptured v.input v.j k) :
      responding (v.input k) v.j v.ratio := by
    have z := dates k h.le
    obtain ⟨m,r,u⟩ := e.reads k h u₀ z
    exact m.response l room e.ratio (inside _ z).1 (inside _ z).2
      (fun g => (u g).trans y) (r.trans x)
  have won := e.localStep.displaced p e.initial
  obtain ⟨h,w⟩ := Nat.find_spec won
  have prior : uncaptured v.input v.j (Nat.find won) := by
    intro k g a₀
    exact Nat.find_min won g ⟨g.trans h,a₀⟩
  exact ⟨_,h,w,linked w (e.reads _ h prior (dates _ h.le)).1.edge.1⟩

end Exchange

end
end Gacs.Paper.Lift21
