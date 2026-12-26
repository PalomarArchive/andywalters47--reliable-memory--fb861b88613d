module

public import Gacs.Paper.Uniform.LiveRibbonTray

/-! §§19.1,19.11. Finite segments of the actual scheduled
jobs with fixed base and length. Retain both physical age
bounds when taking a subinterval. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


abbrev TableAt := ℤ → ℕ → Task

def visitAt (p : Plan) (s : Level) (i : ℤ) := Visit.mk s.next i p.setup

variable {y : Wave.Triple s} {g : TableAt}

structure SpanAt (v : Literal p m) (y : Wave.Triple s) (n N : ℕ) (g : TableAt) : Prop where
  first : LocalCopy.active s.next n
  after : LocalCopy.active s.next (n+N)
  row : ∀ t < N, ∀ i, Wave.inside s.next i → issuedAt v y i (n+t) = g i t

namespace SpanAt
variable (r : SpanAt v y n N g)
include r

theorem paid (b : t ≤ N) : LocalCopy.active s.next (n+t) := by
  have a := r.first
  have e := r.after
  unfold LocalCopy.active at *;omega

theorem piece (a j : ℕ) (w : TableAt) (k : a+j ≤ N)
    (eq : ∀ i t, t < j → g i (a+t) = w i t) : SpanAt v y (n+a) j w :=
  ⟨r.paid (by omega),by rw [Nat.add_assoc];exact r.paid k,by
   intro t b i u
   rw [Nat.add_assoc,r.row _ (by omega) _ u,eq _ _ b]⟩

theorem start (j : ℕ) (w : TableAt) (k : j ≤ N)
    (eq : ∀ i t, t < j → g i t = w i t) : SpanAt v y n j w :=
  ⟨r.first,r.paid k,fun t z i u => (r.row _ (z.trans_le k) i u).trans (eq i t z)⟩

theorem leg (legs : ℕ → Option Leg) (eq : ∀ i t, t < N → g i t = Live.copy (legs t)) :
    Interval v y n N legs :=
  ⟨r.first,r.after,fun t e i a => (r.row t e i a).trans (eq i t e)⟩

theorem direct (f : ℕ → Act) (job : ∀ i t, t < N → installs (g i t) f) :
    Series v y n N f :=
  ⟨fun t e => ⟨r.paid e.le,fun i a => by rw [r.row t e i a];exact job i t e⟩⟩

theorem atFront (k : ℕ) (size : k ≤ N) (f : ℕ → Act)
    (job : ∀ i t, t < k → installs (g i t) f) :
    Series v y n k f :=
  (r.start _ g size (fun _ _ _ => rfl)).direct f job

theorem segment (a j : ℕ) (k : a+j ≤ N) (f : ℕ → Act)
    (job : ∀ i t, t < j → installs (g i (a+t)) f) :
    Series v y (n+a) j f :=
  (r.piece a j (fun i t => g i (a+t)) k (fun _ _ _ => rfl)).direct f job

theorem legSegment (a j : ℕ) (k : a+j ≤ N) (legs : ℕ → Option Leg)
    (job : ∀ i t, t < j → g i (a+t) = Live.copy (legs t)) :
    Interval v y (n+a) j legs :=
  (r.piece a j (fun i t => g i (a+t)) k (fun _ _ _ => rfl)).leg legs job

end SpanAt

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
