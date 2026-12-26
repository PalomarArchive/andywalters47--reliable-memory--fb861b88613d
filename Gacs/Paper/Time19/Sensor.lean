module

public import Gacs.Paper.Time19.Select
public import Gacs.Paper.Uniform.LiveRandomDate

/-! §§19.5, 19.7, 20.2. Test the first age just before the address-zero
draw at which March has two calls left. Only a change of the upper
origin since the query (or its special occupied zero date) enables the
test. Do not ask for a future witness of payment or a future clean bit.
Discard the newest damage override and conflict check. The cut has to
be protected for the upper query, and actually occupied for the lower
read. The lower proposal needs the three-dwell look-ahead plus six dwells
for the lower history. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer}

def bare (r : Reader s L A) (h : History ℤ L.S) (x : ℤ) (t : Time) :=
  if p : (choices r h x ⌊t⌋₊).Nonempty then
    fromRow r h x ((choices r h x ⌊t⌋₊).max' p)
  else A.L.vacancy.vac

def watch {b : Bottom} (q : Scheme b) : ∀ n, Sample b → History ℤ (layer (scheme q) n).S
  | 0 => Ten.mark b.tr
  | n+1 => fun w => bare (q.read n) (hist (scheme q) n w)

def delay (f : Layout) : ℕ → ℕ
  | 0 => 0
  | n+1 => 9 * upper f.R n

def area (f : Layout) (n : ℕ) (x : ℤ) :=
  Finset.Icc (x-12*(B f.R (n+1):ℤ)) (x+12*(B f.R (n+1):ℤ))

def pulse (s : Level) :=
  Uniform.Live.Systematic.Draw.pulse (Uniform.Live.Recover.Receiver.plan 305) s

variable (p : Design) (n : ℕ) (x : ℤ) (a : Time) (w : Sample p.base)

def entered (u : Time) :=
  let U := watch p.qread (n+1) w x
  (a = 0 ∧ (p.floor (n+1)).L.present (U 0)) ∨ U u ≠ U a

def ready (j : ℕ) :=
  let h := (p.cell n (watch p.qread n w x j)).2
  h.kind = .member ∧ h.core.val.addr.val = 0 ∧
  h.core.val.age.val = pulse (p.lev n) ∧ h.marchWait.val = 132

def trigger (i : ℕ) :=
  ∃ j : ℕ, i = j + delay p.plan n ∧ ready p n x w j ∧
    ∃ u, a ≤ u ∧ u + 9 * (upper p.plan.R n:Time) ≤ i ∧ entered p n x a w u

def chooseFor : Sampling p :=
  ⟨area p.plan n x,stop n a (area p.plan n x) (trigger p n x a)⟩

def sampler : Choice := fun g _ => chooseFor (installed g)

theorem date : Dated sampler :=
  fun _ _ _ _ _ w _ => stopsDated _ _ _ _ w

theorem causal : Causal sampler :=
  fun _ _ _ _ _ w _ _ _ => stopsCausal _ _ _ _ w

def firing (i : ℕ) := hit n a (area p.plan n x) (trigger p n x a) w i

def Occurs : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a, let p := installed g
    ∀ w ∈ crop p.qread m n x a, ∃ i, firing p n x a w i

def InstalledAt (g : Goal) (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ)
    (w : Sample (installed g).base) (v : Time) (i : ℕ) :=
  let p := installed g
  ∃ k t z, Ten.dates12 (p.floor n).L (p.M m n).P (p.history n w) x i k t ∧
      (p.floor n).L.present (p.history n w x t) ∧
      Nineteen.close (p.reader n).tracks.util
        (Nineteen.block (p.lev n) (p.floor n) (p.history n w) x v)
        ((p.wire n).store (SelfOrg.bitAt p.orbit n x w t) z)

def Payment : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a, let p := installed g
    ∀ w ∈ crop p.qread m n x a, ∀ u v, SelfOrg.guarded p.orbit m (n+1) x a w u v →
      ∀ i, firing p n x a w i → (∀ k, firing p n x a w k → i ≤ k) →
        InstalledAt g m n x w v i

theorem draw (found : Occurs) (paid : Payment) : Draw sampler := by
  intro g m n x a
  dsimp only
  intro w allowed u v guard
  have seen := found g m n x a w allowed
  obtain ⟨i,he,atI,fst⟩ := actualHit n a (area (installed g).plan n x)
    (trigger (installed g) n x a) w seen
  change (sampler g m n x a).when w = i at atI
  rw [atI]
  exact paid g m n x a w allowed u v guard i he fst

theorem complete (found : Occurs) (paid : Payment) : Target :=
  ⟨sampler,date,causal,draw found paid⟩

end
end Gacs.Paper.Frontier.Time19
