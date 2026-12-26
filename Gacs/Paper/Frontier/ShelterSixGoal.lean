module

public import Gacs.Paper.Frontier.WorkBandVisit
public import Gacs.Paper.Frontier.ShelterSafe
public import Gacs.Paper.Frontier.ShelterBind
public import Gacs.Paper.Frontier.RecoverDates

/-! §§19.7–12. A single surviving core selects all six windows.
Their dates belong to the actual lower history. A dry Process window
must pay for every physical crossing, including the encoder's last call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

def first (s : Level) (r : Fin 3) :=
  s.process + (localVisit s 0).refreshCost + r.val * (localVisit s 0).passCost
def active (s : Level) (r : Fin 3) := first s r + (localVisit s 0).gap
def untilEnd (s : Level) (r : Fin 3) := first s r + (localVisit s 0).passCost
def start (s : Level) (r : Fin 3) := active s r - 2*s.Q
def stop (s : Level) (r : Fin 3) := untilEnd s r + 2*s.Q
def padded (s : Level) (a b : Time) : Set Time :=
  {w | w ≤ b+3*s.high ∧ a ≤ w+60000000*s.high}

structure Pitches (e : j.RecoveryWindow) (i : ℕ) (t : Time) (r : Fin 3) (a b : Time) : Prop where
  enter : Gate e i t (start j.s r) a
  exit : Gate e i t (stop j.s r) b
  order : a < b

def Service (e : j.RecoveryWindow) (i : ℕ) (r : Fin 3) (a b : Time) :=
  Serving.Deck j e.y a b i (active j.s r) ∧
  ∃ dates, Serving.Bounded j e.y a b dates (active j.s r) (untilEnd j.s r)

structure Schedule (e : j.RecoveryWindow) where
  pivot : ℕ
  summit : Time
  above : Ascent e pivot summit
  ca : Fin 3 → Time
  cb : Fin 3 → Time
  pa : Fin 3 → Time
  pb : Fin 3 → Time
  compute : ∀ r, Band e pivot summit r (ca r) (cb r)
  process : ∀ r, Pitches e pivot summit r (pa r) (pb r)
  earlier : Twenty.separated j.s (fun r => padded j.s (ca r) (cb r))
  rounds : Twenty.separated j.s (fun r => padded j.s (pa r) (pb r))
  across : ∀ r k, risk e (ca r) (cb r) → ¬risk e (pa k) (pb k)
  paid : ∀ r, ¬risk e (pa r) (pb r) → Service e pivot r (pa r) (pb r)

def Target : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    GTargets.actual → j.startBirth → Nonempty (Schedule (completed e).window)


end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
