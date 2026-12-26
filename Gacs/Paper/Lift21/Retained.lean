module

public import Gacs.Paper.Lift21.Latch
public import Gacs.Paper.Lift21.Dates
public import Gacs.Paper.Lift21.Pursuit

/-! D → Pursuit.forward. A retained center bit that opposes the attempted expansion produces an actual charge in the schedule. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Twelve Fourteen

variable {b : Bottom} {c : ℝ} {m : Trial b c} {u : Orbit b}
    {n : ℕ} {x : ℤ} {w : Sample b} {r : Request}

/-- One physical input at a fixed point. It projects the actual
central letter. Only central fields of the unblocked reads matter. -/
structure Look (F : Fields u n) (w : Sample b) (y : ℤ) (t : Time) where
  seen : Ten.Input (Sprout ⟨b.plan,n⟩)
  same : seen.center = F (hist u n w y t)
  occupied : (layer u n).L.present (hist u n w y t)
  count : Counter p₁

variable {F : Fields u n}

def Look.follows {a t : Time} {y : ℤ} (i : Look F w y a) (j : Look F w y t) :=
  Seven.nextSwitch (hist u n w) y a t ∧ CenterTick i.seen i.count
    ((layer u n).L.rand (hist u n w y a)) j.seen.center j.count

/-- Three consecutive physical inputs and the update that
retains the chosen bit, all in one column of the real history. -/
structure ReadRun (F : Fields u n) (w : Sample b) (r : Request) where
  t₁ : Time
  t₂ : Time
  t₃ : Time
  a : Look F w r.2.1 (anchorTime r)
  b₁ : Look F w r.2.1 t₁
  b₂ : Look F w r.2.1 t₂
  d : Look F w r.2.1 t₃
  trigger : poised a.seen.center a.count (p₁-1)
  first : a.follows b₁
  second : b₁.follows b₂
  last : b₂.follows d

def retained (h : ReadRun F w r) :=
  (F (hist u n w r.2.1 h.t₃)).dominant

/-- The deterministic call sequence ties the bit at the end
of the third switch to the occupied second-switch sample. -/
theorem ReadRun.tie (q : ReadRun F w r) :
    retained q = (layer u n).L.rand (hist u n w r.2.1 q.t₂) := by
  rw [retained,← q.d.same]
  exact two_ahead q.trigger q.first.2 q.second.2 q.last.2

variable {H : Set (Sample b)} {N : ℕ}
    {p : Schedule b n (zone b.plan n x) N H} {i : Fin N} {j : Fin 4}

/-- A reserved center with its wide waiting guard in the strip has an occupied sample and a guaranteed
deadline. Disagreement with the desired bit incurs the actual
adverse event. No conditions are imposed on unobserved Rand fields. -/
theorem ReadRun.charged (q : ReadRun F w r) (e : LocalInput m u n x w) (g : w ∈ H)
    (k : p.ask w (i,j) = some r) (l : (start b.plan n:Time) ≤ anchorTime r)
    (z : anchorTime r ≤ byFinish b.plan n)
    (inside : ∀ y ∈ Ten.I (B b.plan.R n) r.2.1 true,
      left b.plan n x ≤ y ∧ y < right b.plan n x) :
    q.t₃ ≤ anchorTime r + 3*(upper b.plan.R n:Time) ∧
    (retained q = r.1 → adverseAt n m u x p w i) := by
  have c₀ : Ten.clear (layer u n).L (B b.plan.R n) (upper b.plan.R n)
      (hist u n w) r.2.1 (anchorTime r) true := by
    rintro t a ⟨y,v,bad⟩
    obtain ⟨yl,yr⟩ := inside _ v
    obtain ⟨tl,tr⟩ := guard_dates b.plan n l z a
    apply e.clean y yl yr t tl tr
    rw [← e.level.1.2,Ten.damage_iff]
    exact bad
  have h := zero_lt_one.trans_le (p.window w g _ r k).1
  obtain ⟨a,b₀⟩ := dated_pair e.level.2 c₀ h q.a.occupied q.first.1
    q.b₁.occupied q.second.1 q.b₂.occupied q.last.1
  exact ⟨b₀,fun bad => ⟨j,r,k,l,z,q.t₁,q.t₂,a,q.b₂.occupied,q.tie.symm.trans bad⟩⟩

end
end Gacs.Paper.Lift21
