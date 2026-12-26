module

public import Gacs.Paper.Uniform.LiveParityCover

/-! §19.1 → §19.5. Time projection for the information pins alone. It changes no physical time or active ledger. During re-encoding the projected copy appears at its first call, justified by the actual completed physical copy at that site's own end date. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

def aperture (v : Visit) (t : ℕ) :=
  ∃ h, day v (first v h) < t ∧ t < day v (last v h)

def project (v : Visit) (t : ℕ) :=
  if e : aperture v t then day v (last v e.choose) else t

theorem later (e : day v (ready v) ≤ t) : project v t = t := by
  apply dite_eq_right
  rintro ⟨h,_,g⟩
  have := (range v h).2.2
  unfold day date at *; omega

theorem origin : project v (day v v.s.compute) = day v v.s.compute := by
  apply dite_eq_right
  rintro ⟨h,g,_⟩
  have := (range v h).1
  unfold day date at *; omega

theorem limits : t ≤ project v t ∧ project v t ≤ max t (day v (ready v)) := by
  rw [project]
  split
  next z =>
    have := z.choose_spec.2
    have g := (range v z.choose).2.2
    unfold day date at *;omega
  omega

theorem passage (h : Index) (l : day v (first v h) < t) (r : t ≤ day v (last v h)) :
    project v t = day v (last v h) := by
  rw [project]
  split
  next e =>
    have q := e.choose_spec
    have : e.choose = h := by
      apply disjoint (v:=v) <;> unfold day date at * <;> omega
    rw [this]
  next e =>
    by_contra a
    exact e ⟨h,l,by omega⟩

theorem left (h : Index) : project v (day v (first v h)) = day v (first v h) := by
  apply dite_eq_right
  rintro ⟨g,a,b⟩
  have := (range v h).2.1
  have eq : g = h := by apply disjoint (v:=v) <;> unfold day date at * <;> omega
  subst g; omega

theorem exterior (miss : ∀ h, ¬has v h (count v.s v.addr t)) :
    project v t = t ∧ project v (t+1) = t+1 := by
  constructor <;> apply dite_eq_right <;> rintro ⟨h,a,b⟩ <;>
    apply miss h <;> unfold day date at a b <;> unfold has Wave.count <;> omega

theorem entered (h : Index) (e : has v h (count v.s v.addr t)) :
    day v (first v h) ≤ t ∧ t < day v (last v h) := by
  have := (costs v).2.1
  have pos : 0 < first v h := by unfold first; omega
  unfold has Wave.count at e
  unfold day date; omega

theorem cutoff (paid : calendarFee v.setup ≤ v.s.plan.R) (addr : Wave.inside v.s v.addr) :
    day v (ready v) < 132*v.s.process := by
  have := space paid
  have := sides _ _ addr
  unfold day date; omega


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

