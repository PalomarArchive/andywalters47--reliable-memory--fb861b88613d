module

public import Gacs.Paper.Uniform.LiveParityReal

/-! §§11.6,13.3,19.1. Both spread orientations and the
complement have enough paid clock ages on the same setup.
Inputs and outputs use the ordinary bank region below the
inner and transport registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve
variable {s : Level} {A : ℕ}

def fee (s : Level) := Visit.code ⟨s,0,305⟩

theorem room (ok : Height.Scale s.plan r) (a : Shape)
    (n : a.N = s.Q) (w : a.W = 54*s.P) :
    2*s.Q+3*a.duration ≤ fee s := by
  have h := fits_age s ok.rate ⟨s,0,300⟩ rfl (show 300 ≤ 300 by decide) a n w
  simp only [fee,Visit.code] at *
  omega

theorem low (y : dst < 30) : own (Live.low dst) := by
  simp only [Live.low,Slot.box,Bool.toNat_false,own];omega

theorem high (y : dst < 30) : own (Live.high dst) := by
  simp only [Live.high,Slot.box,Bool.toNat_true,own];omega

theorem header (ok : Height.Scale s.plan r) (y : dst < 30) :
    Paid s (Header.atLevel s dst) (Live.low dst) (fee s) := by
  have h := Header.payable s ok (show dst < 40 by omega)
  have v := Height.few s
  refine ⟨⟨?_,show 0 < 1 by decide,?_,h.slots,?_,high y,low y⟩,rfl,room ok _ rfl rfl⟩
  · change 0 < 54*s.P; omega
  · change (Height.checks s+8)*(1*(54*s.P)) ≤ s.Q
    rw [one_mul]; exact h.fit
  change own Header.prepared; unfold Header.prepared own; omega

theorem payload (ok : Height.Scale s.plan r) (b : Bool) (a : A ≤ 2*Live.span s)
    (x : src < 30) (y : dst < 30) (diff : src ≠ dst) :
    Paid s ((Height.staging s A src dst).table b) (Live.low dst) (fee s) := by
  have h := Height.allowed s ok a (by omega : src < 40) (by omega : dst < 40) diff
  have v := Height.few s
  refine ⟨⟨?_,?_,h.virtual,Layout.Spread.slots h b,low x,high y,low y⟩,
    rfl,room ok _ rfl rfl⟩
  · change 0 < 54*s.P;omega
  change 0 < s.P;omega


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

