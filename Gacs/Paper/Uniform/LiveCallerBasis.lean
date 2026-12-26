module

public import Gacs.Paper.Uniform.LiveCallerAdvance

/-! §19.11. Between Process and the final encoding pass the four
matched registers track one local value, even during a stutter or change
of the remaining ballots. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace Panel
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
open Systematic.ReadBack
variable (w : Visit) {a b : ℕ} (c : Command w.s a b) (update : Bool) (t : ℕ)
variable {k r : ℕ}

def Same (w : Visit) (n : ℕ) (b : Bool) (x : Thread) :=
  ∃ ref, Proc.Tracks w (n-w.s.process) b ref ∧ Scalar.agrees x ref

variable {w} {x y : Thread} {bit : Bool} {n z : ℕ}

theorem initial : Same w w.s.process (x 8 ^^ x 110) x := by
  refine ⟨x,?_,fun _ _ => rfl⟩
  rw [Nat.sub_self]
  exact Proc.Tracks.start rfl

theorem forward (past : Same w n bit x) (later : n ≤ z) (unit : z ≤ n+1)
    (active : n < w.s.process+Proc.cut w)
    (step : Scalar.agrees y (Proc.effect (Proc.event w (n-w.s.process)) x)) : Same w z bit y := by
  obtain ⟨ref,st,agrees⟩ := past
  have h : (n-w.s.process) < Proc.cut w := by
    have k := Proc.times w
    have l := Proc.fits w 0
    omega
  have nc : Proc.event w (n-w.s.process) ≠ .commit := by
    intro bad
    have o := Proc.onTime w (n-w.s.process)
    rw [bad,Proc.ordered] at o
    omega
  refine ⟨Proc.effect (Proc.event w (n-w.s.process)) ref,?_,fun k hk =>
    (step k hk).trans (Scalar.respects agrees _ nc k hk)⟩
  exact Proc.Tracks.advance st (fun _ _ => rfl) (by omega) (by omega)

theorem computed {i : ℤ} {j : Fin 3}
    (match₀ : Same ⟨s,i,305⟩ (PulseIO.opening s j) bit x) : x 50 = bit := by
  obtain ⟨ref,st,g⟩ := match₀
  have t := (paid (s:=s) j i).1
  exact (g 50 (.inr (.inr (.inl rfl)))).trans
    (st.computed (by change Proc.loadedAt ⟨s,i,305⟩ < PulseIO.opening s j - s.process;omega))

end Panel

end
end Gacs.Paper.Uniform.Live.Caller

