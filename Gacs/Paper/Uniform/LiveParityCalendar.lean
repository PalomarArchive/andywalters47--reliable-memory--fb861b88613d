module

public import Gacs.Paper.Uniform.LiveParityLane

/-! §19.1 → §19.5. A contiguous request window means
actual calls of the local job at each column's own age. Derive
the gate equations directly from the physical old registers and
emitted commands throughout the paid pulse interval. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

variable {a : Parity.Shape} {lo start : ℕ} {U : ℕ → ℕ → Need}

def callsAt (v : Literal p m) (D : Seed s) (x : ℤ) (start : ℕ)
    (U : ℕ → ℕ → Need) :=
  ∀ i < s.next.Q, ∀ t, start ≤ Desk.Wave.count s.next i t →
    Desk.Wave.count s.next i t < start+fee s.next →
    Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t ∧
    Issued p (D.site v x t i).blur (U i (Desk.Wave.count s.next i t-start))

def begins (U : ℕ → ℕ → Need) (j : Lane s) (p : Plan)
    (a : Parity.Shape) (lo : ℕ) (init : ℕ → ℕ → Orders) :=
  ∀ i z, entry p (U i z) j = Syntax.execute a lo z i (init i z)

theorem safe_call (o : Paid s a lo (fee s)) (l : 2*s.Q ≤ z) :
    safe s.Q (fun i => Syntax.execute a lo z i {}) := by
  have f := dedicated o.toDedicated
  rw [o.size] at f
  simp only [Syntax.execute,ite_eq_right (show ¬ z < 2*a.N by rw [o.size];omega)]
  by_cases on : Syntax.stamp a.N z % 3 = 1 ∧ Syntax.stamp a.N z / 3 < a.duration
  · simp only [ite_eq_left on]; exact f _
  simp only [ite_eq_right on];exact idle

theorem ready {f : ℕ → Orders} (g : valid n i f) :
    inputs (legal i) ((f i).action k) := by
  by_cases b : (f i).action k = .keep
  · rw [b];trivial
  exact lift (g.2 k b).2 (fun _ h => ⟨bound h.1,h.2.1⟩)

variable (b : Funded v (task y)) (cost : Slot.boxes ≤ mailCount s)
    (o : Paid s.next a lo (fee s.next)) (pulses : callsAt v D x start U)
include b cost o pulses

theorem call (j : Lane s) (init : ℕ → ℕ → Orders)
    (e : begins U j p a lo init)
    (np : j = .narrow → ∀ i z b, (U i z).scope ≠ .payload b := by
      intro e _ _ _ h
      first
        | (cases e; done)
        | exact Scope.noConfusion h
        | (rcases ‹scalarKind _› with r|r|r <;> rw [r] at h <;> exact Scope.noConfusion h)) :
    service s.next a lo start (fee s.next) (bank v D x j) := by
  intro i u t q r k h
  have l : start ≤ Desk.Wave.count s.next i t := by unfold endAge at q;omega
  let z := Desk.Wave.count s.next i t-start
  have g : 2*s.next.Q ≤ z := by unfold endAge at q;unfold z;omega
  obtain ⟨cl,w⟩ := pulses i u t l r
  have eq : entry p (U i z) j = Syntax.execute a lo z i {} := by
    rw [e];simp only [Syntax.execute,ite_eq_right (show ¬ z < 2*a.N by rw [o.size];omega)]
  have vld := safe_call o g i u
  have mv : (entry p (U i z) j).move k = none := by rw [eq];exact vld.1.2.2 k
  have a := single b cl w cost h j mv (by rw [eq];exact ready vld) (fun g => np g i z)
  rw [eq] at a
  exact a

theorem warm (j : Lane s) (e : begins U j p a lo (fun _ _ => {}))
    (np : j = .narrow → ∀ i z b, (U i z).scope ≠ .payload b := by
      intro e _ _ _ h
      first
        | (cases e; done)
        | exact Scope.noConfusion h
        | (rcases ‹scalarKind _› with r|r|r <;> rw [r] at h <;> exact Scope.noConfusion h)) :
    leading s.next start (bank v D x j) := by
  intro i u t q r k h
  obtain ⟨cl,w⟩ := pulses i u t q (by unfold endAge at r;have := o.price;omega)
  let z := Desk.Wave.count s.next i t-start
  have eq : entry p (U i z) j = {} := by
    rw [e,Syntax.execute,ite_eq_left (by rw [o.size];unfold z;unfold endAge at r;omega)]
  have mv : (entry p (U i z) j).move k = none := by rw [eq]
  have a := single b cl w cost h j mv (by rw [eq];trivial) (fun g => np g i z)
  rw [eq] at a
  exact a


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

