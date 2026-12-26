module

public import Gacs.Paper.Uniform.LiveParityRepeated

/-! §§13.3,19.1 → §19.5. A logical gate reads from the
previous local sample at each operand, even though these samples
are taken at different real dates. The real switched value then
survives to the next local sample. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {x : Trace} {a : ℕ}

theorem depends {P : Ref → Prop} {v : Act} (u : inputs P v)
    (on : v ≠ .keep) {A B : Ref → Bool} (h : ∀ r, P r → A r = B r)
    (old new : Bool) : actBit A old v = actBit B new v := by
  have e := lift u h
  cases v <;> simp only [inputs,actBit] at e ⊢ <;> grind

theorem sample (p : fires s a f x) (o : safe s.Q f) (b : i < s.Q) :
    snap s (a+3) x i k =
      actBit (source (snap s a x) i) (snap s a x i k) ((f i).action k) := by
  by_cases off : (f i).action k = .keep
  · rw [off,actBit]
    by_cases d : own k
    · rw [read s d,read s d]
      exact spare p b d off (by unfold date;omega) le_rfl
    unfold own at d
    simp only [snap,ite_eq_right d]
  obtain ⟨d,m⟩ := (o i b).2 k off
  rw [read s d,read s d]
  let t := date s i (a+2)-1
  have l : date s i a ≤ t := by unfold t date;omega
  have u : t+1 ≤ date s i (a+3) := by unfold t date;omega
  have y : active s i a t := by unfold active t count date;omega
  have stay : x (date s i (a+3)) i k = x (t+1) i k := by
    apply steady _ u
    intro r q h
    have j : ¬active s i a r := by unfold active count;unfold t date at q;omega
    rw [p i b r (by omega) h k d,ite_eq_right j]
  rw [stay,p i b t l u k d,ite_eq_left y]
  exact depends m off (constant p y) _ _

def trace (s : Level) (a : ℕ) (x : Trace) : Trace := fun z => snap s (a+3*z) x

theorem steps {g : Job} (p : ∀ z < n, fires s (a+3*z) (g z) x)
    (o : ∀ z, safe s.Q (g z)) : Plays s.Q (trace s a x) 0 n g := by
  intro z y i b k _
  simp only [Nat.zero_add,trace,show a+3*(z+1) = a+3*z+3 by omega]
  exact sample (p z y) (o z) b


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

