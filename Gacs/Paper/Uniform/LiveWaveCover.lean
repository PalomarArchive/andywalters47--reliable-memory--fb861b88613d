module

public import Gacs.Paper.Uniform.LiveVoteGate

/-! §19.7 → §17.2. Close the circular-looking dependency
at first Process. Only earlier votes were used to reach a
given read. Every transfer used in the proof of that read
is already complete before the first Process column. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}

def Colonies (v : Literal p m) (d : Seed s) :=
  ∀ x (h : Turn.seat s.next x = 0), ∃ y, TwoReads v d h y

private theorem baseSeat (s : Level) (x : ℤ) :
    Turn.seat s (x-Turn.seat s x) = 0 := by
  unfold Turn.seat
  rw [Int.sub_emod,Int.emod_emod,sub_self,Int.zero_emod]

private theorem reached {x : ℤ} {k t : ℕ} (h : t+1 < 132*(s.U+s.process))
    (a : t+1 = Turn.arrival s (Turn.seat s x) k) : reachable s t := by
  have u := Turn.inside s x
  have g := sides s (Turn.seat s x) u
  have y : k = 0 := by
    by_contra off
    have f := Nat.le_mul_of_pos_right s.U (Nat.pos_of_ne_zero off)
    unfold Turn.arrival at a
    omega
  rw [Turn.arrival,y,Nat.mul_zero,zero_add] at a
  unfold skew at g
  unfold reachable finalBound
  omega

namespace Colonies
variable (h : Colonies v d)
include h

theorem absolute (T : ℕ) (time : T < 132*(s.next.U+s.next.process)) :
    Turn.Powered.Sound d.paint (d.line v T) (d.base+T) := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    cases T with
    | zero => exact d.initialSound v
    | succ i =>
      have prev := ih i (by omega) (by omega)
      apply prev.proceed (extra m) (suffix m) v.spare (d.coins (i+1))
      intro x k arrived
      have queue : d.intact v i := fun t l => (ih t (by omega) (by omega)).clock
      have e := toArrival s.next d.period (Turn.inside s.next x) time arrived
      have legal := reached (x:=x) time e
      obtain ⟨y,pair⟩ := h _ (baseSeat s.next x)
      have ans := pair.present legal queue (i := Turn.seat s.next x) (Turn.inside _ x)
      rw [sub_add_cancel] at ans
      exact ans

/-- Relative time becomes exact only once the initial wave has elapsed. -/
theorem sound (T : ℕ) (time : T < 132*(s.next.U+s.next.process)) (lo : 65*s.next.Q ≤ T) :
    Turn.Powered.Sound d.paint (d.line v T) T :=
  contemporaneous (h.absolute T time) lo

theorem original (zero : d.base = 0) (T : ℕ) (time : T < 132*(s.next.U+s.next.process)) :
    Turn.Powered.Sound d.paint (d.line v T) T := by
  have e := h.absolute T time
  rw [zero,zero_add] at e
  exact e

end Colonies
end
end Gacs.Paper.Uniform.Live.Desk.Wave


