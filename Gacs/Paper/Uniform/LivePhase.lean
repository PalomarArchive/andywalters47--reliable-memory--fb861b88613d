module

public import Gacs.Paper.Uniform.LiveWave
public import Gacs.Paper.Gap15.CycleGate

/-! §§13,19. The unwrapped wave at an integer number of work periods is still returning from the old age near its edges. Before the next Process, the new decision is never needed. Once all columns have paid their startup delay, the ordinary relative clock and the exact wait agree. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section


def epoch (s : Level) (n : ℕ) := 132 * (s.U*n)

variable {x i : ℤ} {s : Level} {n t : ℕ}

theorem warm (h : s.compute ≤ count s i t) : 65*s.Q ≤ t := by
  have := Fabric.available s
  unfold count at h
  omega

theorem phased (a : inside s i) (n : ℕ) (lo : 65*s.Q ≤ t) :
    Turn.clockAt s i (epoch s n+t) = Turn.clockAt s i t ∧
    Turn.owed (Turn.dist s i) (epoch s n+t) = Turn.owed (Turn.dist s i) t := by
  have z := (stages s).1
  have y : 65*Turn.dist s i + 67 ≤ t := by
    unfold Turn.dist Twelve.center;unfold inside at a;omega
  have u : (epoch s n + t - 65 * Turn.dist s i) = 132*(s.U*n)+(t-65*Turn.dist s i) := by
    unfold epoch;omega
  constructor
  · unfold Turn.clockAt Turn.laps
    rw [u,Nat.mul_add_div (by decide),Nat.mul_add_mod]
  unfold Turn.owed
  rw [ite_eq_right (by omega),ite_eq_right (by omega),u,ite_eq_right (by omega),
    ite_eq_right (by omega),Nat.mul_add_mod]

theorem service (n : ℕ) (a : inside s i) (hi : t < date s i s.process) :
    Turn.clockAt s i (epoch s n+t) < s.process ∨
      s.growing ≤ Turn.clockAt s i (epoch s n+t) := by
  have h := stages s
  have u : s.growing + s.Q < s.U := by unfold Level.U Level.stop;omega
  have x := sides s i a
  unfold date skew at hi
  unfold skew at x
  unfold Turn.clockAt Turn.laps epoch
  by_cases g : 65*Turn.dist s i ≤ t
  · rw [show 132*(s.U*n)+t-65*Turn.dist s i = 132*(s.U*n)+(t-65*Turn.dist s i)
        by omega,Nat.mul_add_div (by decide),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  cases n with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,zero_add,Nat.mod_eq_of_lt (by omega)];omega
  | succ n =>
    have e : 132*(s.U*(n+1))+t-65*Turn.dist s i =
        132*(s.U*n)+(132*s.U+t-65*Turn.dist s i) := by rw [Nat.mul_succ];omega
    rw [e,Nat.mul_add_div (by decide),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega

theorem paidSince {j : ℕ} (g : date s i j ≤ t) (a : s.compute ≤ j) : 65*s.Q ≤ t := by
  have := Fabric.available s
  unfold date at g
  omega

theorem preProcess (n : ℕ) (a : inside s i) (hi : t < 132*s.process) :
    Turn.clockAt s i (epoch s n+t) ≠ s.process := by
  have h := stages s
  have u : s.process + s.Q < s.U := by
    unfold Level.U Level.stop Level.growing;omega
  have x := sides s i a
  unfold skew at x
  unfold Turn.clockAt Turn.laps epoch
  by_cases g : 65*Turn.dist s i ≤ t
  · rw [show 132*(s.U*n)+t-65*Turn.dist s i = 132*(s.U*n)+(t-65*Turn.dist s i)
        by omega,Nat.mul_add_div (by decide),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  cases n with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,zero_add,Nat.mod_eq_of_lt (by omega)];omega
  | succ n =>
    have e : 132*(s.U*(n+1))+t-65*Turn.dist s i =
        132*(s.U*n)+(132*s.U+t-65*Turn.dist s i) := by rw [Nat.mul_succ];omega
    rw [e,Nat.mul_add_div (by decide),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    omega

theorem contemporaneous {a : Upper.Sizes} {b : Bool} {z : Turn.Powered.Line s a}
    (o : Turn.Powered.Sound b z (epoch s.next n+t)) (lo : 65*s.next.Q ≤ t) :
    Turn.Powered.Sound b z t := by
  constructor
  · intro x
    have e := phased (Turn.inside s.next x) n lo
    have c := o.clock x
    exact ⟨c.here,c.site,c.age.trans e.1,c.live,c.bit,c.cold,c.phase.trans e.2,
      fun j => (c.deep j).mono (Nat.succ_le_succ (Nat.le_add_left _ _)),c.awake⟩
  intro x h
  exact o.latch x ((phased (Turn.inside s.next x) n lo).1.trans h)

theorem toArrival (s : Level) (n : ℕ) {k : ℕ} (a : inside s i)
    (h : t+1 < 132*(s.U+s.process))
    (e : epoch s n + t+1 = Turn.arrival s i k) :
    t+1 = Turn.arrival s i 0 := by
  have y := sides s i a
  have b := stages s
  have q : s.process + s.Q < s.U := by
    unfold Level.U Level.stop Level.growing;omega
  unfold Turn.arrival at *
  unfold skew at y
  unfold epoch at e
  rcases lt_trichotomy k n with l|rfl|g
  · have := Nat.mul_le_mul_left s.U l
    rw [Nat.mul_succ] at this;omega
  · rw [Nat.mul_zero];omega
  have := Nat.mul_le_mul_left s.U g
  rw [Nat.mul_succ] at this;omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

