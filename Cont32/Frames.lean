module

public import Cont32.Upper

@[expose] public section

#carry Gacs.Paper.Twelve.Level.low Gacs.Paper.Twelve.Level.high Gacs.Paper.Eleven.ordered Gacs.Paper.Nineteen.decoded_grid Gacs.Paper.SelfOrg.hist Gacs.Paper.Frontier.Time19.band
  Gacs.Paper.Lift21.agrees

/-! Facts about level zero of the machine, on any ground. -/
namespace Moved.Gacs.Paper.Twelve
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Twelve
noncomputable section
variable (G : Ground) (s : Level)
theorem limits : s.next.B = s.Q * s.B ∧ 0 < s.B ∧
    0 < Carried.Gacs.Paper.Twelve.Level.low G s ∧ Carried.Gacs.Paper.Twelve.Level.low G s ≤ Carried.Gacs.Paper.Twelve.Level.high G s ∧
    2*Carried.Gacs.Paper.Twelve.Level.high G s ≤ 3*Carried.Gacs.Paper.Twelve.Level.low G s := by
  obtain ⟨b,t,_⟩ := Eleven.scales_pos G s.plan.large s.n
  have l : 2 * Eleven.upper G s.plan.R s.n ≤ 3 * Eleven.lower G s.plan.R s.n := by
    have := Eleven.Layout.tight G s.plan s.n
    omega
  refine ⟨Nat.mul_comm _ _,b,?_,?_,?_⟩ <;> unfold Carried.Gacs.Paper.Twelve.Level.low
  · exact_mod_cast t
  · unfold Carried.Gacs.Paper.Twelve.Level.high
    exact_mod_cast Eleven.ordered G s.plan.large s.n
  · unfold Carried.Gacs.Paper.Twelve.Level.high
    exact_mod_cast l
end
end Moved.Gacs.Paper.Twelve

#carry Gacs.Paper.Nineteen.scheme

namespace Moved.Gacs.Paper.Nineteen
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg
noncomputable section
variable (G : Ground) {b : Bottom} (q : _root_.Gacs.Paper.Nineteen.Scheme b) (w : SelfOrg.Sample G b)

theorem grid (n : ℕ) : discrete
    (Carried.Gacs.Paper.SelfOrg.hist G (Carried.Gacs.Paper.Nineteen.scheme G q) n w) := by
  induction n with
  | zero => exact G.grid b.tr w
  | succ n ih =>
    change discrete (Carried.Gacs.Paper.Nineteen.decoded G (q.read n) (Carried.Gacs.Paper.SelfOrg.hist G (Carried.Gacs.Paper.Nineteen.scheme G q) n w))
    exact Carried.Gacs.Paper.Nineteen.decoded_grid G (q.read n) _ ih
end
end Moved.Gacs.Paper.Nineteen

namespace Moved.Gacs.Paper.Frontier.Time19
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven
noncomputable section
variable (G : Ground) (f : Layout) (n : ℕ)

theorem costs : Ten.radius G (Eleven.scales G f.large) n ≤ 6 * (B f.R n:ℤ) ∧
    Ten.future G (Eleven.scales G f.large) n ≤ 6 * (Eleven.upper G f.R n:ℝ) := by
  induction n with
  | zero => constructor <;> simp [Ten.radius,Ten.future,B]
  | succ n ih =>
    have bs : 23 * B f.R n ≤ B f.R (n+1) := (Eleven.step G f.large n).bigW
    have ht : 23 * (Eleven.upper G f.R n:ℝ) ≤ Eleven.upper G f.R (n+1) := (Eleven.step G f.large n).bigH
    change Ten.radius G (Eleven.scales G f.large) n + 5*(B f.R (n+1):ℤ) + 15*(B f.R n:ℤ) ≤ _ ∧
      Ten.future G (Eleven.scales G f.large) n + 5*(Eleven.upper G f.R (n+1):ℝ) + 15*(Eleven.upper G f.R n:ℝ) ≤ _
    constructor
    · omega
    linarith [ih.2,Nat.cast_nonneg (α:=ℝ) (Eleven.upper G f.R n)]

variable {b : Bottom} (w v : SelfOrg.Sample G b) {x : ℤ} {t d : Time}
theorem floorZero (bound : t ≤ d)
    (eq : Carried.Gacs.Paper.Lift21.agrees G (_root_.Gacs.Paper.Frontier.Time19.band b.plan 0 x) d w v) :
    Ten.mark G b.tr w x t = Ten.mark G b.tr v x t := by
  refine G.look b.tr w v x t fun n l y a c => eq n (l.trans (Nat.floor_mono bound)) y ?_
  rw [_root_.Gacs.Paper.Frontier.Time19.band,Finset.mem_Icc,B]
  constructor <;> omega
end
end Moved.Gacs.Paper.Frontier.Time19
