module

public import Mine.LongInput
public import Gacs.Paper.S17.Relight.ScarBand
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Width of a strike. A scar counts every pitch whose wide test is hit, two pitches past the damage
on each side. The pitches whose own narrow test is hit lie two pitches inside the scar, so a scar of
21 pitches has at most 17 of them. This does not say that the pitches outside the scar survive. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {k : ℕ} {t : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The damage meets this pitch's own narrow test. -/
def struck (e : j.RecoveryWindow) (k : ℕ) : Prop :=
  ∃ y u, hitAt j.s j.L j.h e.y e.a false y u ∧
    y ∈ Ten.I j.s.B (Nineteen.place j.s e.y k) false

/-- Both neighbours and second neighbours of a struck pitch belong to the scar. -/
theorem struck.beside (h : e.struck k) {l : ℕ} (up : l ≤ k+2) (down : k ≤ l+2) : e.scar l := by
  obtain ⟨y,u,hit,on⟩ := h
  refine ⟨y,u,hit,?_⟩
  have a : (l:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B+2*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast up) (Int.natCast_nonneg _)
  have b : (k:ℤ)*j.s.B ≤ (l:ℤ)*j.s.B+2*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast down) (Int.natCast_nonneg _)
  simp only [Ten.in_I,Nineteen.place,Bool.false_eq_true,ite_false,ite_true] at on ⊢
  omega

/-- Every struck pitch is two pitches inside an opening that holds the scar. -/
theorem struck.inside {r : Rims j.s} (cover : e.contained r) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q)
    (on : k < j.s.Q) (hit : e.struck k) : r.L+2 ≤ k ∧ k+2 < r.R := by
  constructor
  · by_contra! low
    by_cases left : k < r.L
    · exact (cover k on (.inl left)).2.1 (hit.beside (by omega) (by omega))
    by_cases right : r.R ≤ k
    · exact (cover k on (.inr right)).2.1 (hit.beside (by omega) (by omega))
    exact (cover (r.L-1) (by omega) (.inl (by omega))).2.1 (hit.beside (by omega) (by omega))
  · by_contra! high
    by_cases right : r.R ≤ k
    · exact (cover k on (.inr right)).2.1 (hit.beside (by omega) (by omega))
    by_cases left : k < r.L
    · exact (cover k on (.inl left)).2.1 (hit.beside (by omega) (by omega))
    exact (cover r.R (by omega) (.inr le_rfl)).2.1 (hit.beside (by omega) (by omega))

/-- Two struck pitches are less than 17 apart. -/
theorem struck.near {r : Rims j.s} (cover : e.contained r) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q)
    {m : ℕ} (on : k < j.s.Q) (on' : m < j.s.Q) (a : e.struck k) (b : e.struck m) : m < k+17 := by
  have p := a.inside cover l h on
  have q := b.inside cover l h on'
  have w := r.middle (by omega) (by omega)
  unfold delta at w
  omega

/-- Off the struck pitches the narrow test is clear for the whole window. -/
theorem off_struck (on : k < j.s.Q) (back : e.u ≤ t+2*j.s.high) (stop : t ≤ e.v)
    (ok : ¬e.struck k) : guard j.M j.h (Nineteen.place j.s e.y k) t false := by
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [Bool.false_eq_true,ite_false,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  apply ok
  refine ⟨z,w,?_,side⟩
  refine ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,?_,hit⟩
  refine ⟨e.early w ?_,high.trans ((add_le_add_left stop _).trans e.stop)⟩
  exact back.trans_lt ((add_lt_add_left low (2*j.s.high)).trans_eq (by ring))
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
