module

public import Door22.Line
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time}
  {i k g n m : ℕ} {x y z O : ℤ} {c : Bool} {r : Rims j.s}

/-- Choose a foreign coordinate at the home endpoint. For the right
orientation the target site is the last integer in the endpoint body. -/
theorem door_floor {B Q : ℕ} (pos : (0:ℤ) < B) (enter : O ≤ x)
    (exit : x < O+(Q:ℤ)*B) :
    ∃ n : ℕ, n < Q ∧ O+(n:ℤ)*B ≤ x ∧ x < O+(n:ℤ)*B+B := by
  have lower := Int.ediv_nonneg (by omega : 0 ≤ x-O) pos.le
  have upper : (x-O)/B < Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  have lo := Int.emod_nonneg (x-O) pos.ne'
  have hi := Int.emod_lt_of_pos (x-O) pos
  have split := Int.mul_ediv_add_emod (x-O) B
  rw [mul_comm] at split
  refine ⟨((x-O)/B).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg lower]
  omega

/-- Discreteness turns strict proximity to the outer edge into a
non-strict bound on the integer pitch. -/
private theorem pitch_bound {B l h : ℤ} (pos : 0 < B) (dist : l*B < h*B+B) : l ≤ h := by
  by_contra! bad
  have u := mul_le_mul_of_nonneg_right (show h+1 ≤ l by omega) pos.le
  rw [add_mul,one_mul] at u
  omega

def DoorSite (e : j.RecoveryWindow) (r : Rims j.s) (O x : ℤ) (c : Bool) : Prop :=
  ∃ n g m k lo hi, DoorBank e r O c n g k lo hi ∧ g ≤ m ∧ m ≤ 22 ∧ xDoor j.s O c n m = x

theorem DoorLine.reached (l : DoorLine e O c n g) (occ : hosted j.A O x t)
    (near : |x-(O+(n:ℤ)*j.s.B)| ≤ 22*(j.s.B:ℤ))
    (past : if c then x < xDoor j.s O c n g+j.s.B else xDoor j.s O c n g < x+j.s.B) :
    (O ≤ xDoor j.s O c n g ∧ xDoor j.s O c n g ≤ O+((j.s.Q:ℤ)-1)*j.s.B) ∧
    ∃ m, g ≤ m ∧ m ≤ 22 ∧ xDoor j.s O c n m = x := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on := l.on
  have width : (0:ℤ) < j.s.Q := by omega
  let i := index (atCell j.A ⟨x,t⟩).toHead
  have lo : 0 ≤ i := Int.emod_nonneg _ width.ne'
  have hi : i < j.s.Q := Int.emod_lt_of_pos _ width
  have eq : x-i*j.s.B = O := occ.2
  have sup (z : ℤ) (lo : 0 ≤ z) (hi : z < j.s.Q) :
      0 ≤ z*j.s.B ∧ z*j.s.B ≤ ((j.s.Q:ℤ)-1)*j.s.B := by
    have t := mul_nonneg lo pos.le
    have u := mul_le_mul_of_nonneg_right (show z ≤ (j.s.Q:ℤ)-1 by omega) pos.le
    omega
  rw [abs_le] at near
  cases c
  · simp [xDoor,sign] at past ⊢
    have enough : (n:ℤ)+g ≤ i := pitch_bound pos (by omega)
    have end₀ : i ≤ (n:ℤ)+22 := pitch_bound pos (by rw [add_mul];omega)
    refine ⟨sup ((n:ℤ)+g) (by omega) (by omega), (i-n).toNat, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega),show (n:ℤ)+(i-n)=i by ring]
    omega
  simp [xDoor,sign] at past ⊢
  have enough : i ≤ (n:ℤ)-g := pitch_bound pos (by omega)
  have end₀ : (n:ℤ)-22 ≤ i := pitch_bound pos (by rw [sub_mul];omega)
  refine ⟨sup ((n:ℤ)-g) (by omega) (by omega), ((n:ℤ)-i).toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega),show (n:ℤ)-(n-i)=i by ring]
  omega

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

