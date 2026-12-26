module

public import Door22.Pitch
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

set_option maxHeartbeats 1000000 in
theorem site_left (size : 1000 ≤ j.s.Q) (one : 1 ≤ r.R) (short : r.R ≤ 18)
    (strike : e.scar (r.R-1)) (lt : O < e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (low : e.y-22*(j.s.B:ℤ) ≤ x) (high : x ≤ e.y+((r.R:ℤ)-22)*j.s.B)
    (occ : hosted j.A O x t) : DoorSite e r O x true := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have max₀ : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  have min₀ : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  have width : (r.R:ℤ)*j.s.B ≤ 18*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  obtain ⟨n,on,below,above⟩ := door_floor pos lt.le over
  let g := 22-r.R
  have gg : (g:ℤ) = 22-r.R := by unfold g; omega
  have cut : xDoor j.s O true n g = O+(n:ℤ)*j.s.B+(r.R:ℤ)*j.s.B-22*j.s.B := by
    unfold xDoor
    rw [gg]
    simp [sign]
    ring
  have l : DoorLine e O true n g := by
    refine ⟨lt.ne',on,by omega,by omega,?_,?_⟩
    · simp only [ite_true,Nineteen.place,Nat.cast_zero,zero_mul,add_zero,abs_lt]
      omega
    intro z u hit
    obtain ⟨y,w,bad,loc⟩ := strike
    have gap := GTargets.hit_twelve e bad hit
    rw [abs_lt] at gap
    rw [Ten.in_I] at loc
    simp only [ite_true,Nineteen.place] at loc
    rw [Nat.cast_sub one,Nat.cast_one,sub_mul,one_mul] at loc
    simp only [ite_true,cut]
    omega
  rw [sub_mul] at high
  obtain ⟨host,m,first,last,eq⟩ := l.reached occ (by rw [abs_le]; omega) (by simp only [ite_true,cut];omega)
  refine ⟨n,g,m,r.R,e.y+(r.R:ℤ)*j.s.B-22*j.s.B+1,e.y+(r.R:ℤ)*j.s.B-j.s.B+1,
    ⟨l,host,⟨by omega,.inr le_rfl⟩,by omega,by rw [add_mul];omega,by ring,?_,?_⟩,first,last,eq⟩
  · simp only [ite_true,Nineteen.place]
  simp only [ite_true,cut]
  omega

set_option maxHeartbeats 1000000 in
theorem site_right (size : 1000 ≤ j.s.Q) (one : r.L < j.s.Q)
    (short : j.s.Q ≤ r.L+18) (strike : e.scar r.L)
    (lt : e.y < O) (over : O < e.y+(j.s.Q:ℤ)*j.s.B)
    (low : e.y+((r.L:ℤ)+21)*j.s.B ≤ x) (high : x ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B)
    (occ : hosted j.A O x t) : DoorSite e r O x false := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have max₀ : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  have min₀ : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  have width : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+18)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul,one_mul] at min₀
  rw [add_mul] at low high width
  obtain ⟨n,on,below,above⟩ := door_floor (O:=O) (x:=e.y+(j.s.Q:ℤ)*j.s.B-1) (Q:=j.s.Q)
    pos (by omega) (by omega)
  let g := 22-(j.s.Q-r.L)
  have gg : (g:ℤ) = 22-(j.s.Q:ℤ)+r.L := by unfold g; omega
  have cut : xDoor j.s O false n g = O+(n:ℤ)*j.s.B+(r.L:ℤ)*j.s.B+22*j.s.B-(j.s.Q:ℤ)*j.s.B := by
    unfold xDoor
    rw [gg]
    simp [sign]
    ring
  have l : DoorLine e O false n g := by
    refine ⟨lt.ne,on,by omega,by omega,?_,?_⟩
    · simp only [Bool.false_eq_true,ite_false,Nineteen.place,abs_lt]
      rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul]
      omega
    intro z u hit
    obtain ⟨y,w,bad,loc⟩ := strike
    have gap := GTargets.hit_twelve e bad hit
    rw [abs_lt] at gap
    rw [Ten.in_I] at loc
    simp only [ite_true,Nineteen.place] at loc
    simp only [Bool.false_eq_true,ite_false,cut]
    omega
  obtain ⟨host,m,first,last,eq⟩ := l.reached occ (by rw [abs_le]; omega)
    (by simp only [Bool.false_eq_true,ite_false,cut];omega)
  refine ⟨n,g,m,r.L-1,e.y+(r.L:ℤ)*j.s.B,e.y+(r.L:ℤ)*j.s.B+21*j.s.B,
    ⟨l,host,⟨by omega,.inl (by omega)⟩,by omega,by rw [add_mul];omega,rfl,?_,?_⟩,first,last,eq⟩
  · simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ r.L),Nat.cast_one,sub_mul,one_mul]
    ring
  simp only [Bool.false_eq_true,ite_false,cut]
  omega

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

