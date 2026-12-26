module

public import Door22.Pin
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

def xDoor (s : Level) (O : ℤ) (c : Bool) (n m : ℕ) :=
  O+((n:ℤ)-(m:ℤ)*sign c)*s.B

/-- A foreign lattice at the left or right endpoint. The hit separation
is recorded with the true fractional margins on the two sides. -/
structure DoorLine (e : j.RecoveryWindow) (O : ℤ) (c : Bool) (n g : ℕ) : Prop where
  diff : e.y ≠ O
  on : n < j.s.Q
  low : 4 ≤ g
  high : g ≤ 21
  close : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ)
  gap : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
    if c then 10*xDoor j.s O c n g+71*j.s.B < 10*z
    else 10*z+61*j.s.B < 10*xDoor j.s O c n g

/-- The 21-pitch pen, its protected inner neighbor and its outer cut.
The cut must remain inside the overlapping colony for the pen to be needed. -/
structure DoorBank (e : j.RecoveryWindow) (r : Rims j.s) (O : ℤ) (c : Bool)
    (n g k : ℕ) (lo hi : ℤ) : Prop where
  line : DoorLine e O c n g
  host : O ≤ xDoor j.s O c n g ∧ xDoor j.s O c n g ≤ O+((j.s.Q:ℤ)-1)*j.s.B
  face : flank (j:=j) r k
  low : e.y-21*(j.s.B:ℤ) ≤ lo
  high : hi ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B
  span : hi = lo+21*(j.s.B:ℤ)
  protectedAt : if c then hi = Nineteen.place j.s e.y k-j.s.B+1
    else lo = Nineteen.place j.s e.y k+j.s.B
  cut : if c then xDoor j.s O c n g < lo ∧ lo ≤ xDoor j.s O c n g+j.s.B
    else hi ≤ xDoor j.s O c n g ∧ xDoor j.s O c n g < hi+j.s.B

theorem door_next (j : Stage p d) (O : ℤ) (c : Bool) (n m : ℕ) :
    xDoor j.s O c n (m+1) = xDoor j.s O c n m - sign c * j.s.B := by
  unfold xDoor
  push_cast
  ring

theorem door_in (j : Stage p d) (O : ℤ) (c : Bool) (n m : ℕ) :
    Gap15.near j.A (xDoor j.s O c n (m+1)) c = xDoor j.s O c n m := by
  rw [door_next j]
  change Ten.shift _ _ j.s.B = _
  cases c <;> simp [Ten.shift,sign]

theorem door_out (j : Stage p d) (O : ℤ) (c : Bool) (n m : ℕ) :
    Gap15.near j.A (xDoor j.s O c n m) (!c) = xDoor j.s O c n (m+1) := by
  rw [door_next j]
  change Ten.shift _ _ j.s.B = _
  cases c <;> simp [Ten.shift,sign]

namespace DoorLine
variable (d₀ : DoorLine e O c n g)
include d₀

theorem along (small : m ≤ 108) :
    |xDoor j.s O c n m-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 109*(j.s.B:ℤ) := by
  have near := d₀.close
  rw [abs_lt] at near
  have lo : 0 ≤ (m:ℤ)*j.s.B := by positivity
  have hi : (m:ℤ)*j.s.B ≤ 108*j.s.B := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [abs_le]
  change _ < _ ∧ _ < _ at near
  unfold Nineteen.place at *
  unfold xDoor
  rw [sub_mul]
  cases c <;> simp [sign] at near ⊢ <;> omega

theorem safe (first : g ≤ m) (h : hitAt j.s j.L j.h e.y e.a false z s) :
    6*(j.s.B:ℤ) < (z-xDoor j.s O c n m)*sign c := by
  have sep := d₀.gap z s h
  have more : (g:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  unfold xDoor at sep ⊢
  simp only [sub_mul] at sep ⊢
  cases c <;> simp [sign] at sep ⊢ <;> omega

theorem free (first : g ≤ m+3) (h : hitAt j.s j.L j.h e.y e.a false z s) :
    z ∉ Ten.I j.s.B (xDoor j.s O c n m) true := by
  intro bad
  have sep := d₀.gap z s h
  have more : (g:ℤ)*j.s.B ≤ ((m:ℤ)+3)*j.s.B := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [add_mul] at more
  rw [Ten.in_I] at bad
  unfold xDoor at sep bad
  simp only [sub_mul] at sep bad
  cases c <;> simp [sign] at sep bad <;> omega

theorem beside (first : g ≤ m+2) (way : Bool) (h : hitAt j.s j.L j.h e.y e.a false z s) :
    z ∉ Ten.I j.s.B (Gap15.near j.A (xDoor j.s O c n m) way) true := by
  by_cases k : way = c
  · obtain ⟨m,rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by have := d₀.low; omega⟩
    rw [k,door_in]
    exact d₀.free (by omega) h
  have dr : way = !c := by cases c <;> cases way <;> simp_all
  rw [dr,door_out]
  exact d₀.free (by omega) h
end DoorLine

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

