module

public import Gacs.Paper.Uniform.BootScratch

/-! I → 19.5. The actual emitted and read-back utility
contains the two arithmetic registers, independently of the
fixed tape and the higher reserve. No grant of an abstract
local arithmetic transition is needed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (α : Type) [Fintype α]
def roomy (x : Sample) := Table.size α + (width x + width x) ≤ available x

theorem remains (x : Sample) : remaining α x < base x := Nat.mod_lt _ (positive x)
theorem small (x : Sample) : current α x < base x := Nat.mod_lt _ (positive x)

variable {α}
private theorem unpack (x : Sample) (w : α) (u v a z : ℕ)
    (e : z % (Table.radix α * (base x * base x)) =
      Table.join w (pack x u v a) % (Table.radix α * (base x * base x))) :
    Table.high α z % base x = u % base x ∧
      Table.high α z / base x % base x = v % base x := by
  have t := congrArg (fun b => b / Table.radix α) e
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at t
  change Table.high α z % (base x * base x) =
    Table.high α (Table.join w (pack x u v a)) % (base x * base x) at t
  rw [Table.last] at t
  constructor
  · have h := congrArg (· % base x) t
    rwa [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,pack,
      Nat.add_mul_mod_self_left,Nat.mod_mod] at h
  have h := congrArg (· / base x) t
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,pack,
    Nat.add_mul_div_left _ _ (positive x),Nat.div_eq_of_lt (Nat.mod_lt _ (positive x)),
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_mod] at h
  exact h

theorem centered (x : Sample) : stated x.blur = stated x :=
  congrArg asNat (unchanged x (cutoff x 1) (cutoff x 0) (Nat.sub_le _ _)).symm

variable (a : Table.Program α) (r : Higher) (x : Sample) (g : Ports x)
  (h : Table.clean x) (p : (next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac) (e : roomy α x)
include h p old e

theorem values :
    let y := observe (Table.writer a (spare α r)) x g
    current α y = now α x % base x ∧ remaining α y = later α x % base x := by
  have w := Table.written (Table.writer a (spare α r)) x h p old e
  rw [pow_add,pow_add] at w
  have q : now α x.blur = now α x := by
    unfold now
    rw [centered]
    rfl
  have k := unpack x (a.field x.blur) (now α x.blur) (later α x.blur)
    (r.rest x.blur) _ w
  rw [q] at k
  exact k

theorem begin_shift (t : early x) (b : stated x < base x) (j : atDigit x < base x) :
    let y := observe (Table.writer a (spare α r)) x g
    current α y = stated x ∧ remaining α y = atDigit x := by
  have k := values a r x g h p old e
  rw [now,later,ite_eq_left t,ite_eq_left t,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt j] at k
  exact k

theorem count_down (t : ¬early x) :
    let y := observe (Table.writer a (spare α r)) x g
    current α y = (if remaining α x = 0 then current α x else current α x / 2) ∧
      remaining α y = remaining α x - 1 := by
  have k := values a r x g h p old e
  have b := small α x
  have j := remains α x
  rw [now,later,ite_eq_right t,ite_eq_right t,Nat.mod_eq_of_lt (by split <;> omega),
    Nat.mod_eq_of_lt (by omega)] at k
  exact k

end
end Gacs.Paper.Uniform.Template.Boot
