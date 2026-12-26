module

public import Gacs.Paper.Frontier.CallerAll
public import Gacs.Paper.Frontier.Letters
public import Gacs.Paper.Frontier.Toll

/-! §13.3 → §19.12. An observed member staying a member on a cold call either holds age, advances by one, or wraps from the last age. This includes an outstanding march timer at the start of the column. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Fourteen
theorem motion {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (old : i.center.2.kind = .member)
    (now : z.kind = .member) (free : (Control.cells i).center.frozen.val = 0) :
    let a := i.center.2.repair.age.val
    let b := z.repair.age.val
    (b = a ∨ b = a+1) ∨ (a = s.U-1 ∧ b = 0) := by
  dsimp only
  rcases cold_price step old now free with ⟨h,⟨k,_⟩|⟨k,_⟩⟩ | ⟨age,_⟩
  · exact .inl (.inl (congrArg Fin.val k))
  · exact .inr ⟨h,k⟩
  left
  rw [←age]
  generalize e : Control.cells i = c
  have a : i.center.2.repair.age = c.center.age := by rw [←e]; rfl
  rw [a]
  simp only [shoulderMarch,march]
  split
  · rename_i g
    exact .inr (plus_age g.2.2.1).1
  exact .inl rfl

open Live.Parity
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def currentRail (x : j.L.S) (b : Bool) :=
  let d := (j.cell x).2.core.val.age.val
  (bank a.frame j.n x).narrow (Slot.box (if d < j.s.compute then Slot.util else Slot.hold) b)

theorem transit {x y : j.L.S} (act : Ten.allowed j.M.L j.M.Tr x y)
    (live : (j.cell x).2.kind = .member) (stay : (j.cell y).2.kind = .member)
    (free : (j.cell x).2.core.val.frozen.val = 0)
    (early : Systematic.Rest.idleAge j.s (j.cell x).2.core.val.age.val)
    (late : Systematic.Rest.idleAge j.s (j.cell y).2.core.val.age.val)
    (b : Bool) : currentRail a j y b = currentRail a j x b := by
  obtain ⟨u,d,h⟩ := j.side act
  have m : ((j.cell y).2.core.val.age.val = (j.cell x).2.core.val.age.val ∨
        (j.cell y).2.core.val.age.val = (j.cell x).2.core.val.age.val + 1) ∨
      ((j.cell x).2.core.val.age.val = j.s.U-1 ∧ (j.cell y).2.core.val.age.val = 0) :=
    motion h live stay free
  have q := stages j.s
  have e := (rails a j act (by rw [stay]; decide)).idle live early
  unfold Systematic.Rest.idleAge at early late
  dsimp only [currentRail]
  rcases m with hm | ⟨k,l⟩
  · have r := e (by omega) b
    split_ifs <;> first | exact r.1 | exact r.2 | omega
  rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  exact loaded a j act live stay free k l b


end
end Gacs.Paper.Frontier.Caller

