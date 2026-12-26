module

public import Gacs.Paper.Uniform.LiveReturnDrawer

/-! §19.11. The five consecutive pieces of a single paid
pass. All dates below are relative to that pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def startArgs (u : Visit) := u.gap + u.s.Q
def beforePost (u : Visit) := startArgs u + 4*u.code
def posting (u : Visit) := 60*u.s.Q + 2*u.code
def afterPost (u : Visit) := beforePost u + posting u
def beforeRead (u : Visit) := afterPost u + u.drawers
def fetching (u : Visit) := 20*u.s.Q + 2*u.code
def afterRead (u : Visit) := beforeRead u + fetching u

theorem priced (u : Visit) : u.passCost = afterRead u + u.code := by
  unfold Visit.passCost afterRead beforeRead afterPost beforePost startArgs posting fetching
  omega

theorem positive (u : Visit) : 0 < u.passCost := by
  rw [priced]
  have := lengthCode u
  omega

variable (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ) (r : ℕ)

theorem atStart (a : t < beforePost u) :
    u.pass c r t =
      if t < startArgs u then
        if t < u.gap then blank else assign overlay
      else
        let j := t - startArgs u
        let i := j / u.code
        if i == 3 then u.comp true markedSlot resultSlot (j%u.code)
        else u.comp true (if i == 1 then Slot.util else Slot.retrieved (i == 2))
            (Slot.arg i) (j%u.code) := by
  unfold beforePost at a
  unfold Visit.pass
  dsimp only
  by_cases e : t < u.gap
  · rw [ite_eq_left e,ite_eq_left (show t < startArgs u by unfold startArgs;omega),ite_eq_left e]
  rw [ite_eq_right e,ite_eq_right e]
  have eq : t - u.gap - u.s.Q = t - startArgs u := by unfold startArgs;omega
  rw [eq,ite_eq_left (show t - startArgs u < 4*u.code by have := lengthCode u;omega)]
  rfl

theorem taken (b : t < u.code) :
    u.pass c r (startArgs u + u.code + t) = u.comp true Slot.util (Slot.arg 1) t := by
  rw [atStart _ _ _ (by unfold beforePost;omega),ite_eq_right (by omega)]
  have div : (u.code+t)/u.code = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [show startArgs u + u.code + t - startArgs u = u.code+t by omega]
  dsimp only
  rw [div,Nat.add_comm u.code t,Nat.add_mod_right,Nat.mod_eq_of_lt b]
  rfl

theorem atPost (b : t < posting u) :
    u.pass c r (beforePost u+t) = u.stage c t := by
  unfold posting at b
  unfold Visit.pass beforePost startArgs
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)

theorem atDrawers (b : t < u.drawers) :
    u.pass c r (afterPost u+t) = u.fillBank c t := by
  unfold Visit.pass afterPost posting beforePost startArgs
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)

theorem atRead (b : t < fetching u) :
    u.pass c r (beforeRead u+t) = u.readBack c r t := by
  unfold fetching at b
  unfold Visit.pass beforeRead afterPost posting beforePost startArgs
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)

theorem atMark (t : ℕ) :
    u.pass c r (afterRead u+t) = u.comp false resultSlot (Slot.vote r) t := by
  unfold Visit.pass afterRead beforeRead afterPost posting beforePost startArgs fetching
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
