module

public import Finish.Shift
public import Gacs.Paper.S17.TipPressure

/-! CLAUDE_1, 23 December 2026. §17.2. Without a pulse a member's clock never turns back, so its reading rises
by at most one per write at every age, the turnover included. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
open Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical
variable [z : Shift] {s : Level}

theorem on_step {x y : Age s} (low : 0 ≤ Fourteen.offset x y) (high : Fourteen.offset x y ≤ 1) :
    y.on ≤ x.on+1 := by
  rcases on_upper (abs_le.mpr ⟨by omega,high⟩) with q|q
  · exact q
  have wrong := (cut_offset (x:=y.shown) (y:=x.shown) q.2 q.1).2
  rw [shown_offset] at wrong
  omega

theorem flank_ageOn {w : Ten.Input (Control.S s)} {z : Control.D s}
    (l : w.center.2.kind = .member) (m : z.kind = .member)
    (idle : ¬Seventeen.moves (Control.pulseRead w) w.center.2.depth)
    (h : Control.Follows w z) :
    z.repair.age.on ≤ w.center.2.repair.age.on+1 := by
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨cut,_,e⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    change z.repair.age.on ≤ (Control.cells w).center.age.on+1
    rw [age,Control.ageOut]
    split
    · rw [Control.rephase,ite_eq_right idle]
      omega
    rw [Control.movement,Control.marchStep_eq]
    have a := march_amount (Control.cells w) w.center.2.marchWait
    exact on_step a.2.1 a.2.2
  rw [e] at age
  change z.repair.age = Control.zeroAge s at age
  have one := (cut_offset (x:=(Control.cells w).center.age) (y:=Control.zeroAge s) cut.1 rfl).1
  change z.repair.age.on ≤ (Control.cells w).center.age.on+1
  rw [age]
  exact on_step (by rw [one]; decide) one.le

end Gacs.Paper.Frontier
