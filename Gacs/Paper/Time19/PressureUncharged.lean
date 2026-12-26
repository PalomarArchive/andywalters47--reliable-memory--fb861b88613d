module

public import Gacs.Paper.Time19.PressureRimGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c z : ℤ} {i k : Address e.j.s} {a b q t u : Time} {r : Bool}

theorem paidBack (seed : Seeded) (ok : Ordered e c b) (st : stands e c i a)
    (still : ∀ q ∈ Set.Icc a b, charged (atCol e.j c i.val q)) :
    ∀ n : ℕ, ∀ t ≤ b, a+(n:Time)*(2*e.j.s.high) ≤ t →
      n+Fourteen.left (col e.j c i.val t).death ≤ 2*p₁+1 := by
  intro n
  induction n with
  | zero =>
    intro t _ _
    rw [zero_add]
    exact (Fourteen.range _ (by decide : 0 < p₁)).2
  | succ n ih =>
    intro t tb price
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at price
    have start : a ≤ t := le_self_add.trans (le_self_add.trans price)
    have cur := ok.clear.stay seed ok.cap st start tb
    obtain ⟨q,qt,_,lag,_,act,_⟩ := recentRead seed (tb.trans ok.cap) (ok.clear.earlier tb) cur
    have cost := (lt_of_add_lt_add_right (price.trans_lt lag)).le
    have aq := le_self_add.trans cost
    have qb := qt.le.trans tb
    have old := ok.clear.stay seed ok.cap st aq qb
    have bill := (act.survivor (by change (col e.j c i.val q).kind.live;rw [old.on];decide)
      (by rw [cur.on];decide)).1
    rw [timerOut,ite_eq_left (still q ⟨aq,qb⟩)] at bill
    have down : Fourteen.left (col e.j c i.val q).death =
        Fourteen.left (col e.j c i.val t).death + 1 := Fourteen.drops _ (by decide) bill
    have bound := ih q qb cost
    omega

theorem uncharged : Uncharged := by
  intro seed g e c b ok i a st span
  by_contra! still
  have bill := paidBack seed ok st still 265 b le_rfl (by
    convert span using 1
    norm_num
    ring)
  have positive := (Fourteen.range (col e.j c i.val b).death (by decide)).1
  simp only [show p₁ = 132 by rfl] at bill
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
