module

public import Gacs.Paper.Time19.PressureObserve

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

namespace Window
variable (w : Window j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y) (no : ¬won j y r a b)
include w loc safe no

theorem press (fuel : ℕ) (after : a ≤ t) (byThen : t+(fuel+1:ℕ)*j.s.high ≤ b)
    (stamp : switch j.h y t) (old : (j.data y t).kind = .germ)
    (left : Fourteen.left (j.data y t).death ≤ fuel) : False := by
  induction fuel generalizing t with
  | zero =>
    have := (Fourteen.range (j.data y t).death (by decide)).1
    omega
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (((n+1:ℕ):Time)*j.s.high),←add_assoc] at byThen
    have soon : t+j.s.high ≤ b := le_self_add.trans byThen
    have on : j.present y t := (p.present _ _).mpr (old.trans_ne (by decide : Kind.germ ≠ .vac))
    obtain ⟨u,v,lt,h,up,read,eq,leg,act⟩ := w.readsAt loc safe no after soon stamp on
    have k : (sight j y u).center.2.kind = .germ := by rw [eq,old]
    have advance : v+(n+1:ℕ)*j.s.high ≤ b := (add_le_add_left up _).trans byThen
    have holds := after.trans (lt.trans h).le
    have c := leg.death act k
    rw [eq] at c
    cases g : Fourteen.next (j.data y t).death with
    | none =>
      rw [g] at c
      have remain : v + j.s.high ≤ b := by
        refine le_trans ?_ advance
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_right le_add_self _
      exact w.awake loc safe no holds remain read c
    | some d =>
      rw [g] at c
      have ⟨kind,change⟩ := c
      have drop := Fourteen.drops _ (by decide) g
      exact ih holds advance read kind (by rw [change];omega)

end Window

theorem take : Take := by
  intro p δ j x y r L a b loc safe w
  by_contra no
  rcases w.kind with old|old
  · exact w.press loc safe no (2*p₁+1) le_rfl w.span w.start old
      (Fourteen.range _ (by decide)).2
  have room : a + j.s.high ≤ b := by
    refine le_trans ?_ w.span
    apply add_le_add_right
    exact le_mul_of_one_le_left' (by norm_num [responseCalls,p₁,p₀])
  exact w.awake loc safe no le_rfl room w.start old

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
