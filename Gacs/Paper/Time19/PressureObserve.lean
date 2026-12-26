module

public import Gacs.Paper.Time19.PressureChoose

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

theorem readsAt (after : a ≤ t) (byThen : t+j.s.high ≤ b)
    (stamp : switch j.h y t) (on : j.present y t) :
    ∃ u v, t < u ∧ u < v ∧ v ≤ t+j.s.high ∧ switch j.h y v ∧
      (sight j y u).center.2 = j.data y t ∧ Backed (sight j y u) r L ∧
      Follows (sight j y u) (j.data y v) := by
  obtain ⟨v,next,up⟩ := nextAt (j:=j) on (dayGuard loc safe
    ((le_self_add.trans byThen).trans w.stop))
  have byStop := up.trans byThen
  have paid := dayGuard loc safe (byStop.trans w.stop)
  obtain ⟨u,lt,room,_,eq,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next on paid
  change j.h y u = j.h y t at eq
  have h : u < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos
    positivity : 0 < j.M.P.lower/4)).trans_le room
  have before := h.trans_le byStop
  refine ⟨u,v,lt,h,up,next.2.1,?_,w.reads u (after.trans_lt lt) before ?_,
    j.physical _ _ _ act⟩
  · change (j.cell (j.h y u)).2 = (j.cell (j.h y t)).2
    rw [eq]
  rintro ⟨d,q,g,f,k,m⟩
  exact no ⟨d,q,g,f,k.trans before.le,m⟩

theorem awake (after : a ≤ t) (byThen : t+j.s.high ≤ b)
    (stamp : switch j.h y t) (old : (j.data y t).kind = .latent) : False := by
  have on : j.present y t := (p.present _ _).mpr (old.trans_ne (by decide : Kind.latent ≠ .vac))
  obtain ⟨u,v,lt,h,up,_,eq,reads,act⟩ := w.readsAt loc safe no after byThen stamp on
  have k : (sight j y u).center.2.kind = .latent := by rw [eq,old]
  exact no ⟨u,v,after.trans_lt lt,h,up.trans byThen,k,reads.install act k⟩

end Window

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
