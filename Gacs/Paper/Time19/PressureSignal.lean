module

public import Gacs.Paper.Time19.PressurePort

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
variable {s : Level} {i : Input (Control.S s)} {r : Bool} {L : ℕ}
  {a b : Sprout s} {d : D s}

theorem sends (step : Follows i d) (go : germWants i.center.2.sprout r)
    (live : d.kind.live) : d.sprout.wish r = .germ ∧ d.core.val.creating r = true := by
  have old : i.center.2.kind = .germ := go.1
  have ward : i.center.2.kind.live := by rw [old];decide
  have h : wishStep i r = .germ := by
    rw [Series.localWish (.inl old),ite_eq_left go]
  have o : onFace i r = true := by simp [onFace,h,Kind.live]
  obtain ⟨x,eq⟩ := step.on live.1
  rw [eq,put_sprout,put_core]
  constructor
  · change (if wishStep i r = .member ∧ _ then .latent else wishStep i r) = .germ
    exact (ite_eq_right (fun z => Kind.noConfusion (h.symm.trans z.1))).trans h
  change (if i.center.2.kind.live then onFace i else _) r = true
  rw [ite_eq_left ward]
  exact o

/-- A germ shows its own color from its first call on. -/
theorem sends_ink (step : Follows i d) (old : i.center.2.kind ≠ .member) (on : d.kind = .germ) :
    d.raise = d.core.val.color := by
  obtain ⟨x,eq⟩ := step.on (by rw [on];decide)
  have k : (change i).kind = .germ := step.kind.symm.trans on
  have same (e : D s) : (put e x).raise = e.raise ∧ (put e x).core = e.core := by unfold put; split <;> exact ⟨rfl,rfl⟩
  rw [eq,(same _).1,(same _).2]
  change (if i.center.2.kind = .member then (freezeStep i).rise
      else if (change i).kind = .germ then (change i).core.val.color else false) = (change i).core.val.color
  rw [ite_eq_right old,ite_eq_left k]

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}
namespace Stand
variable (w : Stand j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
  (pitch : inner p.plan j.n x (donor j y r))
include w loc pitch

theorem posts (fromDay : a+2*j.s.high ≤ t) (byThen : t ≤ b) :
    (tip j y r t).wish (!r) = .germ ∧
      (j.data (donor j y r) t).core.val.creating (!r) = true := by
  let z := donor j y r
  have ready : Fourteen.up j.M j.h z t := by
    intro u before near
    have early : a ≤ u := by
      apply le_of_add_le_add_right (a:=j.s.high)
      exact (add_le_add_right (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2)) _).trans
        (fromDay.trans near)
    exact (w.heads u ⟨early,before.trans byThen⟩).on
  have paid : Fourteen.observed j.M j.h z t :=
    fun _ before _ => dayGuard loc pitch (before.trans (byThen.trans w.endAt))
  have length : j.M.P.upper ≤ t :=
    le_trans (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2))
      (le_add_self.trans fromDay)
  obtain ⟨u,low,late,act⟩ := Fourteen.last_read j.ok.2 j.ground.regular.right
    j.ground.regular.finite ready paid length
  have from₀ : a ≤ u := (lt_of_add_lt_add_right (fromDay.trans_lt late)).le
  exact sends (j.physical _ _ _ act) (w.heads u ⟨from₀,le_self_add.trans
    (low.trans byThen)⟩).bids (w.heads t ⟨le_self_add.trans fromDay,byThen⟩).live

end Stand
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
