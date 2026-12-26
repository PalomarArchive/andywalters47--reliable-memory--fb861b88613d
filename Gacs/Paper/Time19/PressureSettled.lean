module

public import Gacs.Paper.Time19.PressureCensusGoal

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

/-- The port toward a live donor shows its letter in every color. The adjacency bit needs that the two cells fit. -/
theorem livePort_raw (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y) (stop : t ≤ byFinish p.plan j.n + 3*j.s.high)
    (head : (j.data (donor j y r) t).kind.live) (on : j.present y t) :
    ((sight j y t).side r).2 = j.data (donor j y r) t ∧
      (j.M.L.fits (j.h y t) (j.h (donor j y r) t) → (sight j y t).adjacent r = true) := by
  have heading : j.present (donor j y r) t := (p.present _ _).mpr head.1
  let i := Ten.neighborhood j.M.L j.M.B (atTime j.h t) y
  have edge : Ten.neighbor j.M.L j.M.B (atTime j.h t) y r (donor j y r) := by
    refine ⟨on,heading,?_,?_⟩
    · have := j.M.width
      cases r <;> simp [donor,Ten.shift,Ten.nearSide] <;> omega
    intro u near bad
    have pos := j.M.P.pos.trans_le j.M.P.ordered
    have active : Ten.active j.M.P.upper t t :=
      ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    apply dayGuard loc safe stop t le_rfl le_self_add t active
    refine ⟨u,(Ten.in_I (B:=j.M.B)).mpr ?_,bad⟩
    simp only [ite_true]
    cases r <;> simp only [Ten.straddles,donor,Ten.shift,Bool.false_eq_true,ite_false,ite_true]
      at near <;> omega
  have a := Ten.port_of_neighbor j.M.L (B:=j.M.B) (w:=atTime j.h t) (j.ground.regular.legal t) edge
  have atSite : i.side r = j.h (donor j y r) t := by
    change (Ten.port _ _ _ _ _).1 = _
    rw [a];rfl
  have close (fit : j.M.L.fits (j.h y t) (j.h (donor j y r) t)) : i.adjacent r = true := by
    change (Ten.port _ _ _ _ _).2 = _
    rw [a];exact decide_eq_true ⟨rfl,fit⟩
  have live : Fourteen.seenLetter j.M.L (i.side r) := by
    rw [atSite]
    exact ⟨heading,fun z => head.2 ((p.latent_iff _ _).mp z)⟩
  obtain ⟨same,adj⟩ := Fourteen.unchanged j.M.L i r on live
  refine ⟨?_,fun fit => adj.trans (close fit)⟩
  change (j.cell ((Fourteen.ports j.M.L i).side r)).2 = _
  rw [same,atSite]

variable {c i : ℤ} {f : Ends j.s}

@[simp] theorem bodyCenter (j : Stage p δ) (c : ℤ) : body j c (center j.s) = c := by
  simp [body]

theorem donorBody : donor j (body j c i) r = body j c (i+sign r) := by
  have B : j.M.B = j.s.B := rfl
  rw [donor,B]
  cases r <;> simp [body,Ten.shift,sign] <;> ring

namespace Settled
variable (w : Settled j c x f a b)
include w

theorem active (hi : i ∈ line f) (ht : t ∈ Set.Icc a b) : (col j c i t).kind.live := by
  rw [(w.shape i hi t ht).1];decide

theorem on (hi : i ∈ line f) (ht : t ∈ Set.Icc a b) : j.present (body j c i) t :=
  (p.present _ _).mpr (w.active hi ht).1

variable (loc : LocalInput j.trial p.orbit j.n x j.w)
include loc

theorem recent (hi : i ∈ line f) (fromDay : a+2*j.s.high ≤ t) (byThen : t ≤ b) :
    ∃ u ∈ Set.Icc a b, u < t ∧ t < u+2*j.s.high ∧ Follows (atCol j c i u) (col j c i t) := by
  let z := body j c i
  have ready : Fourteen.up j.M j.h z t := by
    intro u before near
    have early : a ≤ u := by
      apply le_of_add_le_add_right (a:=j.s.high)
      exact (add_le_add_right (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2)) _).trans
        (fromDay.trans near)
    exact w.on hi ⟨early,before.trans byThen⟩
  have paid : Fourteen.observed j.M j.h z t :=
    fun _ before _ => dayGuard loc (w.safe i hi) (before.trans (byThen.trans w.paid))
  have length : j.M.P.upper ≤ t :=
    le_trans (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2))
      (le_add_self.trans fromDay)
  obtain ⟨u,low,late,act⟩ := Fourteen.last_read j.ok.2 j.ground.regular.right
    j.ground.regular.finite ready paid length
  have first : a ≤ u := (lt_of_add_lt_add_right (fromDay.trans_lt late)).le
  have pos := j.M.P.pos
  exact ⟨u,⟨first,le_self_add.trans (low.trans byThen)⟩,
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) low,late,j.physical _ _ _ act⟩
end Settled
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
