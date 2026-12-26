module

public import Race.Steps

/-! §§14.5, 14.12. The recorded end of a tip. A cell made by a run records itself on its outer side, and keeps
that record until a germ of its own arm stands beyond it. The corrected bid (`germWants`) asks for this record. -/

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
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r q : Bool} {L : ℕ}

/-- One call beside a cell which is not the next one of the same arm. -/
theorem endStep {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : i.center.2.kind = .germ)
    (on : d.kind = .germ) (free : ¬alignedGerm i q) : d.ends q = i.center.2.ends q := by
  rw [(readout step old on).1]
  exact ite_eq_right fun h => free ⟨h.2.1,h.2.2.1,h.2.2.2⟩

/-- The record on side q stays while no aligned germ is read on that side. -/
theorem endHeld (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (on : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ)
    (free : ∀ t, a ≤ t+j.s.high → t < b → (switch j.h y a → a < t) → ¬alignedGerm (j.inputAt y t) q) :
    (j.data y b).ends q = (j.data y a).ends q := by
  let P (_ : ℕ) (d : D j.s) := d.kind = .germ ∧ d.ends q = (j.data y a).ends q
  have run : j.fundedAt y a b P := by
    apply Stage.pay_calls_from P early _ ⟨on a ⟨le_rfl,early⟩,rfl⟩
      (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u before lag fresh step _ n _ h
      have hw := on w ⟨newer.le,prior⟩
      exact ⟨hw,(endStep step h.1 hw (free u (newer.le.trans lag.le) (before.trans_le prior) fresh)).trans h.2⟩
    · exact fun _ _ k => dayGuard loc safe (k.trans cap)
  obtain ⟨_,_,h,_⟩ := run
  exact h.2

/-- The newborn of an outward capture records itself on its outer side. -/
theorem Taking.own (h : Taking j y r L u v) (out : (!r) = decide (center j.s < (j.data y v).sprout.addr.val)) :
    (j.data y v).sprout.ends (!r) = (j.data y v).sprout.addr := by
  have germ : (j.data y v).kind = .germ := h.born.1
  have on : (j.data y v).kind ≠ .vac := by rw [germ]; decide
  have dead : ¬(sight j y u).center.2.kind.live := by rw [h.empty]; decide
  obtain ⟨w,eq⟩ := h.call.on on
  have idle : ¬Control.continuing (sight j y u) (change (sight j y u)) := fun k => dead k.1
  have core : (j.data y v).core = (change (sight j y u)).core := by
    rw [eq,put_core]
    have live : (change (sight j y u)).kind ≠ .vac := by rw [← h.call.kind]; exact on
    have same := commit_inactive (sight j y u) (change (sight j y u)) dead live
    rw [Control.commit,ite_eq_right live] at same
    exact Subtype.ext same
  change (j.data y v).ends (!r) = (j.data y v).core.val.addr
  rw [core,eq,Shift.putEnds]
  change (if Control.continuing (sight j y u) (change (sight j y u)) then endsStep (sight j y u)
    else birthEnds (sight j y u) (change (sight j y u))) (!r) = _
  rw [ite_eq_right idle]
  refine birthEnds_own _ _ _ fun k => ?_
  have far := k.2.2.2.2.2
  rw [Bool.not_not] at far
  change (!r) = decide (center j.s < (j.data y v).core.val.addr.val) at out
  rw [core] at out
  unfold outward at far
  cases r <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far out
  · exact lt_asymm far (of_decide_eq_true out.symm)
  · exact of_decide_eq_false out.symm far

/-- If the cell is taken in a span, some capture is the first one: nothing was taken before its reading date. -/
theorem taken.first (h : taken j y r L a b) :
    ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ Taking j y r L u v ∧ ¬taken j y r L a u := by
  have reg := j.ground.regular
  let S (t : Time) : Set Time := {w | a < w ∧ w ≤ t ∧ switch j.h y w}
  have fin (t : Time) : (S t).Finite := (reg.finite y t).subset fun _ k => ⟨k.2.1,k.2.2⟩
  have key : ∀ n, ∀ u v, (S v).ncard ≤ n → a < u → u < v → v ≤ b → Taking j y r L u v →
      ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ Taking j y r L u v ∧ ¬taken j y r L a u := by
    intro n
    induction n with
    | zero =>
      intro u v card au uv vb k
      have ne : j.h y v ≠ j.h y u := by
        intro e
        have one : (sight j y u).center.2.kind = .latent := k.empty
        have two : (j.data y v).kind = .germ := k.born.1
        change (j.cell (j.h y u)).2.kind = .latent at one
        change (j.cell (j.h y v)).2.kind = .germ at two
        rw [e,one] at two
        exact Kind.noConfusion two
      obtain ⟨z,uz,zv,sw⟩ := change_between reg.right uv.le ne
      have none := (Set.ncard_eq_zero (fin v)).mp (Nat.le_zero.mp card)
      exact (none ▸ (show z ∈ S v from ⟨au.trans uz,zv,sw⟩) : z ∈ (∅ : Set Time)).elim
    | succ n ih =>
      intro u v card au uv vb k
      by_cases w : taken j y r L a u
      swap
      · exact ⟨u,v,au,uv,vb,k,w⟩
      obtain ⟨u',v',au',uv',vu,k'⟩ := w
      refine ih u' v' ?_ au' uv' (vu.trans (uv.le.trans vb)) k'
      have ne : j.h y u ≠ j.h y v' := by
        intro e
        have one : (sight j y u).center.2.kind = .latent := k.empty
        have two : (j.data y v').kind = .germ := k'.born.1
        change (j.cell (j.h y u)).2.kind = .latent at one
        change (j.cell (j.h y v')).2.kind = .germ at two
        rw [← e,one] at two
        exact Kind.noConfusion two
      obtain ⟨z,vz,zu,sw⟩ := change_between reg.right vu ne
      have less : S v' ⊂ S v := by
        refine ⟨fun w hw => ⟨hw.1,hw.2.1.trans (vu.trans uv.le),hw.2.2⟩,fun sub => ?_⟩
        exact (sub ⟨(au'.trans uv').trans vz,zu.trans uv.le,sw⟩ : z ∈ S v').2.1.not_gt vz
      have := Set.ncard_lt_ncard less (fin v)
      omega
  obtain ⟨u,v,au,uv,vb,k⟩ := h
  exact key _ u v le_rfl au uv vb k

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.endHeld
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Taking.own
