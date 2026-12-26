module

public import Gacs.Paper.Gap15.ClockDoomBound

/-! G · §16.4 → §20.2. Use the real read, clipping only the unchanged focal letter to the start of the old band. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}

variable {home : ℤ} {c stop : Time}
namespace Walk
variable (r₀ : Walk j home a b c stop k)
include r₀

theorem keep (on : n < j.s.Q) (date : b < v) (hi : v ≤ stop)
    (held : ∀ w ∈ Set.Ico b v, intact j home w) :
    member j.A (Nineteen.place j.s home n) v ∧
    ripe (stateRow j.r j.h home v n) := by
  let y := Nineteen.place j.s home n
  let P := fun z => (j.A.F z).kind = .member ∧ ripe (j.A.F z).toCell
  have priorGood (w : Time) (h : w ∈ Set.Ico b v) : P (j.h y w) :=
    ⟨((held w h).1.2.2 n on).2,(held w h).2 n on⟩
  by_cases prev : switch j.h y v
  case neg =>
    by_contra present
    obtain ⟨t,bt,tv,sw,absent,_⟩ := firstExit (x:=y) (P:=P)
      j.ground.regular.right j.ground.regular.finite date.le (priorGood b ⟨le_rfl,date⟩) present
    have eq := le_antisymm tv (le_of_not_gt fun f => absent (priorGood t ⟨bt.le,f⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt date) prev
  have was : P (j.h y u) := by
    rcases le_total b u with h|h
    · exact priorGood _ ⟨h,step.1⟩
    change P (j.A.h y u)
    rw [←throughout j.ground.regular.right step h date]
    exact priorGood b ⟨le_rfl,date⟩
  have active : (j.A.F (j.h y u)).kind.live := by rw [was.1]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨t,ut,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (r₀.safe n on v ⟨r₀.before.trans date.le,hi⟩)
  have warm : a+j.M.P.upper ≤ v :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans (r₀.warm.trans date.le)
  have pos := j.M.P.pos
  have weak : t ∈ Set.Ico a v :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have still (w : Time) (h : w ∈ Set.Ico t v) : j.h y t = j.h y w :=
    (throughout j.ground.regular.right step ut.le weak.2).trans
      (throughout j.ground.regular.right step (ut.le.trans h.1) h.2).symm
  have old : members j.r j.h home t := by
    rcases le_total t b with l|l
    · exact r₀.start.rows t ⟨weak.1,l⟩
    exact (held t ⟨l,weak.2⟩).1
  have early : max b t < v := max_lt date weak.2
  have same : stateRow j.r j.h home t n = stateRow j.r j.h home (max b t) n :=
    congrArg j.r.state (still _ ⟨le_max_right _ _,early⟩)
  have time' : max b t ∈ Set.Icc b stop :=
    ⟨le_max_left _ _,early.le.trans hi⟩
  have prev (w : Time) (g : w ∈ Set.Icc b (max b t)) : intact j home w :=
    held _ ⟨g.1,g.2.trans_lt early⟩
  have now := prev _ ⟨time'.1,le_rfl⟩
  apply advance (j.physical (atTime j.h t) y _ read) (old.2.2 n on).2
    (j.cohort_read on old.cohort (r₀.safe n on t ⟨weak.1,weak.2.le.trans hi⟩))
    ((r₀.cold time' prev).unclear (own old on) (le_max_right _ _) (early.trans time))
  · change ripe (stateRow j.r j.h home t n)
    rw [same];exact now.2 n on
  · change (stateRow j.r j.h home t n).frozen.val = 0
    rw [same];exact (r₀.cold time' prev).1 _ (own now.1 on)
  change (stateRow j.r j.h home t n).age.val ≠ j.s.U-1
  rw [same];exact r₀.early time' prev on

end Walk
end Doom


end Stage

end
end Gacs.Paper.Frontier
