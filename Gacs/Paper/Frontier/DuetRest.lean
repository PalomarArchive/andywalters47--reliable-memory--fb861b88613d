module

public import Gacs.Paper.Frontier.DuetToRest

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


variable {home : ℤ} {c stop : Time}
namespace ToRest
variable (r₀ : ToRest j home a b c stop k)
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

theorem extend (date : b < v) (hi : v ≤ stop)
    (held : ∀ w ∈ Set.Ico b v, intact j home w) : intact j home v := by
  have span := r₀.before.trans_lt date
  have seen (w : Time) (h : w ∈ Set.Ico a v) : Nineteen.cohort j.r j.h home w := by
    rcases le_total w b with l|l
    · exact (r₀.start.rows _ ⟨h.1,l⟩).cohort
    exact (held w ⟨l,h.2⟩).1.cohort
  have sur (i : ℕ) (g : i < j.s.Q) := r₀.keep g date hi held
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s home i) a v := by
    refine ⟨j.ground,span.le,?_,fun w h => r₀.safe i g w ⟨h.1,h.2.trans hi⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact (sur _ g).1
    exact ((seen w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h home v i).kind.live := by
    have m : (stateRow j.r j.h home v i).kind = .member := (sur i g).1
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h home v i) (stateRow j.r j.h home v (i+1)) true := by
    have link := j.glue_at (r:=true) r₀.start.fund (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next home i).1]; exact run _ g) (r₀.warm.trans date.le)
      (fun t y => by rw [(j.pitch_next home i).1]; exact (seen _ y).1.1.2 i g)
    rw [(j.pitch_next home i).1] at link
    exact link
  have indexAt (i : ℕ) (g : i < j.s.Q) :
      index (stateRow j.r j.h home v i).toHead = (i:ℤ) :=
    ((run i g).fixed (j.table r₀.start.fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i g)
  have row : Nineteen.cohort j.r j.h home v :=
    ⟨⟨⟨lives,bond⟩,indexAt⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,(sur _ g).1⟩⟩
  have paid := split_room j.s r₀.room
  refine ⟨FinishSpan.one_band paid row (.inl ?_),fun i g => (sur i g).2⟩
  intro i g
  have late : j.s.U-2*j.s.Q < (stateRow j.r j.h home v i).age.val := (sur i g).2.1
  change ¬(stateRow j.r j.h home v i).age.val < newRange j.s
  unfold newRange at *
  omega

theorem alive (v : Time) (h : v ∈ Set.Icc b stop) :
    intact j home v := by
  let P := fun c : Config ℤ j.L.S =>
    members j.r (fun z _ => c z) home 0 ∧
    ∀ i < j.s.Q, ripe (j.r.state (c (Nineteen.place j.s home i)))
  refine row_induction (g:=j.h) j.gridline P ?_ h
  intro u d old
  rcases d.1.eq_or_lt with rfl|l
  · exact r₀.base
  exact r₀.extend l d.2 old


end ToRest

/-- Either a terminal call has begun or the old high row persists
right up to the end of the available rim. -/
theorem resting : RestGoal := by
  intro p δ j o a b c k room start mature high dry cover bc agreed
  by_contra missing
  have r : ToRest j o a b c c k :=
    ⟨room,start,mature,high,dry,cover,le_rfl,missing,agreed⟩
  have d : c ∈ Set.Icc b c := ⟨bc,le_rfl⟩
  have last := r.alive c d
  have cold := r.cold d (fun v h => r.alive v h)
  refine missing ⟨c,d,le_self_add.trans le_self_add,last.1,cold,?_⟩
  intro t date i outside here
  obtain rfl := le_antisymm date.2 date.1
  have on : i < j.s.Q := by
    obtain ⟨n,ok,pos⟩ := aligned here
    have h : i = n := by
      unfold Nineteen.place at pos
      have nz : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
      exact_mod_cast mul_right_cancel₀ nz.ne' (add_left_cancel pos)
    exact h.symm ▸ ok
  refine ⟨(last.2 i on).1,(last.2 i on).2,fun mid => ?_⟩
  rw [raw here] at mid
  exact (outside mid).elim

#print axioms resting

end Doom
end Stage
end
end Gacs.Paper.Frontier

