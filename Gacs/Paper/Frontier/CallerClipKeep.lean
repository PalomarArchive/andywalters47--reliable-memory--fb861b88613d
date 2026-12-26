module

public import Gacs.Paper.Frontier.CallerClip

/-! §§16.4,19.5. Keep the continuing cohort on a strict prefix of the terminal interval. The switch and glue arguments below are FRESH’s ClockCutOne.keep and ClockCutHeld.extend/alive, specialized to the shorter guard and using Clip.prior. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Fourteen Fifteen Stage Gap15
variable {p₀ : Design} {δ : ℝ} {j : Stage p₀ δ}
  {a b t u v w cap : Time} {o : ℤ} {k : ℕ}
namespace Clip
variable (cs : Clip j o a b cap k)
include cs

theorem keep (on : n < j.s.Q) (date : b < v) (hi : v ≤ cap)
    (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w) :
    member j.A (Nineteen.place j.s o n) v ∧
    (stateRow j.r j.h o v n).doomed = false := by
  let y := Nineteen.place j.s o n
  let P := fun z => (j.A.F z).kind = .member ∧ (j.A.F z).doomed = false
  have priorGood (w : Time) (h : w ∈ Set.Ico b v) : P (j.h y w) :=
    ⟨((held w h).1.2 n on).2,(held w h).2 n on⟩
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
    j.ground.regular.finite sw step occ (cs.safe n on v ⟨cs.before.trans date.le,hi⟩)
  have warm : a+j.M.P.upper ≤ v :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans (cs.warm.trans date.le)
  have pos := j.M.P.pos
  have weak : t ∈ Set.Ico a v :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have still (w : Time) (h : w ∈ Set.Ico t v) : j.h y t = j.h y w :=
    (throughout j.ground.regular.right step ut.le weak.2).trans
      (throughout j.ground.regular.right step (ut.le.trans h.1) h.2).symm
  obtain ⟨row,d,f⟩ := cs.prior hi held on weak date still
  have safe := cs.safe n on t ⟨weak.1,weak.2.le.trans hi⟩
  refine survives_cut (j.physical (atTime j.h t) y _ read)
    (row.2 n on).2 (j.cohort_read on row safe) d ?_ f
  let i := j.inputAt y t
  change Control.keepDoom i = false
  rcases le_total t b with early|after
  · have same : stateRow j.r j.h o t n = stateRow j.r j.h o b n :=
      congrArg j.r.state (still _ ⟨early,date⟩)
    apply (Control.end_retained i _).trans d
    change j.s.U-3*j.s.Q < (stateRow j.r j.h o t n).age.val
    rw [same]
    have := cs.old on
    have sz := (stages j.s).1
    have space : 4*j.s.Q ≤ j.s.U := le_add_self
    omega
  apply Control.same_neighbors i false d
  intro side ok
  obtain ⟨l,loc,_,seen⟩ := j.field_neighbor on row safe side ok
  change (i.side side).2.core.val.doomed = false
  change i.side side = _ at seen
  rw [seen]
  exact (held _ ⟨after,weak.2⟩).2 l loc

theorem extend (date : b < v) (hi : v ≤ cap)
    (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w) : j.continuingRow o v := by
  have span := cs.before.trans_lt date
  have seen (w : Time) (h : w ∈ Set.Ico a v) : Nineteen.cohort j.r j.h o w := by
    rcases le_total w b with l|l
    · exact (cs.start.rows _ ⟨h.1,l⟩).cohort
    exact (held w ⟨l,h.2⟩).1
  have sur (i : ℕ) (g : i < j.s.Q) := cs.keep g date hi held
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s o i) a v := by
    refine ⟨j.ground,span.le,?_,fun w h => cs.safe i g w ⟨h.1,h.2.trans hi⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact (sur _ g).1
    exact ((seen w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h o v i).kind.live := by
    have m : (stateRow j.r j.h o v i).kind = .member := (sur i g).1
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h o v i) (stateRow j.r j.h o v (i+1)) true := by
    have link := j.glue_at (r:=true) cs.start.fund (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next o i).1]; exact run _ g) (cs.warm.trans date.le)
      (fun t y => by rw [(j.pitch_next o i).1]; exact (seen _ y).1.1.2 i g)
    rw [(j.pitch_next o i).1] at link
    exact link
  refine ⟨⟨⟨⟨lives,bond⟩,?_⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,
    (sur _ g).1⟩⟩,fun i g => (sur i g).2⟩
  intro i g
  exact ((run i g).fixed (j.table cs.start.fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i g)

theorem alive (v : Time) (h : v ∈ Set.Icc b (cap)) :
    j.continuingRow o v := by
  let P := fun c : Config ℤ j.L.S =>
    Nineteen.cohort j.r (fun z _ => c z) o 0 ∧
    ∀ i < j.s.Q, (j.r.state (c (Nineteen.place j.s o i))).doomed = false
  refine row_induction (g:=j.h) j.gridline P ?_ h
  intro u d old
  rcases d.1.eq_or_lt with rfl|l
  · exact ⟨(cs.start.rows _ ⟨cs.before,le_rfl⟩).cohort,cs.okay⟩
  exact cs.extend l d.2 old



end Clip


end
end Gacs.Paper.Frontier.Caller

