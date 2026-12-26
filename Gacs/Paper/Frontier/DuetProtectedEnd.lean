module

public import Gacs.Paper.Frontier.DuetAcrossReady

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
open Live.Parity
variable {g : Goal} {K : ℕ} (f : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (s₀ : Stage f.design δ)
    (cs : Clip s₀ o a b cap k) (on : n < s₀.s.Q)
include cs on


/-- The last eighteen dwells require only an interior protected
cone. Keep the earlier global strip through its actual endpoint. -/
theorem protectedEnd (span : cap ≤ splitEnd s₀.s b)
    (date : cap ≤ t) (charge : byTime s₀.s cap t 108)
    (mid : inside s₀.s n (Twelve.reach+108))
    (quiet : s₀.cleanStrip o n (Twelve.reach+108) a t) :
    Protected f s₀ (Nineteen.place s₀.s o n) b t := by
  have carry := Stage.crossGoal cs span date charge mid quiet
  have deep := afterPin (j:=s₀) (Doom.lateEnough (j:=s₀) cs.margin)
  have bt := cs.first.trans date
  obtain ⟨running,free⟩ := acrossReady (mid.smaller (Nat.le_add_right _ _))
    (quiet.sub (Nat.le_add_right _ _) le_rfl le_rfl) (cs.before.trans bt) carry.line
  let x := Nineteen.place s₀.s o n
  have r : MemberRun s₀.A x b t := running.during cs.before bt le_rfl
  have cold (u : Time) (stamp : u ∈ Set.Ico b t) :
      (s₀.cell (s₀.h x u)).2.core.val.frozen.val = 0 :=
    free u ⟨deep.trans stamp.1,stamp.2⟩
  refine ⟨r,cold,?_⟩
  intro w h
  let age v := (s₀.cell (s₀.h x v)).2.core.val.age.val
  have run := r.during le_rfl h.1 h.2
  obtain ⟨grid⟩ := PairGrid.build s₀.ground.regular.finite x x run.first
  have step (i : ℕ) (l : i ≤ grid.n) :
      Systematic.Rest.idleAge s₀.s (age (grid.date i)) := by
    induction i with
    | zero => rw [grid.first];exact .inr (spent f s₀ cs on)
    | succ i ih =>
      have p := Nat.le_of_succ_le l
      specialize ih p
      by_cases eq : s₀.h x (grid.date (i+1)) = s₀.h x (grid.date i)
      · unfold age;rw [eq];exact ih
      obtain ⟨prior,d,same⟩ := PairGrid.active (A:=s₀.A) grid run l eq
      have u : grid.date i ∈ Set.Icc b t := ⟨(grid.point p).1,(grid.point p).2.1.trans h.2⟩
      have v : grid.date (i+1) ∈ Set.Icc b t := ⟨(grid.point l).1,(grid.point l).2.1.trans h.2⟩
      have a₀ : Ten.allowed s₀.M.L s₀.M.Tr (s₀.h x (grid.date i)) (s₀.h x (grid.date (i+1))) := by
        rw [←show s₀.h x prior = s₀.h x (grid.date i) from same]
        exact ⟨_,rfl,d.called⟩
      obtain ⟨_,_,e⟩ := s₀.side a₀
      have m : (age (grid.date (i+1)) = age (grid.date i) ∨
          age (grid.date (i+1)) = age (grid.date i)+1) ∨
          (age (grid.date i) = s₀.s.U-1 ∧ age (grid.date (i+1)) = 0) :=
        motion e (r.live _ u) (r.live _ v) (cold _ ⟨u.1,(grid.strict _ _ (Nat.lt_succ_self i) l).trans_le v.2⟩)
      have ne : age (grid.date (i+1)) ≠ s₀.s.compute :=
        awayCompute s₀.s cs.room (z:=(stateRow s₀.r s₀.h o (grid.date (i+1)) n).age)
          (edgePlus span (v.2.trans charge) (cs.old on) (r.during le_rfl v.1 v.2))
      have d' := stages s₀.s
      unfold Systematic.Rest.idleAge at ih ⊢
      omega
  have fin := step grid.n le_rfl
  rw [grid.last] at fin
  exact fin


end
end Gacs.Paper.Frontier.Caller

