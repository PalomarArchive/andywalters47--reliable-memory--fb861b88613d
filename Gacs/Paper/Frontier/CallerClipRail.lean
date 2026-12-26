module

public import Gacs.Paper.Frontier.CallerClipKeep

/-! §§16.4,19.12. On the observed prefix alone every pitch starts past Growing, stays off the active Work interval, and remains unfrozen. This supplies the protected column without a synchrony or coding assumption. -/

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
set_option exponentiation.threshold 6000 in
set_option maxRecDepth 3500 in
private theorem clipAway (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    {z : Age s} (h : edgeAge (newRange s-2) z) : z.val ≠ s.compute := by
  have high : 10^16 ≤ s.plan.R := (by decide : 10^16 ≤ Lift21.wideEnough).trans room
  have pay := Nat.mul_le_mul_right s.Q high
  have k := s.plan.positive
  have l : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have q := (stages s).1
  have left : s.plan.R*s.Q ≤ s.compute := by
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left _ k).trans (Nat.le_mul_of_pos_right _ l)
  have right : s.compute+s.plan.R*s.Q ≤ s.U := by
    have f : s.process < s.U := by have := stages s;omega
    exact (Nat.add_le_add_left left _).trans f.le
  unfold edgeAge newRange at h
  norm_num at pay
  omega

variable {g : Goal} {K : ℕ} (f : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (s₀ : Stage f.design δ)
    (cs : Clip s₀ o a b cap k) (on : n < s₀.s.Q)
include cs on

theorem body : MemberRun s₀.A (Nineteen.place s₀.s o n) b cap :=
  ⟨s₀.ground,cs.first,fun t h => ((cs.alive t h).1.2 n on).2,
    fun _ h => cs.safe n on _ ⟨cs.before.trans h.1,h.2⟩⟩

theorem thawed (h : w ∈ Set.Icc b cap) :
    (s₀.cell (s₀.h (Nineteen.place s₀.s o n) w)).2.core.val.frozen.val = 0 := by
  have pos : 0 < s₀.s.high := (limits s₀.s).2.2.1.trans_le (limits s₀.s).2.2.2.1
  have deep : a+2817*s₀.s.high < w := by
    refine lt_of_lt_of_le ?_ (cs.margin.trans h.1)
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_right _ pos
    exact_mod_cast (show 2817 < lead s₀.s by unfold lead;omega)
  refine s₀.thawed_rim cs.dry cs.safe ?_ deep h.2 (s₀.rim_self on)
    (s₀.cohort_resident (cs.alive w h).1 on)
  intro t ht
  rcases le_total t b with l|l
  · exact (cs.start.rows _ ⟨ht.1,l⟩).cohort
  exact (cs.alive t ⟨l,ht.2⟩).1

theorem spent : s₀.s.growing ≤ (stateRow s₀.r s₀.h o b n).age.val := by
  have l := cs.old on
  unfold Level.U Level.stop at l
  omega

theorem idleClip (h : w ∈ Set.Icc b cap) :
    Systematic.Rest.idleAge s₀.s (stateRow s₀.r s₀.h o w n).age.val := by
  let x := Nineteen.place s₀.s o n
  let age v := (s₀.cell (s₀.h x v)).2.core.val.age.val
  have r := body f s₀ cs on
  have run : MemberRun s₀.A x b w :=
    ⟨s₀.ground,h.1,fun t d => r.live _ ⟨d.1,d.2.trans h.2⟩,
      fun t d => r.tests _ ⟨d.1,d.2.trans h.2⟩⟩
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
      obtain ⟨t,d,same⟩ := PairGrid.active (A:=s₀.A) grid run l eq
      have u : grid.date i ∈ Set.Icc b cap := ⟨(grid.point p).1,(grid.point p).2.1.trans h.2⟩
      have v : grid.date (i+1) ∈ Set.Icc b cap := ⟨(grid.point l).1,(grid.point l).2.1.trans h.2⟩
      have a₀ : Ten.allowed s₀.M.L s₀.M.Tr (s₀.h x (grid.date i)) (s₀.h x (grid.date (i+1))) := by
        rw [←show s₀.h x t = s₀.h x (grid.date i) from same]
        exact ⟨_,rfl,d.called⟩
      obtain ⟨_,_,e⟩ := s₀.side a₀
      have m : (age (grid.date (i+1)) = age (grid.date i) ∨
          age (grid.date (i+1)) = age (grid.date i)+1) ∨
          (age (grid.date i) = s₀.s.U-1 ∧ age (grid.date (i+1)) = 0) :=
        motion e (r.live _ u) (r.live _ v) (thawed f s₀ cs on u)
      have ne : age (grid.date (i+1)) ≠ s₀.s.compute :=
        (cs.edge on v.1 v.2 (fun t ht => cs.alive t ⟨ht.1,ht.2.trans v.2⟩)).elim
          (clipAway s₀.s cs.room) (fun good => (Clip.harmless (j:=s₀) good).1)
      have d' := stages s₀.s
      unfold Systematic.Rest.idleAge at ih ⊢
      omega
  have fin := step grid.n le_rfl
  rw [grid.last] at fin
  exact fin

theorem protectedClip : Protected f s₀ (Nineteen.place s₀.s o n) b cap :=
  ⟨body f s₀ cs on,fun _ h => thawed f s₀ cs on ⟨h.1,h.2.le⟩,
    fun _ h => idleClip f s₀ cs on h⟩


end
end Gacs.Paper.Frontier.Caller

