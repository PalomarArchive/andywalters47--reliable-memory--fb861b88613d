module

public import Spent21.Settlement
public import Return21.Letters
public import Gacs.Paper.Frontier.DuetFromSettled

/-! The first candidate after the gap has an actual anchor. Charge the
next-period bound from that candidate. Read the resulting earlier print
using only the cohort at that date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


theorem stockEnd (stock : LastStock (g:=g) j o b t q n) :
    q+1+3000000000000*j.s.high ≤ b+534*(j.s.Q:Time)*j.s.high := by
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have width : 4000000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by
      have := stockWidth j;omega)) zero_le
  have prev := stock.before
  rw [show oldLag j.s j.s.Q = 533*((j.s.Q:Time)*j.s.high) by unfold oldLag;ring] at prev
  rw [mul_assoc 534]
  rify at unit width prev ⊢
  linarith only [unit,width,prev]

theorem relativeCapture (owner : LastOwner (g:=g) j o x b t)
    (bv : b ≤ v) (budget : v ≤ b+j.s.next.high)
    (recorded : candidate j.r j.h o v) (full : patient j.r j.h o v) :
    ∃ q, b ≤ q ∧ q ≤ v ∧ captures j.r j.h o q := by
  let P (n : ℕ) := b ≤ (n:Time) ∧ candidate j.r j.h o n
  obtain ⟨k,rfl⟩ := grid_candidate j.r j.h o j.gridline recorded
  have ready : P k := ⟨bv,recorded⟩
  have existsP : ∃ n, P n := ⟨k,ready⟩
  let z : Time := Nat.find existsP
  obtain ⟨since,seen⟩ := Nat.find_spec existsP
  have early : z ≤ k := Nat.cast_le.mpr (Nat.find_min' existsP ready)
  have empty : vacantBefore j.r j.h o z := by
    rintro ⟨u,prior,edge,old⟩
    rcases lt_or_ge u b with left|right
    · have size : (Nineteen.lookback j.s:Time) ≤ 600*(j.s.Q:Time)*j.s.high := by
        unfold Nineteen.lookback Level.high
        push_cast
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 600) zero_le) zero_le
      exact owner.1.2 _ _ left (since.trans (edge.trans (add_le_add_right size _)))
        (Sprout.stamped old.2.2 (show 0 < j.s.Q by have := (stages j.s).1;omega))
    obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline old
    exact Nat.find_min existsP (Nat.cast_lt (α:=Time) |>.mp prior) ⟨right,old⟩
  obtain ⟨q,le,endAt,snap,_⟩ := Nineteen.first_packet j.gridline seen (.inl empty)
    early (budget.trans (add_le_add_left since _)) recorded full
  exact ⟨q,since.trans le,endAt,snap⟩

theorem FreshSource.truncate (src : FreshSource j o p x b t) (bc : b ≤ c) (ct : c ≤ t) :
    FreshSource j o p x b c :=
  ⟨⟨src.ready,src.absent,fun q h => src.clear q (h.trans ct)⟩,src.paid,
    src.owner.1,bc,fun y q h => src.owner.2.2 y q (h.trans ct)⟩

theorem ReturnRow.occupied (seed : ReturnRow j o p b t a w dye)
    (src : FreshSource j o p x b t) (init : j.startBirth)
    (row : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) {d : Time} (dry : BrokenRow j o d p t) :
    ∃ c, b ≤ c ∧ c < t ∧ captures j.r j.h o c ∧ j.U.L.present (fromRow j.r j.h o c) := by
  obtain ⟨k,bk,limit,soon,candidate,full⟩ := seed.settledCandidate init src.owner row stock long dry
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Sprout.funds j))
  have next : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have budget : k ≤ b+j.s.next.high := by
    apply (limit.trans (stockEnd stock)).trans
    apply add_le_add_right
    refine le_trans ?_ next
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le
  obtain ⟨c,bc,ck,cap⟩ := relativeCapture src.owner bk budget candidate full
  have ct := ck.trans_lt (soon.trans_le long)
  have fresh : FreshReturn j o c := by
    refine ⟨p,x,b,src.truncate bc ct.le,?_⟩
    rw [←seed.date,add_right_comm w]
    exact add_lt_add_left (ck.trans_lt soon) _
  obtain ⟨color,ink⟩ := fresh.letters cap.1.2.2
  have word := (Nineteen.raw_at j.r j.h j.gridline cap).trans ink.word
  refine ⟨c,bc,ct,cap,?_⟩
  apply (congrArg j.U.L.present word).mpr
  exact fun bad => Kind.noConfusion (show Kind.latent = .vac from bad)

end
end Gacs.Paper.Frontier.Cradle.Glass

