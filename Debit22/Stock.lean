module

public import Debit22.Wide
public import Debit22.Select

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


open Stage.RecoveryWindow
open Spread Impact

theorem excludesWide (r : MachineStage g)
    (cover : PaidRow (g:=g) r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u)
    (mem : belonging r.A o y u)
    (short : u+533000000*r.s.high ≤ t) (close : |y-x| ≤ 1000000*(r.s.B:ℤ)) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have date : u+oldLag r.s i ≤ t := by
    have dist : i ≤ 1000000 := by
      have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
      change |Nineteen.place r.s o k - x| ≤ _ at close
      rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
      have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
        |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 1000000*(r.s.B:ℤ)) pos
      cases j <;> simp [sign] at mul <;> omega
    have charge : oldLag r.s i ≤ 533000000*r.s.high := by
      unfold oldLag
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 533000000 by omega)) zero_le
    exact (add_le_add_right charge _).trans short
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table (Sprout.funds r))
    r.orders (realClock r) (actualPurge r) inspected cover.span path stock room past date le_rfl
  exact (bank.1 u past le_rfl).1.former mem.2

theorem broadWidth (j : MachineStage g) : 100000000000000000000000000000000 ≤ j.s.Q := by
  have large : 10000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  calc
    _ = 10000000000000000^2 := by decide
    _ ≤ j.s.plan.R ^ 2 := Nat.pow_le_pow_left large _
    _ ≤ j.s.Q := Nat.pow_le_pow_right (by omega) (show 2 ≤ j.s.n+2 by omega)

theorem shortReach (j : MachineStage g) : 100000000000000*j.s.high ≤ reachSpan j.s := by
  unfold reachSpan
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show 100000000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le

/-- Either a donor at the start of the wide slice has already acquired
high phase, or the actual observed pitch lies on the two low edges. -/
theorem wideAt (init : j.startBirth) (seen : PaidRow (g:=g) j e.x u v)
    (site : i < j.s.Q) (order : u ≤ v) (span : v ≤ u+100000000000000*j.s.high)
    (home : belonging j.A e.x (pitch j e.x i) v)
    (initial : ∀ y, |y-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ) →
      ∀ t ∈ Set.Icc u (u+4*j.s.high), belonging j.A e.x y t → Phase.phase j y t ≤ 2000000) :
    4*Phase.phase j (pitch j e.x i) v+8000000000048 ≤ j.s.Q := by
  have check (y : ℤ) (lim : |y-pitch j e.x i| ≤ 1000000*(j.s.B:ℤ)) :=
    seen.check i site y (by
      rw [(limits j.s).1,Nat.cast_mul]
      have q0 : 25*1000000 ≤ (j.s.Q:ℤ) := by have := stockWidth j; omega
      exact (mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℤ) ≤ 25)).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right q0 (by positivity)))
  have read : Wide.Slice j e.x (pitch j e.x i) u v :=
    ⟨init,span,fun y _ lim => (check y lim).2⟩
  have width := broadWidth j
  by_contra! far
  obtain ⟨y,near,h,range,live,bound⟩ := Wide.middle e i read (fun y d => (check y d.2).1)
    home order (by omega)
  have prior := initial y near h range live
  omega

namespace Survey
variable (f : Survey j e c X z x b q n)
include f

theorem charge (from₀ : q+1 ≤ w) (within : w ≤ b+66000000000000*halfRead j.s)
    (launch : Launch j e.x w a) :
    a ≤ b+70000000000000*halfRead j.s ∧ a ≤ e.v ∧
      z+6600000000*j.s.high ≤ a ∧ b ≤ a := by
  have size := Blank.room j
  have pos := Damage.positive j.s
  have endAt := launch.stop
  have late : a ≤ b+70000000000000*halfRead j.s := by
    rify at size pos within endAt ⊢; linarith only [size,pos,within,endAt]
  have start := le_self_add.trans (f.chosen.after.trans (le_self_add.trans from₀))
  have full := (add_le_add_left start _).trans launch.start
  exact ⟨late,late.trans f.budget.1.le,(add_le_add_left (le_max_right _ _) _).trans full,
    (le_max_left _ _).trans (le_self_add.trans full)⟩

theorem lateStock (late : max b z+3000000000*j.s.high < q)
    (launch : Launch j e.x (q+1) a) (done : a ≤ e.v) :
    4*Phase.phase j (pitch j e.x n) a+8000000000048 ≤ j.s.Q := by
  have pos := Damage.positive j.s
  have old : Stock j e.x (pitch j e.x n) q (15000000*j.s.Q) := by
    rcases f.chosen.mark with early|old
    · rify at late early pos; linarith only [late,early,pos]
    exact old
  have ready : z+3000000000*j.s.high ≤ q :=
    (add_le_add_left (le_max_right _ _) _).trans late.le
  have floor : 1000000002*j.s.high ≤ q :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1000000002:Time) ≤ 3000000000)
      zero_le).trans (le_add_self.trans ready)
  obtain ⟨s,eq⟩ := exists_add_of_le floor
  rw [add_comm] at eq
  let r := s+2*j.s.high
  have sq : s ≤ q := le_self_add.trans eq.ge
  have rq : r ≤ q := by unfold r; rify at pos eq ⊢;linarith only [pos,eq]
  have qa : q ≤ a := le_self_add.trans (le_self_add.trans launch.start)
  have past : z+50*j.s.high ≤ s := by
    rify at ready eq pos ⊢;linarith only [ready,eq,pos]
  have warm : 2*j.s.high ≤ s :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans past)
  have span : a ≤ s+100000000000000*j.s.high := by
    have high := Shoulder.unit j
    have limit := launch.stop
    rify at high limit eq pos ⊢;linarith only [high,limit,eq,pos]
  have reach := span.trans (add_le_add_right (shortReach j) _)
  have cover := f.route.area.paid past (qa.trans done) warm (qa.trans reach)
  have sr : s ≤ r := le_self_add
  have row := f.route.area.paid (past.trans sr) done (warm.trans sr)
    (reach.trans (add_le_add_left sr _))
  refine wideAt f.route.init row f.chosen.site (rq.trans qa) (span.trans (add_le_add_left sr _))
    (Sprout.stamped (launch.first a ⟨le_rfl,le_self_add⟩) f.chosen.site) ?_
  intro y near h range live
  apply False.elim
  refine excludesWide j cover old.home old.old ?_ live ?_ near
  · have left := range.1
    unfold r at left
    rify at left pos ⊢;linarith only [left,pos]
  have right := range.2
  unfold r at right
  rify at eq right pos ⊢;linarith only [eq,right,pos]

end Survey
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
