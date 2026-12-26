module

public import Blank22.Early

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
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

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Recent

namespace Early
variable (route : Early j e c X z x b)
include route

theorem meter (date : w+200000*j.s.high = b) (read : h ≤ e.v)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (p : ℕ) (site : i < j.s.Q) (start : w ≤ t) (cone : arrives j.s p i t h) :
    Meter (a:=Ribbon.receiver305 g) j e.x i w t := by
  let o := e.x
  let a := Ribbon.receiver305 g
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases step : w < v
    · have paid : Meter (a:=a) j o i w v := by
        refine switchAfter route.cluster route.owner route.far date read soon site step (cone.earlier vt) sw ?_
        intro y lo hi k on inside
        obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
        have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
        exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh) (i:=k) (t:=y) on lo inside le_rfl
      change Twelve.origin x (j.cell (j.h x t)).2.core.val.toHead = o ∧
        (j.cell (j.h x t)).2.kind = .member →
          w+((j.cell (j.h x t)).2.core.val.age.val:Time)*j.s.low ≤ t
      change j.h x t = j.h x v at same
      rw [same]
      exact fun h => (paid h).trans vt
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
      exact step (wr.trans_le (last _ rt atR))
    intro cur
    have old : belonging j.A e.x x w := by
      change Twelve.origin x (j.data x w).core.val.toHead = e.x ∧ (j.data x w).kind = .member
      unfold Stage.data
      rw [←held]
      exact cur
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    refine (route.owner.1.2 x w ?_ ?_ old).elim
    · rify at date pos ⊢;linarith only [date,pos]
    rw [mul_assoc]
    change b ≤ w+600*halfRead j.s
    rify at date pos size ⊢;linarith only [date,pos,size]

theorem clock (date : s+200000*j.s.high = b) : Clock j e.x b e.v s := by
  have openAt := route.start date
  refine ⟨date,route.area.later openAt,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans
      (le_add_self.trans openAt)
  intro v i start last soon on mem
  have paid := route.meter date last soon i on start (by simp [arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)


theorem short (seed : Clock j e.x b e.v s) :
    e.v < s+(j.s.compute:Time)*j.s.low := by
  by_contra! long
  obtain ⟨q,n,stock⟩ := seed.lastStock route.owner (Route.now e) seed.late
  obtain ⟨k,bk,limit,soon,candidate,full⟩ :=
    seed.settledCandidate route.init route.owner (Route.now e) stock long route.reserve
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
  obtain ⟨u,bu,uk,cap⟩ := relativeCapture route.owner bk budget candidate full
  exact route.missing ⟨u,cap,uk.trans_lt (soon.trans_le long),
    route.recent.trans (add_le_add_left (route.late.le.trans bu) _)⟩


theorem deadline : e.v < b+cycleCost j := by
  obtain ⟨s,date⟩ := route.resetDate
  have stop := route.short (route.clock date)
  exact stop.trans_le (add_le_add (le_self_add.trans date.le) (clockCost j))

theorem afterBreak (dry : DrySpent j e.x e.v)
    (rb : r < b) (soon : b < r+j.s.high) (read : TerminalRead j e.x x r b) :
    c+110*cycleCost j < z := by
  by_contra! first
  have pos := Damage.positive j.s
  have large := room j
  have fee := reserveCost j
  have late : z+102*cycleCost j ≤ b := by
    rcases route.long route.deadline.le with ⟨eq,low⟩|low
    · rify at eq low pos large fee ⊢;linarith only [eq,low,pos,large,fee]
    rify at first low pos large fee ⊢;linarith only [first,low,pos,large,fee]
  have due : bandEnd j (z+40*j.s.high)+2400*(j.s.Q:Time)*j.s.high ≤ r := by
    have price := bandCharge j (z+40*j.s.high)
    rw [mul_assoc 2400]
    change bandEnd j (z+40*j.s.high)+2400*halfRead j.s ≤ r
    rify at price late pos large fee soon ⊢;linarith only [price,late,pos,large,fee,soon]
  have old := read.stock
  exact dry _ route.cluster.dry r ⟨due,rb.le.trans route.owner.2.1⟩ x read.base
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩

theorem ownerCost (strike : c+110*cycleCost j < z) : c+263*cycleCost j ≤ b := by
  rcases route.long route.deadline.le with ⟨eq,_⟩|low
  · exact (strike.not_ge (eq.le.trans le_self_add)).elim
  exact low

end Early
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
