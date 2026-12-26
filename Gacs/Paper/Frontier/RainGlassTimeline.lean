module

public import Gacs.Paper.Frontier.RainGlassFreshGoal

/-! Charge the initial clock and the suffix of the printed passage to the observed local history alone. No higher-level reliability or early occupancy appears in the deduction. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}
open FirstHue
theorem startClear : StartClearGoal := by
  intro g R o v j near date
  refine ⟨fun t ht _ => ?_,fun ht => sight R near (ht.trans date)⟩
  have wide := blanket R (near.trans (by unfold Lift21.big;omega)) (ht.trans date)
  intro y hy
  refine wide y (hy.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.mul_le_mul_right _ (by norm_num : 1800 ≤ 5400)

variable {D : Design} {r : Stage D δ}

theorem ClearHistory.tooSoon (c : ClearHistory r o h) (funds : funded r.s) (init : r.startBirth)
    (date : t ≤ h) (small : t ≤ 1200*(r.s.Q:Time)*r.s.high) (on : (r.data o t).kind.live) :
    (r.data o t).kind = .germ ∧ r.s.U-1 > (r.data o t).core.val.age.val+12000*r.s.Q := by
  have size := (stages r.s).1
  have big : 1800*r.s.Q+12000*r.s.Q+1 < r.s.U := by
    have paid := funds.cover
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  have early : t < ((1800*r.s.Q+1:ℕ):Time)*r.s.low := calc
    _ ≤ 1200*r.s.Q*r.s.high := small
    _ = 600*r.s.Q*(2*r.s.high) := by ring
    _ ≤ 600*r.s.Q*(3*r.s.low) := mul_le_mul_of_nonneg_left (limits r.s).2.2.2.2 zero_le
    _ = ((1800*r.s.Q:ℕ):Time)*r.s.low := by push_cast; ring
    _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) (limits r.s).2.2.1
  have m := Splice.young r init (by omega)
    (c.beginAt t date small) early ((D.present _ _).mpr on.1) on
  have speed : (r.data o t).core.val.age.val ≤ 1800*r.s.Q := m.2
  exact ⟨m.1,by omega⟩

theorem ClearHistory.run (c : ClearHistory r o h) (funds : funded r.s) (init : r.startBirth)
    {a : Time} (date : u ≤ h) (warm : a+r.s.high < u) (full : Voted r o a u d) :
    ∃ v, Passage r o v u d := by
  obtain ⟨n,ramp,minimal⟩ := pivot r warm full
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have lag : 1200*(r.s.Q:Time)*r.s.high < n := by
    by_contra! small
    have size := (stages r.s).1
    have old : Mature (atCell r.A ⟨o,n⟩) (12000*r.s.Q) := by
      simpa only [Splice.pitch,Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using
        (last 0 (by omega)).1
    exact (c.tooSoon funds init (ramp.1.trans date) small old.live).2.not_ge old.age
  have pos : 1 ≤ r.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper r.s.plan.R r.s.n from
      (scales_pos r.s.plan.large r.s.n).2.2)
  have units : (1:Time) ≤ r.s.Q := by
    exact_mod_cast (show 1 ≤ r.s.Q by have := (stages r.s).1;omega)
  have gap : 1200*r.s.high < n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le units) zero_le) lag
  cases n with
  | zero => simp at gap
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change 1200*r.s.high < t at gap
    let a₀ := t-400*r.s.high
    have back : a₀+400*r.s.high = t :=
      tsub_add_cancel_of_le (by (rify at gap pos ⊢;linarith only [gap,pos]))
    have floor : 2*r.s.high ≤ a₀ := by (rify at back gap pos ⊢;linarith only [back,gap,pos])
    have lag' : a₀+267*r.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan r.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    have survey := c.strip (ramp.1.trans date) floor window
    have below : ¬Mark r o v d (12000*r.s.Q) := stepBack ramp minimal
    have retreat := rollback r funds survey last
    have fee : 12000*r.s.Q ≤ lossJ r.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),
      ?_,fun i site => (full i site).2,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro j edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 j edge
      have spread := (retreat v lag' earlier.le).2 i site j edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change r.s.U-1 ≤ posAge r (pitch r o j) v + 12000*r.s.Q
      unfold Rain.base at late
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

theorem ClearHistory.record (c : ClearHistory r o h) (funds : funded r.s)
    (init : r.startBirth) {a : Time} (date : u ≤ h) (warm : a+r.s.high < u)
    (full : Voted r o a u d) : ∃ v, Studio r o v u d := by
  obtain ⟨v,strip⟩ := c.run funds init date warm full
  refine ⟨v,strip,?_⟩
  intro i site t where₀
  have search := c.strip (where₀.2.trans date) (strip.floor.trans where₀.1) le_self_add
  exact (search.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 t ⟨le_rfl,le_rfl⟩
end
end Gacs.Paper.Frontier.Cradle.Glass


