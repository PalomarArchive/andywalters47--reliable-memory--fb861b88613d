module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainShift

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

/-- Pay the first 43 grant transfers only once. The chosen side
then has a continuous history until the common observation. -/
theorem youngSide : YoungSide := by
  intro g j o x a w b t q v n d start dry gap floor warm date vote stock W early late
  obtain ⟨i,on,close,D,way⟩ := wingAt j o stock.site
  let z := q+1+6600000000*j.s.high
  let y := pitch j o i
  have first : q+1 ≤ z := le_self_add
  have last := late.trans W.horizon
  have same (l) (e : l ∈ Set.Icc z v) : belonging j.A o y l :=
    (W.side ⟨e.1,e.2.trans late⟩ way).1
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have ready : z ≤ q+9000000000*j.s.high := by
    unfold z
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have age := shifted start dry gap floor warm date vote stock (le_self_add.trans first)
    ready (early.trans last) on close (same z ⟨le_rfl,early⟩)
  have limit : v ≤ q+1+3014000000000*j.s.high := late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have lane := W.throughout on first early limit
  have run := lane.run le_rfl early le_rfl (fun s h => (same s h).2)
  have drift := j.body_drift run (n:=3000000000000) (by
    rw [Nat.cast_ofNat]
    exact late.trans (add_le_add_left first _))
    (fun s h => W.young s ⟨first.trans h.1,h.2.trans limit⟩ _ (same s h))
  change posAge j (pitch j o i) v ≤ posAge j (pitch j o i) z + 2*3000000000000+2 at drift
  refine ⟨i,on,?_⟩
  have width := stockWidth j
  omega

/-- The cleared history alone gives the full patient row
and a young pitch before the storage deadline. -/
theorem bridge : EndBridge := by
  intro g j o x a w t b u d D start born cap clean owner floor warm date quote
    vote during origin home age arm long tips
  have dry := dryPrefix born clean
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  have before : w ≤ b := le_self_add.trans date.le
  have late : 4*j.s.high < b :=
    (le_add_self.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 267) zero_le) a)).trans_lt
      (warm.trans_le before)

  obtain ⟨q,n,stock⟩ := dateStock dry row owner late
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have margin := (pays stock date).2.2.1
  have ready : q+1+3014000000000*j.s.high < w+(j.s.compute:Time)*j.s.low := by
    apply lt_of_le_of_lt _ margin
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have window : Extended (g:=g) j o (q+1) t := by
    refine ⟨coverage dry,row,late.le.trans (stock.after.trans le_self_add),stock.stop,
      ready.le.trans long,?_⟩
    intro z range y present
    obtain ⟨k,ok,rfl⟩ := Cradle.Splice.spot present
    have prior := range.2.trans_lt ready
    have low := stockYoung dry floor warm
      (before.trans (stock.after.trans (le_self_add.trans range.1))) (prior.le.trans long)
      vote prior ok present
    have := Cradle.Glass.half j.s
    omega
  obtain ⟨v,first,stop,full⟩ := body window
  have bv := stock.after.trans (le_self_add.trans (le_self_add.trans first))
  have soon := stop.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num) zero_le) _).trans_lt ready)
  exact ⟨v,bv,soon.le.trans long,soon,full,
    youngSide start dry owner.1 floor warm date vote stock window first (le_self_add.trans stop)⟩

theorem connected : Bridge := startAssembly (endClear bridge)


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

