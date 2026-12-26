module

public import Gacs.Paper.Frontier.DuetBarrierClean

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- The original collar supplies the short tests after the warmup
at any of the three sites from which membership is traced. -/
theorem Trail.slices (path : Trail (g:=g) j dye X p q ρ) (block : Band (g:=g) j dye o X a w t)
    (date : w < p) {k : ℕ} (cnt : k ≤ 120) :
    Slices j.A o ((ray j.s X true).place k) true (p+127920*j.s.high) t := by
  have early := block.mark.trans date
  intro u v start order endAt span
  have past : a ≤ u :=
    (le_self_add.trans early.le).trans (le_self_add.trans start)
  refine ⟨block.zones _ cnt,order,span,?_,?_,?_⟩
  · intro m l
    rw [advance]
    have c := (block.scan (k+m) (by omega)).1
    exact {c with
      ready := c.ready.trans past,
      check := fun _ e => c.check _ ⟨past.trans_lt e.1,e.2.trans endAt⟩,
      other := fun side _ e => c.other side _ ⟨past.trans e.1,e.2.trans endAt⟩}
  · intro m l z dates
    rw [advance]
    exact (block.scan _ (by omega)).2 z ⟨past.trans dates.1,dates.2.trans endAt⟩
  intro m l z dates
  dsimp only
  rw [advance]
  exact path.clean block date (by omega) (start.trans (le_self_add.trans dates.1))
    (dates.2.trans endAt)

/-- Terminal membership makes a long stay inside the band
impossible: there is time for 88 enforced inward steps. -/
theorem Trail.brief (path : Trail (g:=g) j dye X p q ρ) (block : Band (g:=g) j dye o X a w t)
    (date : w < p) (finish : q ≤ t) : q ≤ p+6000000000*j.s.high := by
  by_contra! long
  let b := p+127920*j.s.high
  let c := b+400000000*j.s.high
  let e := c+4000000000*j.s.high
  have last : e ≤ q := by
    unfold e c b
    apply le_trans _ long.le
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    gcongr;norm_num
  have bc : b ≤ c := le_self_add
  have ce : c ≤ e := le_self_add
  have span : e ≤ b+11000000000*j.s.high := by
    unfold e c
    rw [add_assoc,←add_mul];gcongr;norm_num
  have scan : Slices j.A o ((ray j.s X true).place 0) true b t := path.slices block date (k:=0) (by decide)
  rw [ray_zero] at scan
  have final := block.finalRow 0 (by decide)
  rw [ray_zero] at final
  have scan₀ : Tint.Slices j.A dye o X true b t := Tint.Slices.of scan (Cradle.Splice.fixed j)
  obtain ⟨v,cv,ve,mem⟩ := scan₀.earlier
    (j.protocol (Sprout.funds j)) j.writes j.clearClock j.orders final bc
    (last.trans finish)
  have enough : beginRim j.s b + (88:ℕ)*(3206010*j.s.high) ≤ v := by
    apply le_trans _ cv.le
    unfold c beginRim
    rw [add_assoc,←mul_assoc,←add_mul]
    gcongr;norm_num
  apply path.fast (scan le_rfl (bc.trans ce) (last.trans finish) span)
    le_self_add last (i:=0) (by decide) enough ve _ (Nat.zero_le _)
  simpa only [ray_zero] using mem

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

