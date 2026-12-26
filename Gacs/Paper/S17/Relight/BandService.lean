module

public import Gacs.Paper.S17.Relight.BandWait

/-! §17.2. Reach lit from the five named physical obligations in the minimal strike interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}


/-- All scar widths through Δ and every capture age. No count of
successful trials enters. The receiver still owes the exterior,
survival, inherited links, bid and seam conditions or a later attempt. -/
theorem band_service : BandGoal := by
  intro p d j e i v a b r q f init big shape service
  let u := v+45490*j.s.high
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h;omega
  obtain ⟨short,last⟩ := q.middle_dates l h
  have seen := service.outside
  have later : v ≤ u := le_self_add
  have watch := watch_attempt q.hit q.room later last
  have stays := fun k l h => fun (w : Time) s e m (z : Time) next end' =>
    retained_inside watch service.survival (k:=k) (v:=w) (t:=z) l h s e m next end'
  have kept := q.ridge_held f shape.l shape.h shape.cover later last seen stays
  have outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc (purged j.A u) (j.warmEnd u r), j.heldPair e.y t k := by
    intro k on out t date
    have ab := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
    have at' : a ≤ t :=
      ab.trans (le_self_add.trans (le_self_add.trans date.1))
    have l : flank (j:=j) r k := ⟨by omega,by omega⟩
    have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
    exact ⟨(seen k l _ ⟨at',date.2⟩).1,(seen _ h _ ⟨at',date.2⟩).1,
      q.ridge_joint f shape.cover on out ⟨at',date.2.trans (last.trans q.room.le)⟩
        (fun i c w d => seen i c w ⟨d.1,d.2.trans date.2⟩)⟩
  have rear : j.backingAt e.y (purged j.A u) r :=
    paid_backing f watch kept (q.paid_age f init big le_rfl last)
      (by have := shape.l;omega) (after_rounds.trans le_self_add) outside service.owners
  have far := far_backing (j:=j) (x:=e.y) (r:=r) (by have := shape.l;omega)
    (r.middle (by have := shape.l;omega) (by have := shape.h;omega))
    (after_rounds.trans le_self_add) outside
  have bids := q.bids_no_loss f shape.l shape.h shape.cover le_rfl last seen service.bids
  have front := q.ridge_front f shape.l shape.h shape.cover later last seen stays
    (fun _ k r m => q.band_wait f init big le_rfl last kept rear far k r m) bids
  exact q.crossed_lit f init big l h shape.cover le_rfl last short seen front service.join
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
