module

public import Basin23.Tandem
public import Basin23.Select
public import Shoal23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4200

namespace Basin
open Soundings
variable {r : Row j e}

/-- A narrow terminal allowance is enough for the existing exclusion. -/
theorem Seed.weaken {a : Time} (small : Seed r a) : Shoal.Seed r a := by
  intro t y lo hi mem
  rcases small t y lo hi mem with young|old
  · exact .inl young
  right
  omega

theorem Price.fork (price : Price r) (kept : ¬Shoal.Removed r) :
    Hot r ∧ ((¬Prior r ∨ Seeded r) → r.z+1000000000000*halfRead j.s ≤ r.T) := by
  rcases price with ⟨far,hot⟩|⟨soon,hot,age⟩
  · exact ⟨hot, fun _ => far⟩
  refine ⟨hot,fun seed => (kept ⟨?_,age,?_⟩).elim⟩
  · exact soon.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  rcases seed with none|⟨a,date,small⟩
  · exact .inl none
  exact .inr ⟨a,date,small.weaken⟩

/-- The launch and switch are priced at the selected row. The early
alternative uses that same row, even when the seed has already been met. -/
theorem onRow {init : j.startBirth} (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : Harbor.installed j init) (kept : ¬Shoal.Removed r) (price : Price r) :
    Newborn.originAt j e ∨ Hot r ∧ (Far r init ∨ Clash r init) := by
  obtain ⟨hot,far⟩ := price.fork kept
  by_cases prior : Prior r
  case neg =>
    exact .inr ⟨hot,.inl ⟨far (.inl prior),.inl prior,.inl prior⟩⟩
  by_cases seed : Seeded r
  case neg =>
    rcases tandem clock finish prior (.inl seed) with done|conflict
    · exact .inl done
    exact .inr ⟨hot,.inr ⟨prior,seed,conflict⟩⟩
  have dated := far (.inr seed)
  by_cases earlier : ∃ p : Slot r init, p.s.summit < r.z+2000*halfRead j.s
  · obtain ⟨p,lo⟩ := earlier
    exact .inr ⟨hot,.inl ⟨dated,.inr seed,.inr ⟨prior,p,.inl lo⟩⟩⟩
  have late : ∀ p : Slot r init, r.z+2000*halfRead j.s ≤ p.s.summit :=
    fun p => le_of_not_gt (fun lo => earlier ⟨p,lo⟩)
  rcases tandem clock finish prior (.inr late) with done|⟨p,conflict⟩
  · exact .inl done
  exact .inr ⟨hot,.inl ⟨dated,.inr seed,.inr ⟨prior,p,.inr conflict⟩⟩⟩

end Basin

theorem basin_case : BasinCase := by
  intro g j init seen clock finish e _ other short survey _ _ _
  have chosen := highSelect init clock finish other short survey (seal_at g j init seen e)
  rcases chosen with done|⟨r,quarter,price⟩
  · exact .inl done
  have kept : ¬Shoal.Removed r := shoal_case g j init e r
  rcases Basin.onRow clock finish kept price with done|⟨hot,choice⟩
  · exact .inl done
  exact .inr ⟨r,kept,hot,quarter,choice⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
