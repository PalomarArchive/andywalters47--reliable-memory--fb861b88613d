module

public import Crest23.Near
public import Crest23.LateDate
public import Crest23.DryDate

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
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



/-- Use the latest recent capture, or the actual start of the history
book when there is none. Each alternative pays for its own cluster. -/
theorem choose_cluster (e : j.New) :
    ∃ c X z, Reach.BookOrLast j e c ∧ Damage.Cluster j e.x c e.v X z := by
  by_cases any : ∃ d, RecentStamp j e.x d e.v
  · obtain ⟨d,stamp⟩ := any
    obtain ⟨c,dc,cv,hit,final⟩ := j.latest_before stamp.stamp stamp.strict
    have last : LastStamp j e.x c e.v :=
      ⟨⟨hit,cv,stamp.recent.trans (add_le_add_left dc _)⟩,final⟩
    obtain ⟨X,z,cluster⟩ := Damage.cluster_exists last
    exact ⟨c,X,z,.inl last,cluster⟩
  obtain ⟨X,z,cluster⟩ := Blank.book_cluster e
  exact ⟨_,X,z,.inr ⟨rfl,any⟩,cluster⟩

theorem owner_date (init : j.startBirth)
    (owner : LastOwner (g:=g) j e.x x b e.v)
    (cut : ∀ d, RecentStamp j e.x d e.v → d+600*halfRead j.s < b) :
    e.v ≤ b+9000000*halfRead j.s := by
  obtain ⟨c,X,z,cursor,cluster⟩ := choose_cluster e
  rcases le_total (z+2000000*j.s.high) b with far|near
  · have early : Recent.Route j e c X z x b ∨ Blank.Early j e c X z x b := by
      rcases cursor with last|⟨date,missing⟩
      · exact .inl ⟨init,last,cluster,owner,far⟩
      exact .inr ⟨⟨init,missing,date,cluster,owner⟩,far⟩
    exact (Recent.dry_date early).le.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  rcases le_or_gt (b+5000*halfRead j.s) z with far|soon
  · exact (Reach.force_after init owner cut cursor cluster far).elim
  have route := Reach.route_of_near init owner cut cursor cluster near
  exact le_of_not_gt (near_route route near soon
    (fun p bp stamp => (bp.trans le_self_add).not_gt (cut p stamp)))
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
