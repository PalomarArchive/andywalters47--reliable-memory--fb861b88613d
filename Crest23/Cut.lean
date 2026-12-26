module

public import Crest23.OwnerFresh
public import Crest23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk Ridge
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {e : j.New}

theorem separated_owner (init : j.startBirth) (seen : MailTime.seen g j)
    (unlinked : ¬∃ c, LastStamp j e.x c e.v ∧ linkedDates j.r j.h e.x c e.v) :
    FreshReturn j e.x e.v ∨
    ∃ x b, LastOwner (g:=g) j e.x x b e.v ∧
      ∀ c, RecentStamp j e.x c e.v → c+600*halfRead j.s < b := by
  by_cases fresh : FreshReturn j e.x e.v
  · exact .inl fresh
  have size : 0 < j.s.Q := by have := stockWidth j;omega
  have current := e.cap
  obtain ⟨x,b,own⟩ := FirstInk.latest (Sprout.stamped current.1.2.2 size)
  refine .inr ⟨x,b,own,?_⟩
  intro c stamp
  have spent := spent_after g j init seen e fresh
  have native : ¬DryVacant j e := by
    rintro ⟨u,last,quiet⟩
    exact unlinked ⟨u,last,(last.dry_link init spent quiet current).1⟩
  have reset : ResetOrigin j e :=
    ⟨Reset.source j e.x,fun _ _ last gap => last.reset init spent gap⟩
  obtain ⟨d,cd,dv,hit,final⟩ := j.latest_before stamp.stamp stamp.strict
  have last : LastStamp j e.x d e.v :=
    ⟨⟨hit,dv,stamp.recent.trans (add_le_add_left cd _)⟩,final⟩
  have db : d < b := by
    by_contra! earlier
    have prior : Blackout j e :=
      ⟨d,last,fun y a other => (own.2.2 y a other.2.1 other.1).trans earlier⟩
    have src := Provenance.classified init (installed_window g j init e) reset native
      (no_passage init native) prior
    obtain ⟨young,_,gap|link⟩ := src d last
    · obtain ⟨r,first,strike⟩ := gap
      exact Centre.two_exit init spent last young first strike
    exact unlinked ⟨d,last,link.1⟩
  by_contra! le
  refine own.1.2 _ c (cd.trans_lt db) ?_ (Sprout.stamped stamp.stamp.1.2.2 size)
  rw [mul_assoc]
  exact le

/-- In the fresh-return branch the same actual owner excludes
every later capture, by the two physical exit alternatives. -/
theorem owner_cut (init : j.startBirth) (seen : MailTime.seen g j)
    (unlinked : ¬LinkedLast j e) :
    ∃ x b, LastOwner (g:=g) j e.x x b e.v ∧
      ∀ c, RecentStamp j e.x c e.v → c+600*halfRead j.s < b := by
  rcases separated_owner (e:=e) init seen unlinked with ⟨p,x,b,src,_⟩|result
  case inr => exact result
  refine ⟨x,b,src.owner,?_⟩
  intro c stamp
  obtain ⟨d,cd,dv,hit,final⟩ := j.latest_before stamp.stamp stamp.strict
  have last : LastStamp j e.x d e.v :=
    ⟨⟨hit,dv,stamp.recent.trans (add_le_add_left cd _)⟩,final⟩
  have db : d < b := lt_of_not_ge (Centre.fresh_later init unlinked src last)
  by_contra! le
  have size : 0 < j.s.Q := by have := stockWidth j;omega
  refine src.owner.1.2 _ c (cd.trans_lt db) ?_ (Sprout.stamped stamp.stamp.1.2.2 size)
  rw [mul_assoc]
  exact le

end
end Gacs.Paper.Frontier.Cradle.Glass
