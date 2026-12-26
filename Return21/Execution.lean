module

public import Return21.Source
public import Gacs.Paper.Frontier.RainGlassTimeline
public import Gacs.Paper.Frontier.RainGlassTwo

/-! §19.13. The first integral date of the final ramp is strictly
later than the non-Mark. Its preceding integer is therefore covered
by the pointwise surveys. Roll back to that integer, then run the
actual program through all three ballot ranges. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k : ℕ} {dye : Bool}


theorem ReturnWindow.survey (win : ReturnWindow j o p h) (done : t ≤ h)
    (after : p ≤ t+2*j.s.high) (floor : 2*j.s.high ≤ a) (span : t ≤ a+reachSpan j.s) :
    Splice.Survey j o a t :=
  fun i on => ⟨win.clear t done after i on,floor,span⟩

theorem ReturnWindow.view (win : ReturnWindow j o p h) (done : t ≤ h)
    (after : p ≤ t+2*j.s.high) (floor : 2*j.s.high ≤ t) (on : i < j.s.Q) :
    viewed j.A (pitch j o i) t := by
  have search := win.survey done after floor le_self_add
  exact (search.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 t ⟨le_rfl,le_rfl⟩

namespace ReturnRow
variable (row : ReturnRow j o p b h a u dye)
include row

theorem stop : u ≤ h := le_self_add.trans (row.date.le.trans row.done)

theorem past : a+j.s.high < u :=
  (add_le_add_right (le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 267)) _).trans_lt row.ready

theorem passage : ∃ v, p ≤ v+2*j.s.high ∧ Splice.Passage j o v u dye := by
  have funds := Ridge.Sprout.funds j
  have full := row.voted
  have pu : p ≤ u := row.start.trans (le_self_add.trans row.ready.le)
  obtain ⟨n,ramp,minimal⟩ := Splice.pivot j row.past full
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have lag : p < (n:Time) := by
    by_contra! le
    exact row.window.absent dye (ramp.2 p ⟨le,pu⟩)
  have pos : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have units : (1:Time) ≤ j.s.Q := by
    exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
  have gap : 1200*j.s.high < n := row.window.ready.trans_lt lag
  cases n with
  | zero => simp at gap
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change 1200*j.s.high < t at gap
    let a₀ := t-400*j.s.high
    have back : a₀+400*j.s.high = t :=
      tsub_add_cancel_of_le (by (rify at gap pos ⊢;linarith only [gap,pos]))
    have floor : 2*j.s.high ≤ a₀ := by (rify at back gap pos ⊢;linarith only [back,gap,pos])
    have lag' : a₀+267*j.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan j.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    change p < t at lag
    have start : p ≤ v+2*j.s.high := by
      rify at lag tk pos ⊢;linarith only [lag,tk,pos]
    have survey := row.window.survey (ramp.1.trans row.stop) (lag.le.trans le_self_add) floor window
    have below : ¬Mark j o v dye (12000*j.s.Q) := stepBack ramp minimal
    have retreat := rollback j funds survey last
    have fee : 12000*j.s.Q ≤ lossJ j.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,start,earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),
      ?_,fun i site => (full i site).2,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro k edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 k edge
      have spread := (retreat v lag' earlier.le).2 i site k edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change j.s.U-1 ≤ posAge j (pitch j o k) v + 12000*j.s.Q
      unfold Rain.base at late
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

theorem execute :
    ∃ v, Studio j o v u dye ∧ Two (a:=Ribbon.receiver305 g) j o v u := by
  obtain ⟨v,start,run⟩ := row.passage
  have studio : Studio j o v u dye := by
    refine ⟨run,?_⟩
    intro i site t where₀
    exact row.window.view (where₀.2.trans row.stop) (start.trans (add_le_add_left where₀.1 _))
      (run.floor.trans where₀.1) site
  have ok : Checkpoints j o v u := by
    intro w t opens paid ends
    have units : (1:Time) ≤ j.s.Q := by
      exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
    have vt : v ≤ t := opens.trans (le_self_add.trans paid.le)
    apply row.window.survey (ends.trans row.stop) (start.trans (add_le_add_left vt _))
      (run.floor.trans opens)
    rw [←paid]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((by norm_num : (268:Time) ≤ 10000000).trans
        (le_mul_of_one_le_right zero_le units)) zero_le) _
  exact ⟨v,studio,two (Ribbon.receiver305 g) j studio (Ridge.Sprout.funds j) ok⟩

end ReturnRow

end
end Gacs.Paper.Frontier.Cradle.Glass

