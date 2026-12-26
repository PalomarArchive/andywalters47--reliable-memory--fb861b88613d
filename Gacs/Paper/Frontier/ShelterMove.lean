module

public import Gacs.Paper.Frontier.ShelterTiming

/-! An actual integer call launches every address. The final
address-zero call at reset + 16Q is later than all of them.
We only supply a passage here. A low row at the beginning
and a high one at the end are unnecessary on this restriction. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

namespace Interval
variable {n h : ℕ}

theorem rise (p : Passage j o a b i r)
    (on : n < j.s.Q) (low : resetAge j.s r ≤ h) (high : h < heightAt j o n b) :
    ∃ date, Rise j o a b n h date := by
  have start : heightAt j o n a < h := by
    have := p.small on
    omega
  let x := point j o n
  have life : MemberRun j.A x a b := p.run on
  obtain ⟨u,c,la,last,call,before,after,_⟩ := sourceAt life
    (Ballot.notCut p.strip on p.time) h 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
    start high
  have warm := p.heated on la.le (call.before.le.trans last) (low.trans before.ge)
  have changed : j.h x c ≠ j.h x u := by
    intro same
    change ageAt j x c = h+1 at after
    unfold Ballot.ageAt at after before
    rw [same] at after
    omega
  obtain ⟨v,av,vc,sw⟩ := change_between j.ground.regular.right call.before.le changed
  obtain rfl := vc.eq_of_not_lt (fun lt => call.stable v av lt sw)
  obtain ⟨d,hd⟩ := switches_integer j.gridline sw
  subst v
  exact ⟨d,warm.trans call.before,last,sw,⟨u,warm,call,before⟩,after⟩

theorem intervalPass (p : Passage j o a b i r)
    (late : resetAge j.s r + 16*j.s.Q < heightAt j o 0 b) :
    ∃ g : Pass j o a b i r (j.RimStrip o a b i), g.cut = g.stop := by
  have h := interval j.s r p.room
  have zero : 0 < j.s.Q := by have := (stages j.s).1;omega
  have first (n : ℕ) (on : n < j.s.Q) : ∃ date, Rise j o a b n (resetAge j.s r) date := by
    have q : heightAt j o 0 b ≤ heightAt j o n b + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (p.strip.rows b ⟨le_self_add.trans p.time,le_rfl⟩).2.1 on 0 zero (by omega) (by omega)
    exact rise (o:=o) p on le_rfl (by omega)
  let boot := fun n => if z : n < j.s.Q then (first n z).choose else 0
  obtain ⟨endAt,final⟩ := rise (o:=o) p zero le_self_add late
  exact ⟨⟨p.strip,p,boot,endAt,fun n on => by
    dsimp only [boot];rw [dite_eq_left on];exact (first n on).choose_spec,
    final,endAt,le_rfl,final.ends,by rw [final.post];omega⟩,rfl⟩

end Interval
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

