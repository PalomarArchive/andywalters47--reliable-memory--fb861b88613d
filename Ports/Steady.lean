module

public import Ports.Sample
public import Ports.Sides

/-! CLAUDE_1, 24 December 2026. §§10.4, 19.5, 20.7. **A sample sees one letter.** While all cells of a colony may send, none
of them is young, so the colony captures no word; the word it shows is the one it showed when the sample began. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o : ℤ} {a b d f f' t v₀ : Time}

/-- A row which may send captures nothing. -/
theorem Ready.no_capture (r : Ready j o t) : ¬captures j.r j.h o t := by
  intro cap
  have low := (cap.2.1 t le_rfl le_self_add).2
  have big := (stages j.s).1
  have gate := r.2 (j.s.Q/2) (by omega)
  have margin := (shares j).2.2.2
  simp only [Uniform.Live.safe,decide_eq_true_eq] at gate
  change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  omega

/-- Without a capture between them, two dates have the same current word. -/
theorem same_word (ab : a ≤ b) (none : ∀ t ∈ Set.Ioc a b, ¬captures j.r j.h o t)
    (ca : currentWord j.r j.h o f a) (cb : currentWord j.r j.h o f' b) : f = f' := by
  have early : f' ≤ a := le_of_not_gt fun h => none f' ⟨h,cb.1.2.1⟩ cb.1.1
  have one : f' ≤ f := le_of_not_gt fun h => ca.2 f' h
    ⟨cb.1.1,early,ab.trans cb.1.2.2.1,fun t ht => cb.1.2.2.2 t ⟨ht.1,ht.2.trans ab⟩⟩
  refine le_antisymm (le_of_not_gt fun h => cb.2 f h ⟨ca.1.1,ca.1.2.1.trans ab,?_,fun t ht => ?_⟩) one
  · exact cb.1.2.2.1.trans (add_le_add_left one _)
  obtain ⟨z,fz,zt,life,cand⟩ := cb.1.2.2.2 t ⟨one.trans ht.1,ht.2⟩
  rcases le_total f z with h'|h'
  · exact ⟨z,h',zt,life,cand⟩
  exact ⟨f,le_rfl,ht.1,life.trans_le (add_le_add_left h' _),ca.1.1.1⟩

/-- A ready row has a cell which passes the gate. -/
theorem Ready.cell (r : Ready j o t) :
    ∃ x, belonging j.A o x t ∧ Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true := by
  have big := (stages j.s).1
  exact ⟨_,row_mem r.1.cohort (i:=0) (by omega),r.2 0 (by omega)⟩

/-- **The neighbour shows one letter throughout a sample** in which all its cells may send. -/
theorem steady (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (side : Ten.nearSide j.s.next.B e.x k o) (ab : a ≤ b)
    (soon : ∀ t ∈ Set.Icc a b, MailTime.soon g j e t) (start : e.u ≤ d)
    (off : b+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) (early : e.u+12000000000*halfRead j.s ≤ a)
    (room : d+100*j.s.high+12000000000*halfRead j.s ≤ a) (ready : ∀ t ∈ Set.Icc a b, Ready j o t) :
    ∃ f, ∀ t ∈ Set.Icc a b, WorkBand.Cycle.Deposit.Airing e o v₀ d t ∧ currentWord j.r j.h o f t ∧
      j.paints (decoded j.r j.h o t) (wordOf j o f) := by
  have air (t) (ht : t ∈ Set.Icc a b) : WorkBand.Cycle.Deposit.Airing e o v₀ d t :=
    ⟨soon t ht,start,off.imp_left (le_trans (add_le_add_left ht.2 _)),early.trans ht.1,room.trans ht.1,(ready t ht).cell⟩
  have word (t) (ht : t ∈ Set.Icc a b) : ∃ f, currentWord j.r j.h o f t ∧ j.paints (decoded j.r j.h o t) (wordOf j o f) := by
    have A := air t ht
    obtain ⟨x,here,gate⟩ := A.cell
    exact (told init wide near hit side A.soon A.start A.off A.early A.room here gate).2
  obtain ⟨f,cf,_⟩ := word a ⟨le_rfl,ab⟩
  refine ⟨f,fun t ht => ?_⟩
  obtain ⟨f',cf',ef'⟩ := word t ht
  have same := same_word ht.1 (fun s hs => (ready s ⟨hs.1.le,hs.2.trans ht.2⟩).no_capture) cf cf'
  subst same
  exact ⟨air t ht,cf',ef'⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.steady
