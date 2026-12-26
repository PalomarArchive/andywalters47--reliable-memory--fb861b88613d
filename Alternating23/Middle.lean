module

public import Alternating23.Clock
public import Sunrise23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Alternating23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Gap15 Seventeen.Locus
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime WorkBand.Loading WorkBand.Loading.Post
open Gacs.Paper.Uniform Live
open Sunrise23
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000

variable {g : Goal} {j : MachineStage g}
    {e : j.Task} {k : Bool} {y : ℤ} {a b c d t hi : Time}

def raw (e : j.Task) (k : Bool) (t : Time) :=
  Ten.port j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x k

theorem within (low : soon g j e t) : t < e.u+j.s.next.low := by
  have price : j.s.next.low/16 < j.s.next.low := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h := (limits j.s.next).2.2.1
    rw [← NNReal.coe_lt_coe] at h
    push_cast at h
    linarith
  exact low.2.trans_lt (add_lt_add_right price _)

/-- At a near base the first actual change into an occupied letter
in the early window fixes it until the end of that window. -/
theorem persists (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x k y)
    (lo : soon g j e a) (hi₀ : soon g j e c)
    (ab : a ≤ b) (bc : b ≤ c)
    (shown : j.U.L.present (decoded j.r j.h y b))
    (changed : decoded j.r j.h y b ≠ decoded j.r j.h y a) :
    decoded j.r j.h y c = decoded j.r j.h y b := by
  have grid := Nineteen.decoded_grid j.r j.h j.gridline
  have right := right_discrete grid
  have finite := finite_discrete grid
  obtain ⟨s,sb,stamp,eq,last⟩ := Thirteen.latest right finite y b
  obtain ⟨r,ar,rb,hit⟩ := Thirteen.change_between right ab changed
  have after := ar.trans_le (last r rb hit)
  have date : soon g j e s := ⟨lo.1.trans after,sb.trans (bc.trans hi₀.2)⟩
  erw [eq] at shown ⊢
  by_contra bad
  obtain ⟨w,sw,wc,switched⟩ := Thirteen.change_between right (sb.trans bc) bad
  let S := (finite y c).toFinset.filter fun t => s < t
  have mem (t : Time) : t ∈ S ↔ t ≤ c ∧ switch (decoded j.r j.h) y t ∧ s < t := by
    simp [S,and_assoc]
  obtain ⟨v,p,m⟩ := Finset.exists_min_image S id ⟨w,(mem w).mpr ⟨wc,switched,sw⟩⟩
  obtain ⟨vc,actual,sv⟩ := (mem v).mp p
  have next : Seven.nextSwitch (decoded j.r j.h) y s v := by
    refine ⟨sv,actual,fun z sz move => ?_⟩
    rcases le_total z c with zc|cz
    · exact m z ((mem z).mpr ⟨zc,move,sz⟩)
    exact vc.trans cz
  have paid := neighbor_dwell g j e init wide near date
    ⟨date.1.trans sv,vc.trans hi₀.2⟩ stamp shown next
  exact (within hi₀).not_ge ((add_le_add_left date.1.le _).trans (paid.trans vc))

theorem middle (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (lo : soon g j e a) (hi₀ : soon g j e c) (ab : a ≤ b) (bc : b ≤ c)
    (left : raw e k a ≠ raw e k b) (right : raw e k b ≠ raw e k c) :
    raw e k b = (j.U.L.vacancy.vac,false) := by
  by_contra live
  have pos : ∃ y, Ten.nearSide j.s.next.B e.x k y ∧
        j.U.L.present (decoded j.r j.h y b) := by
    unfold raw Ten.port at live
    split at live
    · rename_i hit
      exact ⟨hit.choose,hit.choose_spec.2.2.1,hit.choose_spec.2.1⟩
    exact (live rfl).elim
  obtain ⟨y,near,shown⟩ := pos
  have time : c < e.v := (within hi₀).trans_le (home_dwell g j e init)
  have same (t : Time) (low : a ≤ t) (high : t ≤ c)
      (eq : decoded j.r j.h y t = decoded j.r j.h y b) :
      raw e k t = raw e k b := by
    have present : j.U.L.present (decoded j.r j.h y t) := eq.symm ▸ shown
    have home : decoded j.r j.h e.x t = decoded j.r j.h e.x b :=
      (Fourteen.throughout (right_discrete (Nineteen.decoded_grid j.r j.h j.gridline)) e.event.2.2.1
        (lo.1.le.trans low) (high.trans_lt time)).trans
        (Fourteen.throughout (right_discrete (Nineteen.decoded_grid j.r j.h j.gridline)) e.event.2.2.1
          (lo.1.le.trans ab) (bc.trans_lt time)).symm
    refine (MailTime.Floor.located g j e wide near ⟨lo.1.trans_le low,high.trans_lt time⟩ present).trans
      (Eq.trans ?_ (MailTime.Floor.located g j e wide near ⟨lo.1.trans_le ab,bc.trans_lt time⟩ shown).symm)
    exact congrArg₂ (fun u v => (v,decide (y = Ten.shift e.x k j.s.next.B ∧ j.U.L.fits u v))) home eq
  have changed : decoded j.r j.h y b ≠ decoded j.r j.h y a :=
    fun eq => left (same a le_rfl (ab.trans bc) eq.symm)
  exact (right (same c (ab.trans bc) le_rfl
    (persists init wide near lo hi₀ ab bc shown changed)).symm).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Alternating23
