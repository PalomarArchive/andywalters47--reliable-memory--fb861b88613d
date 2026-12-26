module

public import Renewal21.Continuity

/-! §19.5. The last strict packet fits within one upper period. If
there is only one recent packet its actual occupancy is indispensable. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {a t v u w : Time}


theorem recent_packet (r : j.DryAnchor o a u v) (long : u+j.s.next.high ≤ v) :
    ∃ q ∈ Set.Ioo u v, v ≤ q+j.s.next.high ∧ captures j.r j.h o q := by
  obtain ⟨d,eq⟩ := exists_add_of_le long
  let b := u+d
  have endAt : b+j.s.next.high = v := (add_right_comm _ _ _).trans eq.symm
  have ab : a ≤ b := (le_self_add.trans r.early).trans le_self_add
  have dry : j.clearBand o b v := fun y h z l k => r.dry y h z (ab.trans_lt l) k
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  obtain ⟨q,early,qv,stamp⟩ := j.dry_capture room fund dry endAt.symm
    (fun z h => renewed_rows r z ⟨le_self_add.trans h.1,h.2⟩)
  have bq : b < q := le_self_add.trans_lt early
  exact ⟨q,⟨le_self_add.trans_lt bq,qv⟩,endAt.ge.trans (add_le_add_left bq.le _),stamp⟩

theorem last_occupied (r : j.DryAnchor o a u v)
    (ready : j.U.L.present (fromRow j.r j.h o u) ∨ u+j.s.next.high ≤ v ∨
      ∃ q ∈ Set.Ioo u v, captures j.r j.h o q) :
    ∃ w, w < v ∧ v ≤ w+j.s.next.high ∧ captures j.r j.h o w ∧
      linkedDates j.r j.h o w v ∧ (∀ q, w < q → q < v → ¬captures j.r j.h o q) ∧
      j.U.L.present (fromRow j.r j.h o w) := by
  obtain ⟨w,uw,wv,stamp,last⟩ := j.latest_before r.first r.before
  have latest (q : Time) (qv : q < v) (c : captures j.r j.h o q) : q ≤ w :=
    le_of_not_gt fun h => last q h qv c
  have recent : v ≤ w+j.s.next.high ∧ (u+j.s.next.high ≤ v → u < w) := by
    rcases lt_or_ge v (u+j.s.next.high) with short|long
    · exact ⟨short.le.trans (add_le_add_left uw _),fun h => (short.not_ge h).elim⟩
    obtain ⟨q,d,near,cap⟩ := recent_packet r long
    have qw := latest q d.2 cap
    exact ⟨near.trans (add_le_add_left qw _),fun _ => d.1.trans_le qw⟩
  have dates := renewed_links r
  refine ⟨w,wv,recent.1,stamp,dates.start_at uw stamp.1,last,?_⟩
  rcases uw.eq_or_lt with eq|lt
  · subst w
    rcases ready with occupied|long|⟨q,d,h⟩
    · exact occupied
    · exact (lt_irrefl _ (recent.2 long)).elim
    exact (d.1.not_ge (latest q d.2 h)).elim
  obtain ⟨p,up,pw,cap,between⟩ := j.latest_before r.first lt
  exact dry_occupied (a:=a) (u:=p) (v:=v)
    ⟨r.dry,r.early.trans up,cap,stamp,pw,wv,between,last,dates.start_at up cap.1⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
