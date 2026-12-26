module

public import Cont.Openout

/-! **The stretch of a row with a loose start, or no end yet.** `open_stretch` asks for a clean strip of a full period. Here the strip may
end earlier. Then the row is whole up to the end of the strip, and its middle pitch has not reached the last Q ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open scoped Classical Control ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m : ℕ}

/-- **A stretch, or a row which is not yet at its end.** -/
theorem open_or (room : 400000000 ≤ j.s.plan.R) (C : Clean j z a N) (A : armSites j z a N) (m3 : highN j.s ≤ m)
    (mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
    (start : openingAge j.r j.h z (date a m))
    (clear : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (date a N)) (long : m+2*highN j.s ≤ N) :
    (∃ hi, Stretch j z (date a m) hi (j.s.Q/2) ∧ date a (m+2*highN j.s) ≤ hi ∧ date a m+(lead j.s:Time)*j.s.high ≤ hi ∧
      hi ≤ date a N ∧ hi ≤ date a (m+ripeN j) ∧ date a (m+2*highN j.s)+j.s.next.low ≤ hi) ∨
    (N < m+ripeN j ∧ j.RimStrip z (date a m) (date a N) (j.s.Q/2)) := by
  have H := highN_pos j
  rcases Nat.lt_or_ge N (m+ripeN j) with short|full
  swap
  · left
    have r2 : 2*highN j.s ≤ ripeN j := by unfold ripeN; omega
    have C1 : Clean j z a (m+ripeN j) := by have := C.part (m := 0) (n := m+ripeN j) (by omega); rwa [Nat.add_zero] at this
    obtain ⟨hi,s,h1,h2,h3,h4⟩ := open_stretch room C1 (fun b k kQ => site_trunc (A b k kQ) (by omega)) m3 mem start
      (clearBand_mono clear le_rfl (date_le.mpr full)) le_rfl
    exact ⟨hi,s,h1,h2,h3.trans (date_le.mpr full),h3,h4⟩
  have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  have s3 : 3*j.s.high ≤ date a (m+2*highN j.s) := by
    rw [← high_cast]
    unfold date
    exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
  have e : seedAt j.s (date a (m+2*highN j.s)) = date a m := by
    have := seed_date s3
    rw [e2] at this ⊢
    exact add_right_cancel this
  have young (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : members j.r j.h z w :=
    mem w d.2 (e2.le.trans (add_le_add_left d.1 _))
  have rim := rim_of_members s3 mem (by rw [e]; exact date_le.mpr (by omega)) clear
  rw [e] at rim
  have Q3 := (stages j.s).1
  have mg := Ballot.margin j.s room
  have rate := opening_rate start
  have rp := rate_process j.s
  have ages := two_dwells C long young (B := j.s.plan.R*j.s.Q/264) (by omega) (by omega)
  have first (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : j.openAge z (j.s.Q/2) w := by
    have := ages w d (j.s.Q/2) (by omega)
    unfold openAge
    omega
  have before : date a m ≤ date a (m+2*highN j.s) := date_le.mpr (by omega)
  have one : date a m+j.s.high ≤ date a (m+2*highN j.s) := by
    rw [e2,two_mul,← add_assoc]
    exact le_self_add
  have strip (t : Time) (r : t ≤ date a N) (cold : ∀ w ∈ Set.Ico (date a m) t, j.belowAt z (j.s.Q/2) w) : j.RimStrip z (date a m) t (j.s.Q/2) :=
    ⟨Gap15.affordable room,⟨by omega,by omega⟩,fun y loc v lo hi => rim.1 y loc v lo (hi.trans r),
      fun i on v pos => rim.2 i on v ⟨pos.1,pos.2.trans r⟩,
      fun v hit early => young v ⟨hit.1,early.le.trans e2.ge⟩,cold⟩
  by_cases ripe : ∃ t ∈ Set.Icc (date a m) (date a N), ¬j.belowAt z (j.s.Q/2) t
  swap
  · push Not at ripe
    exact .inr ⟨short,strip _ le_rfl fun w hw => ripe w ⟨hw.1,hw.2.le⟩⟩
  left
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first _ ⟨le_rfl,before⟩) ripe
  have dt : date a (m+2*highN j.s) ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path := strip t r cold
  have paid := path.reached (one.trans dt) (first _ ⟨le_self_add,one⟩) old
  refine ⟨t,⟨path,room,start,one.trans dt,old⟩,dt,paid,r,r.trans (date_le.mpr short.le),elapsed_loose path room e2.symm paid ?_ old⟩
  have := ages _ ⟨before,le_rfl⟩ (j.s.Q/2) (by omega)
  omega

end
end Gacs.Paper.SteadyBirth
