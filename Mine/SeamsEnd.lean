module

public import Mine.NearQuiet
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! UNCOMPILED (written 22 Dec 2026 without a build machine; nothing here has been checked by Lean).

`NearEndSeams` cut down to clock facts, the way `near_seams_of` does it for openings two pitches clear of the
ends. An opening within one pitch of an end has no surviving pitch on one side of the seam (it touches the end) or
has only the end cell there. So the three facts that `Urgent.no_near_clock` reads off the two lips are asked for
where no lip exists: the half without a lip stays 100 ages short of the last tick, the two sides of the seam have one
colour, and the two sides of the seam start within 100000 ages. Where a lip exists these are proved here as before.
The quiet ends come from `NearHeld.quiet_end`. No rule about doomed flags or retirement is used in this file. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n N : ℕ}
  {v a b s t u w z : Time} {r r₀ : Rims j.s} {x y : ℤ}

/-- The clock facts at a seam whose opening comes within one pitch of an end. `cap` and `hue` speak only about the
side of the seam on which the opening reaches the end of the row; with `r.L = 1` or `r.R+1 = Q` they are empty. -/
structure EndClock (j : Stage p d) (x : ℤ) (r : Rims j.s) (k : ℕ) (s : Time) : Prop where
  young : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  near : (plate j x s k).age.on ≤ (plate j x s (k+1)).age.on+100000 ∧
    (plate j x s (k+1)).age.on ≤ (plate j x s k).age.on+100000
  cap : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (r.L = 0 ∧ n ≤ k) ∨ (r.R = j.s.Q ∧ k < n) →
    (∀ m < j.s.Q, (plate j x w m).age.on < j.s.U-1) → (plate j x w n).age.on+100 < j.s.U
  hue : r.L = 0 ∨ r.R = j.s.Q → ∀ w ∈ Set.Icc s (s+3590*j.s.high),
    (Seventeen.row j.A x w k).color = (Seventeen.row j.A x w (k+1)).color
  gap : |axis (plate j x (s+3076*j.s.high) (k-armLen j k true))-
      axis (plate j x (s+3076*j.s.high) (k+1+armLen j k false))| ≤
        ((armLen j k true+armLen j k false+1:ℕ):ℤ)

/-- In a held slot a seam that stays open to the reading cannot meet these clock facts: the library's duel would
close it. No distance of the opening from the ends is asked for. -/
theorem NearHeld.no_end_clock (held : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (idx : n < 1000) (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q)
    (row : ∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m)
    (cut : ∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r),
      ¬joint j.A e.y t k)
    (first : purged j.A (slot j v n)+349*j.s.high ≤ s)
    (stop : s+3590*j.s.high ≤ j.observeAt (slot j v n) r) (c : EndClock j e.y r k s) : False := by
  have big := q.core.size
  have inside := r.inside
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r) v idx
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by
    rw [←observe_end]; exact le_self_add
  have early : purged j.A (slot j v n)+41*j.s.high ≤ purged j.A (slot j v n)+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans first))))))
  have done := stop.trans (clip.trans last)
  have seen : e.planted r a (s+3590*j.s.high) :=
    fun m o t y => held.outside m o t ⟨y.1,y.2.trans (stop.trans clip)⟩
  have date {w} (hw : w ∈ Set.Icc s (s+3590*j.s.high)) :
      w ∈ Set.Icc (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) :=
    ⟨le_self_add.trans (first.trans hw.1),hw.2.trans (stop.trans clip)⟩
  have solo : Alone j e.y k s (s+3590*j.s.high) := by
    refine ⟨lo,hi,
      fun m hm => (held.full m hm).during (le_self_add.trans first) le_self_add (stop.trans clip),
      fun w hw m hm => (held.placed (date hw) hm).2,
      fun w hw => row w ⟨first.trans hw.1,hw.2.trans (stop.trans clip)⟩,
      fun w hw => cut w ⟨early.trans (first.trans hw.1),hw.2.trans stop⟩,fun w hw => ?_⟩
    by_cases tip : r.L = 0 ∨ r.R = j.s.Q
    · exact c.hue tip w hw
    exact q.near_seam_hue cover seen (by omega) (by omega) (by omega) ⟨as.trans hw.1,hw.2⟩
      (done.trans q.room.le) (row w ⟨first.trans hw.1,hw.2.trans (stop.trans clip)⟩)
  have size : 2000000 < j.s.U := by
    have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=0) (by omega)
    omega
  have flanks (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (m) (on : m < j.s.Q)
      (out : m < r.L ∨ r.R ≤ m) : (plate j e.y w m).age.on+4*j.s.Q < j.s.U :=
    q.near_age cover ⟨on,out⟩ ⟨as.trans hw.1,hw.2.trans (done.trans q.room.le)⟩ (hw.2.trans done)
      (fun l o z y => seen l o z ⟨y.1,y.2.trans hw.2⟩)
  have cap (w) (hw : w ∈ Set.Icc s (s+3590*j.s.high)) (m) (on : m < j.s.Q)
      (low : ∀ l < j.s.Q, (plate j e.y w l).age.on < j.s.U-1) :
      (plate j e.y w m).age.on+100 < j.s.U := by
    by_cases out : m < r.L ∨ r.R ≤ m
    · have := flanks w hw m on out
      omega
    rcases le_or_gt m k with side|side
    · by_cases tip : r.L = 0
      · exact c.cap w hw m on (.inl ⟨tip,side⟩) low
      have := flanks w hw (r.L-1) (by omega) (.inl (by omega))
      have := solo.half hw low (m:=r.L-1) (n:=m) (by omega) on (.inl side)
      omega
    by_cases tip : r.R = j.s.Q
    · exact c.cap w hw m on (.inr ⟨tip,side⟩) low
    have := flanks w hw r.R (by omega) (.inr le_rfl)
    have := solo.half hw low (m:=m) (n:=r.R) (by omega) (by omega) (.inr side)
    omega
  have all := solo.stay_low_long size le_rfl c.young c.near cap
  have duel := solo.shore le_rfl size (fun w hw => (all w hw).1) (fun w hw => (all w hw).2)
    (fun w hw side _ => held.quiet_end q f idx side (date hw))
  exact duel.sample.not_ge c.gap
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- Input 3c as clocks. Under the hypotheses of `NearEndSeams`, and for a seam that is open up to the reading,
there is a start s with the clock facts of `EndClock`. -/
def NearEndClocks : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → (r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'),
        ¬joint j.A e.y t k) →
      ∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧ EndClock j e.y r' k s

/-- The seam of an opening at an end from its clock facts. -/
theorem near_end_seams_of_clocks (h : NearEndClocks) : NearEndSeams := by
  intro g j init e req i v a b r rem tip dark r' cover edge n idx held k lo hi kl kr row
  by_contra! cut
  obtain ⟨s,first,stop,clock⟩ :=
    h g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row cut
  exact held.no_end_clock rem.toUrgent (Stage.paid (Assembly.receiver.room g) j) cover idx lo hi row cut
    first stop clock
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.no_end_clock
#print axioms Gacs.Paper.Frontier.GTargets.near_end_seams_of_clocks
