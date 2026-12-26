module

public import Mine.Trace
public import Gacs.Paper.S17.FinalService
public import Mine.Island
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

/-! A full, calm row has at most one open seam: a block between two seams would be an island of at
most 21 pitches, and its end pitch would be lost within 308 upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k m : ℕ} {a t : Time}

theorem step_pitch (j : Stage p d) (x : ℤ) (k n : ℕ) :
    stepTo j.A (Seventeen.baseAt j.A x k) true n = Seventeen.baseAt j.A x (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have next : Gap15.near j.A (Seventeen.baseAt j.A x k) true = Seventeen.baseAt j.A x (k+1) := by
      simp [Gap15.near,Ten.shift,Seventeen.baseAt]
      ring
    rw [stepTo,next,ih]
    congr 1
    omega

theorem no_island (safe : j.watchedRow x a t) (km : k < m) (narrow : m ≤ k+21) (last : m < j.s.Q)
    (long : a+308*j.s.high ≤ t)
    (stay : MemberRun j.A (Seventeen.baseAt j.A x (k+1)) a t)
    (inner : ∀ u ∈ Set.Icc a t, ¬endCell false (atCell j.A ⟨Seventeen.baseAt j.A x (k+1),u⟩).toHead)
    (left : ∀ u ∈ Set.Icc a t, ¬joint j.A x u k) (right : ∀ u ∈ Set.Icc a t, ¬joint j.A x u m) :
    False := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt km
  have pitch (i : ℕ) (hi : i ≤ n) : k+1+i < j.s.Q := by omega
  have up : Gap15.near j.A (Seventeen.baseAt j.A x (k+1+n)) true =
      Seventeen.baseAt j.A x (k+1+n+1) := by
    simp [Gap15.near,Ten.shift,Seventeen.baseAt]
    ring
  have down : Gap15.near j.A (Seventeen.baseAt j.A x (k+1)) (!true) = Seventeen.baseAt j.A x k := by
    simp [Gap15.near,Ten.shift,Seventeen.baseAt]
    ring
  refine absurd (island_recent (A:=j.A) (j:=true) (n:=n) (actualPurge j) j.ground
    (actualStrict j).watch (by unfold delta; omega) (stay.during le_self_add ?_ le_rfl).run ?_ ?_ ?_
    (fun u au ut => inner u ⟨au,ut⟩) (fun u au ut => stay.live u ⟨au,ut⟩)) (not_lt.mpr long)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  · intro i hi u au ut v vu uv
    rw [step_pitch]
    refine (safe _ (pitch i hi)).test _ (.inl rfl) v ?_ (vu.trans ut)
    have av : a < v := lt_of_add_lt_add_right (au.trans_lt uv)
    exact av.trans_le le_self_add
  · intro u au ut
    rw [step_pitch,up]
    have cut := right u ⟨au,ut⟩
    rw [show k+n+1 = k+1+n by omega] at cut
    exact cut
  intro u au ut link
  rw [down] at link
  exact left u ⟨au,ut⟩ (Thirteen.swap _ _ _ link)

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {i : ℕ} {v b u : Time} {r : Rims j.s}

/-- On a full row that keeps its members, an open pair is the only one. -/
theorem occupied.single (full : e.occupied (purged j.A u) (j.warmEnd u r)) (f : funded j.s)
    (l : 0 < r.L) (h : r.R < j.s.Q)
    (safe : j.watchedRow e.y (purged j.A u) (j.warmEnd u r))
    (kept : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    {k : ℕ} (kl : r.L ≤ k+1) (kr : k < r.R)
    (cut : ∀ z ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y z k)
    {n : ℕ} (nl : r.L ≤ n+1) (nr : n < r.R) (ne : n ≠ k) :
    ∀ t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r), joint j.A e.y t n := by
  have width := r.middle l h
  unfold delta at width
  have clip : j.observeAt u r ≤ j.warmEnd u r := by rw [←observe_end]; exact le_self_add
  have warm : purged j.A u+41*j.s.high+308*j.s.high ≤ j.observeAt u r := by
    have near : 349*j.s.high ≤ 2772*j.A.M.P.upper :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have base : purged j.A u ≤ rounds j.A (purged j.A u) r.length := by
      unfold rounds
      exact le_self_add
    have sum : purged j.A u+41*j.s.high+308*j.s.high = purged j.A u+349*j.s.high := by
      rw [add_assoc,←add_mul]
      norm_num
    rw [sum]
    have mid : purged j.A u+349*j.s.high ≤ settledAt j.A u r := by
      unfold settledAt
      exact add_le_add base near
    unfold observeAt
    exact mid.trans le_self_add
  have open' : purged j.A u ≤ purged j.A u+41*j.s.high := le_self_add
  have safe' : j.watchedRow e.y (purged j.A u+41*j.s.high) (j.observeAt u r) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans clip)⟩
  have solo {q m : ℕ} (ql : r.L ≤ q+1) (mr : m < r.R) (qm : q < m)
      (one : ∀ z ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y z q)
      (two : ∀ z ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), ¬joint j.A e.y z m) :
      False := by
    have on : q+1 < j.s.Q := by omega
    have run := full (q+1) on
    refine no_island safe' qm (by omega) (by omega) warm
      ((run.until (open'.trans (le_self_add.trans warm)) clip).during open'
        (le_self_add.trans warm) le_rfl) ?_ one two
    intro z hz
    have az := open'.trans hz.1
    have zt := hz.2.trans clip
    have m := run.live z ⟨az,zt⟩
    exact Spread.here.facing (dir:=false) ⟨m,kept.aligned _ on z az zt m⟩ on (Nat.succ_pos _)
  have met : ∃ z ∈ Set.Icc (purged j.A u+41*j.s.high) (j.observeAt u r), joint j.A e.y z n := by
    by_contra! no
    rcases lt_or_gt_of_ne ne with c|c
    · exact solo nl kr c no cut
    exact solo kl nr c cut no
  obtain ⟨z,hz,meet⟩ := met
  intro t ht
  exact full.lock f (by omega) hz.1 (hz.2.trans ht.1) ht.2 meet
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.no_island
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.occupied.single
