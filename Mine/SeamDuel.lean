module

public import Mine.SeamHue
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

/-! The seam needs no later survival. A calm, full slot already contains a 3119-dwell stretch before its
observation date in which the row is occupied, every other pair is joined and the open pair stays open.
That is the library's `Duel`, so the seam closes unless the two clocks 20 pitches out differ by more than
41 heights. Hence the colour, death bill, commonOn layerOn, grant order, mark reserve and closeness fields of
`SeamLocal` are not needed: only a clock comparison is. Building the `Duel` uses no marker rule; only the
library's `Duel.sample` does. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n : ℕ}
  {v a b s t u w z : Time} {r : Rims j.s} {x : ℤ}

/-- From 349 dwells after the purge on, the open pair is the only open one. -/
theorem occupied.single_early (full : e.occupied (purged j.A u) z) (f : funded j.s)
    (l : 0 < r.L) (h : r.R < j.s.Q)
    (safe : j.watchedRow e.y (purged j.A u) z) (kept : Retained j.A e.y (purged j.A u) z)
    (room : purged j.A u+349*j.s.high ≤ z)
    (kl : r.L ≤ k+1) (kr : k < r.R)
    (cut : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high),
      ¬joint j.A e.y w k)
    (nl : r.L ≤ n+1) (nr : n < r.R) (ne : n ≠ k) :
    ∀ t ∈ Set.Icc (purged j.A u+349*j.s.high) z, joint j.A e.y t n := by
  have width := r.middle l h
  unfold delta at width
  have sum : purged j.A u+41*j.s.high+308*j.s.high = purged j.A u+349*j.s.high := by ring
  have open' : purged j.A u ≤ purged j.A u+41*j.s.high := le_self_add
  have mid : purged j.A u+41*j.s.high ≤ purged j.A u+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have solo {q m : ℕ} (ql : r.L ≤ q+1) (mr : m < r.R) (qm : q < m)
      (one : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high),
        ¬joint j.A e.y w q)
      (two : ∀ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high),
        ¬joint j.A e.y w m) : False := by
    have on : q+1 < j.s.Q := by omega
    have run := full (q+1) on
    refine no_island safe' qm (by omega) (by omega) sum.le
      (run.during open' mid room) ?_ one two
    intro w hw
    have az := open'.trans hw.1
    have zt := hw.2.trans room
    have m := run.live w ⟨az,zt⟩
    exact Spread.here.facing (dir:=false) ⟨m,kept.aligned _ on w az zt m⟩ on (Nat.succ_pos _)
  have met : ∃ w ∈ Set.Icc (purged j.A u+41*j.s.high) (purged j.A u+349*j.s.high),
      joint j.A e.y w n := by
    by_contra! no
    rcases lt_or_gt_of_ne ne with c|c
    · exact solo nl kr c no cut
    exact solo kl nr c cut no
  obtain ⟨w,hw,meet⟩ := met
  intro t ht
  exact full.lock f (by omega) hw.1 (hw.2.trans ht.1) ht.2 meet

/-- The strike lies inside the opening, so the opening is not empty. -/
theorem Remaining.wide_opening {r₀ r : Rims j.s} (q : e.Remaining i v a b r₀) (cover : e.contained r) :
    1 ≤ r.length := by
  obtain ⟨k,on,hit⟩ := q.hitSite
  by_contra! none
  unfold Rims.length at none
  exact (cover k on (by have := r.le; omega)).2.1 hit

/-- What a calm full unlit slot gives long before its observation date. -/
structure Lone (j : Stage p d) (x : ℤ) (k : ℕ) (s t : Time) : Prop where
  L : 45 ≤ k
  R : k+46 < j.s.Q
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) s t
  pos : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (Seventeen.row j.A x w n).addr.val = (n:ℤ)
  paired : ∀ w ∈ Set.Icc s t, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  apart : ∀ w ∈ Set.Icc s t, ¬joint j.A x w k
  hue : ∀ w ∈ Set.Icc s t,
    (Seventeen.row j.A x w k).color = (Seventeen.row j.A x w (k+1)).color

theorem warm_split (len : 1 ≤ r.length) (short : r.length ≤ 21) :
    purged j.A u+349*j.s.high+3119*j.s.high ≤ j.observeAt u r := by
  rw [observeAt,serviceTail,ite_eq_left short]
  change _ ≤ purged j.A u+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+168*j.s.high)
  have one : (1:Time) ≤ (r.length:Time) := by exact_mod_cast len
  calc
    _ = purged j.A u+3468*j.s.high := by ring
    _ ≤ purged j.A u+5293*j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    _ = purged j.A u+1*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+168*j.s.high) := by ring
    _ ≤ _ := by gcongr

/-- The lone open pair, from 349 dwells after the purge to the observation date. -/
theorem Calm.lone {r₀ : Rims j.s} (q : e.Remaining i v a b r₀) (f : funded j.s) (shape : e.Lane r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (index : n < 1100) (c : e.Calm r a (slot j v n))
    (full : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r))
    (kl : r.L ≤ k+1) (kr : k < r.R)
    (joined : ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m)
    (dark : ¬e.lit v) :
    Lone j e.y k (purged j.A (slot j v n)+349*j.s.high) (j.observeAt (slot j v n) r) := by
  have l₀ : 0 < r.L := by omega
  have h₀ : r.R < j.s.Q := by omega
  have q' := q.toUrgent
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l₀ h₀ index
  have stay : Chain.stays j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) := by
    by_contra no
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing no
    exact c.held k low high ⟨w,date,sw,gone,old⟩
  have kept := q'.ridge_held f shape.l shape.h shape.cover (le_self_add.trans start) last
    c.outside stay
  have safe := watch_attempt q'.hit q'.room (le_self_add.trans start) last
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by
    rw [←observe_end]; exact le_self_add
  have split := warm_split (j:=j) (u:=slot j v n) (q.wide_opening shape.cover) (r.middle l₀ h₀)
  have open' : purged j.A (slot j v n)+349*j.s.high ≤ j.observeAt (slot j v n) r :=
    le_self_add.trans split
  have early : purged j.A (slot j v n)+41*j.s.high ≤ purged j.A (slot j v n)+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have lo : a ≤ purged j.A (slot j v n) := le_self_add.trans (q'.land.near.le.trans
    (q'.land.drySide.le.trans (le_self_add.trans (start.trans le_self_add))))
  have placed (t) (ht : t ∈ Set.Icc (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r))
      (m) (hm : m < j.s.Q) : (Seventeen.row j.A e.y t m).kind = .member ∧
        (Seventeen.row j.A e.y t m).addr.val = (m:ℤ) := by
    have live := (full m hm).live t ht
    exact ⟨live,kept.aligned m hm t ht.1 ht.2 live⟩
  have apart : ∀ w ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r),
      ¬joint j.A e.y w k := by
    intro w hw meet
    refine dark (q'.observed_by f l₀ h₀ shape.cover start last c.outside fun t ht => ?_)
    have date : t ∈ Set.Icc (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) :=
      ⟨le_self_add.trans (hw.1.trans (hw.2.trans ht.1)),ht.2⟩
    refine ⟨⟨⟨fun m hm => by simp [(placed t date m hm).1,Kind.live],fun m hm => ?_⟩,
      fun m hm => ?_⟩,placed t date⟩
    · by_cases eq : m = k
      · subst eq
        exact full.lock f hm hw.1 (hw.2.trans ht.1) ht.2 meet
      exact joined t ht m hm eq
    rw [Twelve.index,(placed t date m hm).2,Int.emod_eq_of_lt (by omega) (by omega)]
  have all : ∀ w ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.observeAt (slot j v n) r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m := by
    intro w hw m hm ne
    by_cases out : m+1 < r.L ∨ r.R ≤ m
    · exact q'.ridge_joint f shape.cover hm out ⟨lo.trans (le_self_add.trans hw.1),
        hw.2.trans (clip.trans (last.trans q'.room.le))⟩
        (fun n o w y => c.outside n o w ⟨y.1,y.2.trans (hw.2.trans clip)⟩)
    exact full.single_early f l₀ h₀ safe kept (open'.trans clip) kl kr
      (fun w hw => apart w ⟨hw.1,hw.2.trans open'⟩) (by omega) (by omega) ne w ⟨hw.1,hw.2.trans clip⟩
  refine ⟨by omega,by omega,fun m hm => (full m hm).during le_self_add open' clip,
    fun w hw m hm => (placed w ⟨le_self_add.trans hw.1,hw.2.trans clip⟩ m hm).2,all,
    fun w hw => apart w ⟨early.trans hw.1,hw.2⟩,fun w hw => ?_⟩
  exact q'.seam_hue shape.cover c.outside l₀ h₀ (by omega)
    ⟨lo.trans (le_self_add.trans hw.1),hw.2.trans clip⟩ (last.trans q'.room.le) (all w hw)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Calm.lone
