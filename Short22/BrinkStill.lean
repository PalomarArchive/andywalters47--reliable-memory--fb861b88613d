module

public import Short22.BrinkRead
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k E : ℕ} {a b v s t T F : Time}

theorem occupied.brink_meets (live : e.occupied F T)
    (placed : ∀ {w}, w ∈ Set.Icc F T → ∀ {m}, m < j.s.Q →
      (Seventeen.row j.A e.y w m).kind = .member ∧ (Seventeen.row j.A e.y w m).addr.val = (m:ℤ))
    (safe : j.watchedRow e.y F T)
    (room : F+349*j.s.high ≤ T) (on : k+1 < j.s.Q)
    (near : k ≤ 20 ∨ j.s.Q ≤ k+22) :
    ∃ w ∈ Set.Icc (F+41*j.s.high) (F+349*j.s.high), joint j.A e.y w k := by
  by_contra! cut
  have sum : F+41*j.s.high+308*j.s.high = F+349*j.s.high := by ring
  have open' : F ≤ F+41*j.s.high := le_self_add
  have mid : F+41*j.s.high ≤ F+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (F+41*j.s.high) (F+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have date {w} (hw : w ∈ Set.Icc (F+41*j.s.high) (F+349*j.s.high)) :
      w ∈ Set.Icc F T := ⟨open'.trans hw.1,hw.2.trans room⟩
  have name {w} (hw : w ∈ Set.Icc (F+41*j.s.high) (F+349*j.s.high))
      {m} (hm : m < j.s.Q) :
      Twelve.index (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).toHead = (m:ℤ) := by
    have := (placed (date hw) hm).2
    change (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).addr.val = (m:ℤ) at this
    rw [Twelve.index,this,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]
  have pos : 0 < j.s.Q := by omega
  rcases near with c|c
  · refine near_no_stub_left safe' c on sum.le ((live k (by omega)).during open' mid room)
      (fun w hw => ?_) (fun w hw => ?_) cut
    · unfold endCell endAddr
      rw [name hw (by omega)]
      change ¬(k:ℤ) = (j.s.Q:ℤ)-1
      omega
    unfold endCell endAddr
    rw [name hw (by omega)]
    simp
  refine near_no_stub_right safe' c on sum.le ((live (k+1) on).during open' mid room)
    (fun w hw => ?_) (fun w hw => ?_) cut
  · unfold endCell endAddr
    rw [name hw on]
    change ¬((k+1:ℕ):ℤ) = 0
    omega
  unfold endCell endAddr
  rw [name hw (by omega)]
  change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
  omega
set_option maxHeartbeats 2200000 in
theorem Urgent.brink_still (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
    (tip : r.L = 0 ∨ r.R = j.s.Q) (short : r.length ≤ 21)
    (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s (E+1)+15349*j.s.high ≤ T)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s T) (clean : j.Swept e.y r s T) :
    e.lit v := by
  let F := pace j s (E+1)
  have sf : s ≤ F := le_self_add
  have room : F+349*j.s.high+15000*j.s.high ≤ T := by
    rw [show F+349*j.s.high+15000*j.s.high=F+15349*j.s.high by ring]
    exact long
  have ft : F ≤ T := le_self_add.trans long
  have af : a ≤ F := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (le_self_add.trans (base.trans sf))))
  have warm : v+20*j.s.high ≤ s :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans base
  have full := q.brim_full_from f init big shape last seen base few ft none clean (j.no_rim _ _ _)
  have live : e.occupied F T :=
    fun k on => ⟨j.ground,ft,fun t ht => full t ht k on,fun t ht =>
      (span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last).checks _ on t
        ⟨by
          change v+45490*j.s.high+5700*j.s.high ≤ t
          rw [show v+45490*j.s.high+5700*j.s.high=v+51190*j.s.high by ring]
          exact base.trans (sf.trans ht.1),ht.2⟩⟩
  have placed {w} (hw : w ∈ Set.Icc F T) {m} (hm : m < j.s.Q) :
      (Seventeen.row j.A e.y w m).kind = .member ∧ (Seventeen.row j.A e.y w m).addr.val = (m:ℤ) := by
    have here := full _ hw m hm
    refine ⟨here,?_⟩
    by_cases out : m < r.L ∨ r.R ≤ m
    · exact q.still_at f hm (q.flank_run shape.clear ⟨hm,out⟩
        ⟨af.trans hw.1,hw.2.trans (last.trans q.room.le)⟩
        (fun k g c d => (seen k g c ⟨d.1,d.2.trans hw.2⟩).1))
    exact q.swept_aligned f clean (by omega) (by omega) warm last ⟨sf.trans hw.1,hw.2⟩ here
  have safe : j.watchedRow e.y F T := by
    intro k on
    have h := q.early_tests on last
    have after : v+45560*j.s.high ≤ F :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans sf)
    exact ⟨h.warm.trans after,fun y hy z az zt => h.test y hy z (after.trans_lt az) zt⟩
  have past : Spread.start j v ≤ F+349*j.s.high := by
    rw [Spread.beginAt]
    exact base.trans (sf.trans le_self_add)
  refine q.read_brink f short shape.clear tip past (room.trans last)
    (fun n side z d => seen n side z ⟨d.1,d.2.trans room⟩) ?_
  intro t ht
  have day : t ∈ Set.Icc F T := ⟨le_self_add.trans ht.1,ht.2.trans room⟩
  refine ⟨⟨⟨fun m hm => by simp [(placed day hm).1,Kind.live],?_⟩,fun m hm => by
    rw [Twelve.index,(placed day hm).2,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]⟩,
    fun _ hm => placed day hm⟩
  intro k on
  by_cases out : k+1 < r.L ∨ r.R ≤ k
  · exact q.near_joint f shape.clear on out ⟨af.trans day.1,day.2.trans (last.trans q.room.le)⟩
      (fun n o w y => seen n o w ⟨y.1,y.2.trans day.2⟩)
  have near : k ≤ 20 ∨ j.s.Q ≤ k+22 := by unfold Rims.length at short; omega
  obtain ⟨w,hw,meet⟩ := live.brink_meets placed safe (le_self_add.trans room) on near
  exact live.lock f on hw.1 (hw.2.trans ht.1) day.2 meet

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
