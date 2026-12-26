module

public import Anchor22.FlankSweep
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

/-! The earlier filling calculation uses only exterior membership,
including for the real sticky support test at the final call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}

/-- LiveBid makes a withdrawn, still-visible Member bid impossible,
independently of whether the displayed record has a producer. -/
theorem no_rim (j : Stage p d) (o : ℤ) (a b : Time) : ¬j.RimLate o a b := by
  rintro ⟨_,z,_,t,_,_,_,_,_,_,_,_,_,_,_,shown,bad⟩
  exact bad ((j.cell (j.h z t)).2.member_eligible false shown)

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E : ℕ} {a b c g s t u v w : Time}

namespace Urgent
variable (q : e.Urgent i v a b)
include q
/-- The held row of a slot around a swept opening without loss. -/
theorem kept_by_flanks (f : funded j.s) (cover : e.nearClear r) (later : v ≤ u)
    (last : t ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a t) (clean : j.Swept e.y r (purged j.A u) t)
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ t → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ t → member j.A (Seventeen.baseAt j.A e.y n) h) :
    Retained j.A e.y (purged j.A u) t := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have warm : v+20*j.s.high ≤ purged j.A u := by
    change v+20*j.s.high ≤ u+5700*j.s.high
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  constructor
  · intro n on c start stop live h ch ht
    by_cases out : n < r.L ∨ r.R ≤ n
    · exact (seen _ ⟨on,out⟩ h ⟨lo.trans (start.trans ch),ht⟩)
    exact inside n (by omega) (by omega) c start stop live h ch ht
  intro n on z start ht live
  by_cases out : n < r.L ∨ r.R ≤ n
  · exact q.still_at f on (q.flank_run cover ⟨on,out⟩
      ⟨lo.trans start,ht.trans (last.trans q.room.le)⟩
      (fun k g c d => seen k g c ⟨d.1,d.2.trans ht⟩))
  exact q.swept_aligned f clean (by omega) (by omega) warm last ⟨start,ht⟩ live

end Urgent

theorem Urgent.fixed_by_flanks (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (later : v+45490*j.s.high ≤ u)
    (ord : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a t)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) t)
    (still : ¬e.arrival r (purged j.A u) t) (clean : j.Swept e.y r (purged j.A u) t) :
    Support.Fixed j e.y r (purged j.A u) t := by
  have date : v ≤ u := le_self_add.trans later
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (date.trans le_self_add)))
  have ext (k) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    (seen k ⟨on,out⟩ _ ⟨lo,ord⟩)
  refine ⟨ord,span_rows q.hit q.room date last,
    q.kept_by_flanks f shape.clear date last seen clean ?_,ext,?_,?_⟩
  · intro n ln nr c uc _ live h ch ht
    exact stays_member (none n ln nr) uc ch ht live
  · intro k on z period here
    by_cases out : k < r.L ∨ r.R ≤ k
    · exact ext _ on out
    rcases period.1.eq_or_lt with eq|earlier
    · rwa [eq]
    exact Classical.byContradiction fun missing => still
      ⟨k,by omega,by omega,missing,z,⟨earlier,period.2⟩,here⟩
  intro k _ kr z d₀ d₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside) ⟨begin₀.trans d₀,d₁.trans last⟩ other live)

theorem Urgent.full_by_flanks (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : t ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s (E+1) ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t)
    (clean : j.Swept e.y r s t) (rim : ¬j.RimLate e.y s t) :
    ∀ w ∈ Set.Icc (pace j s (E+1)) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace j s 0 = s := by simp [pace]
  have low (n : ℕ) : s ≤ pace j s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E+1) : pace j s n ≤ t := (pace_mono j s hn).trans long
  obtain ⟨c,hc,same⟩ := still_count (e:=e) (r:=r) (E:=E) (pace_mono j s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad))
  have seen : e.heldFlanks r a (pace j s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace j s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace j s c ≤ pace j s (c+1) := pace_mono j s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace j s c) (pace j s (c+1)) := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D) (t:=pace j s (c+1)) f init big shape le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
      (by rw [pu]; exact clean.shorter (low c) (fin (c+1) (by omega)))
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace j s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.brim_no_hole f shape fixed date (le_of_eq (by unfold pace; push_cast; ring))
    ((fin (c+1) (by omega)).trans last)
    (clean.shorter (low c) (fin (c+1) (by omega))) (fun h => rim (h.wider (low c) (fin (c+1) (by omega))))
  have start : pace j s c ≤ pace j s (E+1) := pace_mono j s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩)


end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
