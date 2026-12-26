module

public import Mine.TracesBid
public import Mine.FewHits
public import Gacs.Paper.S17.ScarAll
public import Mine.NearFull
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

/-! 23 slots in a row without a loss in the band contain a calm slot. An arrival uses up one of at most
21 pitches for good, so one of 22 windows has no arrival. The windows start 2000 dwells before a slot's
purge date and end 3700 dwells after the slot, which is the room `Fixed.no_bid` needs. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

/-- 47 disjoint blocks of 23 slots, all after slot 0, are not all hit by 46 slots. -/
theorem quiet_stretch (B : Finset ℕ) (few : B.card ≤ 46) :
    ∃ m, 1 ≤ m ∧ m+22 < 1100 ∧ ∀ i ≤ 22, m+i ∉ B := by
  by_contra! all
  have pick : ∀ c ∈ Finset.range 47, c ∈ B.image (fun n => (n-1)/23) := by
    intro c hc
    have lt := Finset.mem_range.mp hc
    obtain ⟨i,hi,mem⟩ := all (23*c+1) (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨_,mem,by omega⟩
  have size := Finset.card_le_card (show Finset.range 47 ⊆ B.image (fun n => (n-1)/23) from pick)
  rw [Finset.card_range] at size
  exact absurd (size.trans Finset.card_image_le) (by omega)

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m n k : ℕ} {a b t u v : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- 22 windows in a row without a loss: one of them has no arrival. -/
theorem still_among (l : 0 < r.L) (h : r.R < j.s.Q) {s : ℕ → Time} (mono : Monotone s)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (s 0) (s 22)) :
    ∃ i ≤ 21, ¬e.arrival r (s i) (s (i+1)) := by
  by_contra! all
  choose! K lo hi off t date on using all
  have apart {i q : ℕ} (lt : i < q) (hq : q ≤ 21) : K i ≠ K q := by
    intro same
    have il : i ≤ 21 := by omega
    apply off q hq
    rw [←same]
    exact stays_member (none _ (lo i il) (hi i il))
      ((mono (Nat.zero_le i)).trans (date i il).1.le)
      ((date i il).2.trans (mono (by omega))) (mono (by omega)) (on i il)
  have inj : Set.InjOn K (Finset.range 22 : Finset ℕ) := by
    intro i hi q hq eq
    have a := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have b := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    rcases lt_trichotomy i q with c|c|c
    · exact absurd eq (apart c (by omega))
    · exact c
    exact absurd eq.symm (apart c (by omega))
  have size := Finset.card_le_card_of_injOn (t:=Finset.Ico r.L r.R) K
    (fun i hi' => by
      have a := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lo i (by omega),hi i (by omega)⟩)) inj
  have width := r.middle l h
  rw [Finset.card_range,Nat.card_Ico] at size
  unfold delta at width
  omega

/-- Slots without a hit have no loss across them. -/
theorem unhit {N : ℕ} (clean : ∀ i < N, ¬e.hit r v (m+i)) (lk : r.L ≤ k) (kr : k < r.R) :
    ¬fell j e.y k (slot j v m) (slot j v (m+N)) := by
  rintro ⟨w,date,sw,gone,c,sc,cw,old⟩
  have place : ∃ i < N, slot j v (m+i) < w ∧ w ≤ slot j v (m+i+1) := by
    by_contra! none
    have all : ∀ i ≤ N, slot j v (m+i) < w := by
      intro i
      induction i with
      | zero => exact fun _ => date.1
      | succ i ih => exact fun hi => none i (by omega) (ih (by omega))
    exact (all N le_rfl).not_ge date.2
  obtain ⟨i,hi,lo',hi'⟩ := place
  exact clean i hi ⟨k,lk,kr,w,⟨lo',hi'⟩,sw,gone,max c (slot j v (m+i)),le_max_right _ _,
    max_lt cw lo',fun u hu => old u ⟨(le_max_left _ _).trans hu.1,hu.2⟩⟩

theorem fell_mono {s z s' z' : Time} (hs : s ≤ s') (hz : z' ≤ z) (bad : fell j x k s' z') :
    fell j x k s z := by
  obtain ⟨w,date,sw,gone,c,sc,cw,old⟩ := bad
  exact ⟨w,⟨hs.trans_lt date.1,date.2.trans hz⟩,sw,gone,c,hs.trans sc,cw,old⟩

/-- Every pitch of the row can be read from u to t. -/
theorem span_rows (hit : e.impact v) (length : v+60000000*j.s.high < e.v)
    (va : v ≤ u) (fin : t ≤ v+60000000*j.s.high) : j.watchedRow e.y (purged j.A u) t := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have start := watch_open (j:=j) va
  have ok : 3*j.A.M.P.upper ≤ purged j.A u := le_add_self.trans start
  intro k on
  refine ⟨ok,?_⟩
  intro y near w back speed
  have prior : v+20*j.s.high < w :=
    lt_of_add_lt_add_right (start.trans_lt back)
  apply clean.testedAt warm _ (prior.trans_le le_self_add) (speed.trans fin)
  have lower : (0:ℤ) ≤ (k:ℤ)*j.M.B := by positivity
  have upper : (k:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) (by positivity)
  rw [add_mul]
  rcases near with rfl | ⟨u,rfl⟩
  · unfold Seventeen.baseAt
    rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
    omega
  unfold Gap15.near Seventeen.baseAt Ten.shift
  rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The pitches outside the band are linked to each other for as long as they are planted. -/
theorem Urgent.tied (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r) {c : Time} (lo : a ≤ c)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) :
    ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc c t,
      j.contact (Seventeen.baseAt j.A e.y n) true w := by
  intro n on out w hw
  have link := q.ridge_joint f cover on out ⟨lo.trans hw.1,hw.2.trans (last.trans q.room.le)⟩
    (fun k o z y => seen k o z ⟨y.1,y.2.trans hw.2⟩)
  unfold Stage.contact
  rw [forward_site]
  exact link

/-- No loss and no arrival in the band from u to t: the set of members is constant. -/
theorem Urgent.fixedSpan (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (later : v+45490*j.s.high ≤ u)
    (ord : purged j.A u ≤ t) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) t)
    (still : ¬e.arrival r (purged j.A u) t) :
    Support.Fixed j e.y r (purged j.A u) t := by
  have date : v ≤ u := le_self_add.trans later
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (date.trans le_self_add)))
  have ext (k) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    (seen k ⟨on,out⟩ _ ⟨lo,ord⟩).1
  refine ⟨ord,span_rows q.hit q.room date last,
    q.ridge_held f lane.l lane.h lane.cover date last seen ?_,ext,?_,?_⟩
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

/-- 2000 dwells before slot n. -/
def gate (j : Stage p d) (v : Time) (n : ℕ) : Time := v+43490*j.s.high+(n:Time)*(54475*j.s.high)

theorem gate_slot (j : Stage p d) (v : Time) (n : ℕ) : gate j v n+2000*j.s.high = slot j v n := by
  unfold gate slot
  ring

theorem gate_mono (j : Stage p d) (v : Time) : Monotone (gate j v) := fun m n h => by
  unfold gate
  gcongr

theorem gate_open (j : Stage p d) (v : Time) (n : ℕ) :
    purged j.A (gate j v n) = slot j v n+3700*j.s.high := by
  change gate j v n+5700*j.s.high = _
  rw [←gate_slot]
  ring

/-- The band and the exterior keep the same members from slot n's window to the next slot's. -/
structure Still (e : j.RecoveryWindow) (r : Rims j.s) (a v : Time) (n : ℕ) : Prop where
  outside : e.planted r a (slot j v (n+1)+3700*j.s.high)
  held : ∀ k, r.L ≤ k → k < r.R →
    ¬fell j e.y k (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)
  same : ¬e.arrival r (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)

/-- One still window makes its slot calm. No bid needs to be watched. -/
theorem Still.calm (z : e.Still r a v n) (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (one : 1 ≤ n)
    (room : n < 1100) : e.Calm r a (slot j v n) := by
  have l : 0 < r.L := by have := lane.l; omega
  have h : r.R < j.s.Q := by have := lane.h; omega
  have seen := z.outside
  have none := z.held
  have still := z.same
  rw [←gate_open] at seen still
  rw [←gate_open,←gate_open] at none
  rw [←gate_open] at still
  have ord : purged j.A (gate j v n) ≤ purged j.A (gate j v (n+1)) :=
    add_le_add_left (gate_mono j v (Nat.le_succ _)) _
  have later : v+45490*j.s.high ≤ gate j v n := by
    refine le_trans ?_ (gate_mono j v one)
    unfold gate
    rw [Nat.cast_one,one_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have last : purged j.A (gate j v (n+1)) ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (gate_mono j v (show n+1 ≤ 1100 by omega)) _).trans ?_
    change gate j v 1100+5700*j.s.high ≤ _
    unfold gate
    rw [show v+43490*j.s.high+((1100:ℕ):Time)*(54475*j.s.high)+5700*j.s.high =
      v+59971690*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have fixed := q.fixedSpan f init big lane later ord last seen none still
  have start : purged j.A (gate j v n)+2000*j.s.high = purged j.A (slot j v n) := by
    change gate j v n+5700*j.s.high+2000*j.s.high = slot j v n+5700*j.s.high
    rw [←gate_slot]
    ring
  have low : purged j.A (gate j v n) ≤ purged j.A (slot j v n) := start ▸ le_self_add
  have high : j.warmEnd (slot j v n) r+3700*j.s.high ≤ purged j.A (gate j v (n+1)) := by
    rw [gate_open]
    exact add_le_add_left (slot_closed l h n) _
  have top : j.warmEnd (slot j v n) r ≤ purged j.A (gate j v (n+1)) := le_self_add.trans high
  refine ⟨fun k o z y => seen k o z ⟨y.1,y.2.trans top⟩,
    fun k lk kr bad => none k lk kr (fell_mono low top bad),?_,?_⟩
  · rintro ⟨k,lk,kr,missing,z,date,live⟩
    have on : k < j.s.Q := by omega
    have dz : z ∈ Set.Icc (purged j.A (gate j v n)) (purged j.A (gate j v (n+1))) :=
      ⟨low.trans date.1.le,date.2.trans top⟩
    exact missing ((fixed.run on dz live).live _ ⟨low,date.1.le.trans dz.2⟩)
  refine fixed.no_bid f (by have := q.core.size; omega) l h ?_ ?_ ?_ ?_ ?_
  · intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.long_young lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (hw.2.trans last) (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · intro k on rk w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.exterior_calm lane.cover ⟨on,.inr rk⟩ ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · intro k rk on w hw
    have aw : a ≤ w := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans later).trans (le_self_add.trans hw.1))))
    exact q.near_joint f lane.cover.near_clear on (.inr rk) ⟨aw,(hw.2.trans last).trans q.room.le⟩
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hw.2⟩)
  · rw [←start]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans high

/-- 23 unhit slots with a standing exterior contain a still window. -/
theorem still_of_stretch (l : 0 < r.L) (h : r.R < j.s.Q)
    (out : e.planted r a (j.warmEnd (slot j v (m+22)) r))
    (clean : ∀ i ≤ 22, ¬e.hit r v (m+i)) : ∃ i ≤ 21, e.Still r a v (m+i) := by
  have wide (n : ℕ) : slot j v n+3700*j.s.high ≤ slot j v (n+1) := by
    rw [slot_step]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have quiet (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) : ¬fell j e.y k (slot j v m) (slot j v (m+23)) :=
    unhit (fun i hi => clean i (by omega)) lk kr
  obtain ⟨c,hc,still⟩ := still_among (e:=e) (r:=r) l h
    (s:=fun n => slot j v (m+n)+3700*j.s.high)
    (fun _ _ g => add_le_add_left (slot_mono j v (Nat.add_le_add_left g m)) _)
    (fun k lk kr bad => quiet k lk kr (fell_mono le_self_add (wide _) bad))
  refine ⟨c,hc,fun k o z y => out k o z ⟨y.1,y.2.trans ?_⟩,fun k lk kr bad => ?_,still⟩
  · refine le_trans ?_ (show purged j.A (slot j v (m+22)) ≤ _ from
      le_self_add.trans (after_rounds.trans le_self_add))
    change _ ≤ slot j v (m+22)+5700*j.s.high
    exact add_le_add (slot_mono j v (by omega)) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  exact quiet k lk kr (fell_mono ((slot_mono j v (Nat.le_add_right m c)).trans le_self_add)
    ((wide _).trans (slot_mono j v (by omega))) bad)
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Still.calm
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.still_of_stretch
