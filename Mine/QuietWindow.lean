module

public import Mine.Reduce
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

/-! Counting for input 1. A stretch of 22 slots with no loss contains a slot with no arrival, since
an arrival uses up one of at most 21 pitches for good. If at most 49 of the 1,100 slots contain a
loss, such a stretch exists. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

/-- Fifty disjoint blocks of 22 slots cannot all be hit by at most 49 slots. -/
theorem quiet_block (B : Finset ℕ) (few : B.card ≤ 49) :
    ∃ m, m+21 < 1100 ∧ ∀ i ≤ 21, m+i ∉ B := by
  by_contra! all
  have pick : ∀ c ∈ Finset.range 50, c ∈ B.image (fun n => n/22) := by
    intro c hc
    have lt := Finset.mem_range.mp hc
    obtain ⟨i,hi,mem⟩ := all (22*c) (by omega)
    exact Finset.mem_image.mpr ⟨_,mem,by omega⟩
  have size := Finset.card_le_card (show Finset.range 50 ⊆ B.image (fun n => n/22) from pick)
  rw [Finset.card_range] at size
  exact absurd (size.trans Finset.card_image_le) (by omega)

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

theorem slot_step (j : Stage p d) (v : Time) (n : ℕ) :
    slot j v (n+1) = slot j v n + 54475*j.s.high := by
  unfold slot
  push_cast
  ring

/-- A slot's service is over by the time the next slot starts. -/
theorem slot_closed {r : Rims j.s} (l : 0 < r.L) (h : r.R < j.s.Q) (n : ℕ) :
    j.warmEnd (slot j v n) r ≤ slot j v (n+1) := by
  have s : r.length ≤ 21 := r.middle l h
  have width : (r.length:Time) ≤ 21 := by exact_mod_cast s
  rw [slot_step,warmEnd,serviceTail,ite_eq_left s]
  change slot j v n+5700*j.s.high+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+
    (179*j.s.high+170*j.s.high) ≤ _
  calc
    _ ≤ slot j v n+5700*j.s.high+21*(2174*j.s.high)+2772*j.s.high+
        (179*j.s.high+170*j.s.high) := by gcongr
    _ = _ := by ring

theorem slot_mono (j : Stage p d) (v : Time) : Monotone (slot j v) :=
  monotone_nat_of_le_succ fun n => by rw [slot_step]; exact le_self_add

/-- Without a recorded loss a member seen once is there to the end. -/
theorem stays_member {s z u w : Time} (none : ¬fell j x k s z)
    (su : s ≤ u) (uw : u ≤ w) (wz : w ≤ z)
    (live : member j.A (Seventeen.baseAt j.A x k) u) :
    member j.A (Seventeen.baseAt j.A x k) w := by
  by_contra gone
  obtain ⟨c,uc,cw,sw,lost,hist⟩ := firstExit (x:=Seventeen.baseAt j.A x k)
    (P:=fun q => (j.A.F q).kind = .member)
    j.ground.regular.right j.ground.regular.finite uw live gone
  exact none ⟨c,⟨su.trans_lt uc,cw.trans wz⟩,sw,lost,u,su,uc,fun q h => hist q h.1 h.2⟩

/-- 22 consecutive slots without a loss: one of them has no arrival either. -/
theorem still_slot {r : Rims j.s} (l : 0 < r.L) (h : r.R < j.s.Q)
    (keep : ∀ k, r.L ≤ k → k < r.R →
      ¬fell j e.y k (purged j.A (slot j v m)) (j.warmEnd (slot j v (m+21)) r)) :
    ∃ i ≤ 21, ¬e.arrival r (purged j.A (slot j v (m+i))) (j.warmEnd (slot j v (m+i)) r) := by
  by_contra! all
  choose! K lo hi off t date on using all
  have first (i : ℕ) : purged j.A (slot j v m) ≤ purged j.A (slot j v (m+i)) :=
    add_le_add_left (slot_mono j v (Nat.le_add_right m i)) _
  have final (i : ℕ) (hi : i ≤ 21) :
      j.warmEnd (slot j v (m+i)) r ≤ j.warmEnd (slot j v (m+21)) r := by
    rcases hi.eq_or_lt with rfl|less
    · exact le_rfl
    refine (slot_closed l h _).trans ((slot_mono j v (by omega : m+i+1 ≤ m+21)).trans ?_)
    exact le_self_add.trans (le_self_add.trans (after_rounds.trans le_self_add))
  have apart {i q : ℕ} (lt : i < q) (hq : q ≤ 21) : K i ≠ K q := by
    intro same
    have il : i ≤ 21 := by omega
    apply off q hq
    rw [←same]
    refine stays_member (keep _ (lo i il) (hi i il)) ((first i).trans (date i il).1.le)
      ((date i il).2.trans ((slot_closed l h _).trans
        ((slot_mono j v (by omega : m+i+1 ≤ m+q)).trans le_self_add))) ?_ (on i il)
    exact (le_self_add.trans (after_rounds.trans le_self_add)).trans (final q hq)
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

/-- A slot is hit if a band member is lost between its start and the next slot's start. -/
def hit (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (n : ℕ) : Prop :=
  ∃ k, r.L ≤ k ∧ k < r.R ∧ fell j e.y k (slot j v n) (slot j v (n+1))

/-- At most 49 hit slots, a surviving exterior and no failed bids give a calm slot. -/
theorem calm_of_few {r : Rims j.s} (l : 0 < r.L) (h : r.R < j.s.Q)
    (few : ((Finset.range 1100).filter (e.hit r v)).card ≤ 49)
    (outside : ∀ n < 1100, e.planted r a (j.warmEnd (slot j v n) r))
    (bids : ∀ n < 1100, ¬Chain.LostBid j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    ∃ n < 1100, e.Calm r a (slot j v n) := by
  obtain ⟨m,room,free⟩ := quiet_block _ few
  have clean (i : ℕ) (hi : i ≤ 21) (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) :
      ¬fell j e.y k (slot j v (m+i)) (slot j v (m+i+1)) := fun bad =>
    free i hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k,lk,kr,bad⟩)
  have keep (k : ℕ) (lk : r.L ≤ k) (kr : k < r.R) :
      ¬fell j e.y k (purged j.A (slot j v m)) (j.warmEnd (slot j v (m+21)) r) := by
    rintro ⟨w,date,sw,gone,c,sc,cw,old⟩
    have low : slot j v m < w := le_self_add.trans_lt date.1
    have high : w ≤ slot j v (m+22) := date.2.trans (slot_closed l h _)
    have place : ∃ i ≤ 21, slot j v (m+i) < w ∧ w ≤ slot j v (m+i+1) := by
      by_contra! none
      have all : ∀ i ≤ 22, slot j v (m+i) < w := by
        intro i
        induction i with
        | zero => exact fun _ => low
        | succ i ih => exact fun hi => none i (by omega) (ih (by omega))
      exact (all 22 le_rfl).not_ge high
    obtain ⟨i,hi,lo',hi'⟩ := place
    exact clean i hi k lk kr ⟨w,⟨lo',hi'⟩,sw,gone,max c (slot j v (m+i)),le_max_right _ _,
      max_lt cw lo',fun u hu => old u ⟨(le_max_left _ _).trans hu.1,hu.2⟩⟩
  obtain ⟨i,hi,still⟩ := still_slot (e:=e) l h keep
  refine ⟨m+i,by omega,outside _ (by omega),?_,still,bids _ (by omega)⟩
  rintro k lk kr ⟨w,date,sw,gone,c,sc,cw,old⟩
  exact clean i hi k lk kr ⟨w,⟨le_self_add.trans_lt date.1,date.2.trans (slot_closed l h _)⟩,
    sw,gone,c,le_self_add.trans sc,cw,old⟩
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.quiet_block
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.calm_of_few
