module

public import Gacs.Paper.S19.Half
public import Crest23.FirstBlock
public import Crest23.HighBlock

/-! Prices through a given date. Equal switch dates on different
sites do not consume extra clock lag. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.FirstBlock
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1200000
variable {p : Design} {e : ℝ} {j : Stage p e} {o x y : ℤ} {a b t w u v base : Time}
    {F : Finset ℤ} {m : ℕ}

theorem ListAt.start (h : ListAt j o a base t F) : a ≤ t := by
  induction h with
  | nil => exact le_rfl
  | next _ order _ _ _ ih => exact ih.trans order

theorem ListAt.size (h : ListAt j o a base t F) : F.card ≤ 5*j.s.Q := by
  let pos := fun k : ℕ => o+((k:ℤ)-2*j.s.Q)*j.s.B
  have within : F ⊆ (Finset.range (5*j.s.Q)).image pos := by
    induction h with
    | nil => simp
    | @next w v G x prev order fresh res cost ih =>
      apply Finset.insert_subset _ ih
      let i := (headAt j.r j.h ⟨x,v⟩).addr.val
      have d : usual j.s i := j.span_of_resident res
      unfold usual at d
      refine Finset.mem_image.mpr ⟨(i+2*(j.s.Q:ℤ)).toNat,Finset.mem_range.mpr (by omega),?_⟩
      unfold pos
      rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right]
      exact res.2.2.symm
  exact (Finset.card_le_card within).trans (Finset.card_image_le.trans (Finset.card_range _).le)

def available (j : Stage p e) (o : ℤ) (a base t : Time) (n : ℕ) : Prop :=
  ∃ w F, w ≤ t ∧ ListAt j o a base w F ∧ F.card = n

def maximum (j : Stage p e) (o : ℤ) (a base t : Time) :=
  Nat.findGreatest (available j o a base t) (5*j.s.Q)

def bill (j : Stage p e) (o : ℤ) (a base t : Time) :=
  base + maximum j o a base t * (1024*j.s.high)

theorem largest (at₀ : a ≤ t) :
    ∃ w F, w ≤ t ∧ ListAt j o a base w F ∧ bill j o a base t = dueAt j base F := by
  have nil : available j o a base t 0 := ⟨a,∅,at₀,.nil,rfl⟩
  obtain ⟨w,F,wt,good,size⟩ : available j o a base t (maximum j o a base t) :=
    Nat.findGreatest_spec (Nat.zero_le _) nil
  exact ⟨w,F,wt,good,by rw [dueAt,size,bill]⟩

theorem ListAt.cost (h : ListAt j o a base w F) (wt : w ≤ t) :
    dueAt j base F ≤ bill j o a base t := by
  have n : F.card ≤ maximum j o a base t := Nat.le_findGreatest h.size
    (show available j o a base t F.card from ⟨w,F,wt,h,rfl⟩)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) zero_le) _

theorem monotone (first : a ≤ w) (ht : w ≤ t) :
    bill j o a base w ≤ bill j o a base t := by
  obtain ⟨v,F,vw,h,price⟩ := largest (j:=j) (o:=o) (base:=base) first
  exact price.le.trans (h.cost (vw.trans ht))

theorem bounded (j : Stage p e) (o : ℤ) (a base t : Time) :
    bill j o a base t ≤ base+5120*halfRead j.s := by
  have n : maximum j o a base t ≤ 5*j.s.Q := Nat.findGreatest_le _
  unfold bill
  apply add_le_add_right
  calc
    _ ≤ ((5*j.s.Q:ℕ):Time)*(1024*j.s.high) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) zero_le
    _ = _ := by unfold halfRead;push_cast;ring

/-- Entering after the preceding switch costs at most one new
counter and one dwell, even if the clock does not advance. -/
theorem discount (h : ListAt j o a base w F) (quote : room j base x w F)
    (wt : w ≤ t) (lag : t ≤ w+j.s.high) (calls : m ≤ 134)
    (step : age j.r j.h ⟨x,w⟩ 0 ≤ age j.r j.h ⟨x,t⟩ 0)
    (pos : radius j.r j.h ⟨x,w⟩ = radius j.r j.h ⟨x,t⟩) :
    splitBalance j.r j.h (bill j o a base t) ⟨x,t⟩ m := by
  have cap := cutCalls_cap (headAt j.r j.h ⟨x,t⟩) calls (by decide)
  have cmp : splitReserve j.s (age j.r j.h ⟨x,t⟩ 0) (radius j.r j.h ⟨x,t⟩)
      (cutCalls (headAt j.r j.h ⟨x,t⟩) m) ≤
      splitReserve j.s (age j.r j.h ⟨x,w⟩ 0) (radius j.r j.h ⟨x,w⟩) 0 + 135 := by
    unfold splitReserve
    rw [pos]
    omega
  have cash := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cmp)
    (zero_le : (0:Time) ≤ j.s.high)
  unfold splitBalance
  apply le_trans _ (h.cost wt)
  dsimp only [room] at quote
  apply le_trans _ quote
  rify at lag cash ⊢
  linarith only [lag,cash,show (0:ℝ) ≤ j.s.high by positivity]

end
end Gacs.Paper.Frontier.Stage.FirstBlock
