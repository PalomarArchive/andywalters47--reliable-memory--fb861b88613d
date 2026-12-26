module

public import Estuary23.OffsetWing23
public import Gacs.Paper.Frontier.Prelude
public import Gacs.Paper.S11.Charged
public import Gacs.Paper.Gap15.Quiet

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 700000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {x : ℤ} {a b w : Time} {r : Bool} {s : Level}

open Control in
private theorem advance {i : Ten.Input (S s)} {d : D s}
    (f : Follows i d) (on : d.kind ≠ .vac) (r : Bool)
    (ne : (d.growWait r true).val ≠ Gap15.growDelay) :
    extRequest i r true ∧ (i.center.2.growWait r true).val ≤ (d.growWait r true).val + 1 := by
  obtain ⟨c,rfl⟩ := f.on on
  have eq : (put (assembled i (change i)) c).growWait =
      if (change i).kind = .latent ∨ i.center.2.kind.live then growTick i
      else fun _ _ => loaded _ := by unfold put; split <;> rfl
  rw [eq] at ne ⊢
  split at ne
  · rename_i live
    rw [ite_eq_left live]
    unfold growTick at ne ⊢
    dsimp only at ne ⊢
    split at ne
    · rename_i yes
      rw [ite_eq_left yes]
      exact ⟨yes.1.1, Nat.le_succ _⟩
    rename_i no
    rw [ite_eq_right no]
    by_cases ext : extRequest i r true
    · refine ⟨ext,?_⟩
      rw [decide_eq_true ext] at ne ⊢
      unfold waitStep at ne ⊢
      split
      · next h => rw [ite_eq_left h] at ne; exact (ne rfl).elim
      · next h =>
        rw [ite_eq_right h] at ne
        split
        · next h => rw [ite_eq_left h] at ne; exact (ne rfl).elim
        · dsimp; omega
    rw [decide_eq_false ext,cancel] at ne
    exact (ne rfl).elim
  · exact (ne rfl).elim

/-- A recipient cannot spend an old countdown across two silent lower dwells,
even with unequal switch phases, a vacant spell or a paused counter. -/
theorem agedIssuer (q : Quiet j.s j.L j.h x a b)
    (ready : 2*j.s.high ≤ a) (absent : ∀ u ∈ Set.Ico a (a+2*j.s.low),
      ¬Control.extRequest (j.inputAt x u) r true)
    (sw : switch j.h x w) (on : j.present x w) (past : a+j.s.high < w) (last : w ≤ b) :
    a + (Gap15.growDelay : Time) * j.s.low ≤
      w + (((j.data x w).growWait r true).val : Time) * j.s.low := by
  obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases ne : ((j.data x m).growWait r true).val = Gap15.growDelay
    · rw [ne]
      exact add_le_add_left (le_self_add.trans past.le) _
    have gg := (j.quiet_test q ready (x:=x) (by simp) ((le_self_add.trans_lt past).trans_le le_self_add) last).2
    have late : j.s.high < (m:Time) := le_add_self.trans_lt past
    have nn := (p.present j.n _).mp on
    obtain ⟨t,st,nt,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt late) sw
    have prev : j.present x t := by
      by_contra empty
      have born : Ten.birth j.M.L j.h x m :=
        ⟨on,j.h x t,⟨t,nt.1, fun _ l h => throughout j.ground.regular.right nt l.le h⟩,empty⟩
      obtain ⟨v,l,q⟩ := late_valid late gg born
      obtain ⟨w,h,y⟩ := born.2
      obtain ⟨i,ee,step⟩ := j.allowed q
      have vac : i.center.2.kind = .vac := by
        rw [ee,left_unique l h]
        exact by_contradiction (fun g => y ((p.present j.n _).mpr g))
      exact (advance step nn r ne).1.1 vac
    have lo : t+j.s.low ≤ (m:Time) := Fourteen.lower j.ok.2 st nt prev (own_guard _ gg)
    have up : (m:Time) ≤ t+j.s.high := Fourteen.upper j.ground.tests nt prev
      (arm_self _ gg) j.ground.regular.right
    obtain ⟨u,tu,lag,_,eq,act⟩ := Fourteen.observation j.ok.2
      j.ground.regular.right j.ground.regular.finite st nt prev gg
    have step : Control.Follows (j.inputAt x u) (j.data x m) := j.physical _ _ _ act
    obtain ⟨yes,val⟩ := advance step nn r ne
    have before : a < t := lt_of_add_lt_add_right (past.trans_le up)
    have after : a+2*j.s.low ≤ u := le_of_not_gt fun h =>
      absent u ⟨(before.trans tu).le,h⟩ yes
    have rate : 402*j.s.high ≤ 403*j.s.low := by
      unfold Level.high Level.low
      exact_mod_cast j.s.plan.lock_cost j.s.n
    have pay : a+j.s.high < t := by
      have read : u + j.s.low/4 ≤ (m:Time) := lag
      have pos := (limits j.s).2.2.1
      rify at read pos rate up after ⊢
      linarith only [read,pos,rate,up,after]
    change j.h x u = j.h x t at eq
    change (((j.cell (j.h x u)).2.growWait r true).val) ≤ _ at val
    rw [eq] at val
    change ((j.data x t).growWait r true).val ≤ _ at val
    obtain ⟨k,rfl⟩ := switches_integer j.gridline st
    have lt : k < m := by exact_mod_cast nt.1
    have recu := ih k lt st prev pay (nt.1.le.trans last)
    have bill : (((j.data x k).growWait r true).val:Time)*j.s.low ≤
        (((j.data x m).growWait r true).val:Time)*j.s.low + j.s.low := by
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr val) (show 0 ≤ j.s.low from zero_le)
    rify at bill recu lo ⊢
    linarith only [bill,recu,lo]
end
end Gacs.Paper.Frontier.Stage.WingLine
