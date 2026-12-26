module

public import Channel.Gap
public import Cont.Armless

/-! **A side without arm cells stays bare while the end cell of its row gives nothing.** Each new arm cell has a writer one pitch further in
(`Site.source`), which is an arm cell or the end cell itself. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a N n n₀ : ℕ} {D : Bool}

theorem stays_bald (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) a N) (nN : n ≤ N)
    (none : ∀ i, n₀ ≤ i → i ≤ n₀+highN j.s → ∀ c, ¬Ext.onAt j o D a c i)
    (silent : ∀ i, n₀ ≤ i → i ≤ n → ¬((j.data (Ext.spot j o D ((0:ℕ):ℤ)) (date a i)).wish D).extension D) :
    ∀ i, n₀ ≤ i → i ≤ n → ∀ c, ¬Ext.onAt j o D a c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro l h c on
  by_cases early : i ≤ n₀+highN j.s
  · exact none i l early c on
  push Not at early
  obtain ⟨m,rfl⟩ : ∃ m, i = m+1 := ⟨i-1,by omega⟩
  have wf := Ext.wing_far on.1
  have wf' := on.2
  have cQ : c ≤ j.s.Q+1 := by omega
  have S := sites c cQ
  have old : ¬Ext.wing j (Ext.spot j o D (c:ℤ)) D (date a m) := by
    intro w
    have e := (S.keeps (m := m) (n := m+1) (by omega) (by omega) fun i x y => by
      rcases (by omega : i = m ∨ i = m+1) with rfl|rfl
      · exact Ext.wing_arm w
      · exact Ext.wing_arm on.1).1
    refine ih m (by omega) (by omega) (by omega) c ⟨w,?_⟩
    have e' : (j.data (Ext.spot j o D (c:ℤ)) (date a m)).repair.addr.val =
      (j.data (Ext.spot j o D (c:ℤ)) (date a (m+1))).repair.addr.val := e
    rw [e']; exact on.2
  obtain ⟨u,r,g⟩ := S.source (by omega) old on.1
  obtain ⟨c,rfl⟩ : ∃ k, c = k+1 := ⟨c-1,by omega⟩
  have giver : Gap15.near j.A (Ext.spot j o D ((c+1:ℕ):ℤ)) (!D) = Ext.spot j o D (c:ℤ) := Ext.spot_in (by omega)
  rw [giver] at g
  -- the date of the read
  have u0 : date a (m+1-highN j.s) ≤ u := by
    have s := r.short.le
    have e : date a (m+1) = date a (m+1-highN j.s)+j.M.P.upper := by
      change _ = _+j.s.high
      rw [← high_cast,← date_add,Nat.sub_add_cancel (by omega)]
    rw [e] at s
    exact le_of_add_le_add_right s
  obtain ⟨q,q0,q1,_,same⟩ := grid_of (j := j) u0 r.before.le
  have qm : q ≤ m := by
    by_contra! h
    obtain rfl : q = m+1 := by omega
    rename_i below
    exact absurd r.before (not_lt.mpr below)
  have dt : j.data (Ext.spot j o D (c:ℤ)) u = j.data (Ext.spot j o D (c:ℤ)) (date a q) := congrArg (fun z => (j.cell z).2) (same _)
  have gw := g.wish
  rw [dt] at gw
  rcases Nat.eq_zero_or_pos c with rfl|c1
  · exact silent q (by omega) (by omega) (by rw [gw]; exact on.1)
  have ga := g.addr
  have gl := g.live
  have gb := g.body
  rw [dt] at ga gl gb
  have st := Gacs.Paper.SteadyBirth.away_step (s := j.s) D (!D) (j.data (Ext.spot j o D ((c+1:ℕ):ℤ)) (date a (m+1))).repair.addr.val
  rw [← ga,wf',ite_eq_right (by cases D <;> simp)] at st
  have kin := Ext.kin_at (D := D) gl gb (by omega)
  refine ih q (by omega) (by omega) (by omega) c ⟨?_,by omega⟩
  exact kin.1 (by omega)

#print axioms stays_bald

end
end Gacs.Paper.SteadyBirth
