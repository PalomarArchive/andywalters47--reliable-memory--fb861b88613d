module

public import Gacs.Paper.S17.TipExtend
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! §17.2. The endpoint ages are protected by their actual backward dependence intervals. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

theorem tip_cone (f : funded j.s) {n : ℕ}
    (warm : a+2*j.M.P.upper ≤ b)
    (seed : ∀ w ∈ Set.Icc a b, j.TipBandOn x i (m+n) w)
    (clean : j.testedTip x i (m+n) a t)
    (bt : b ≤ t) (cost : t ≤ b+n*(j.M.P.lower/4)) :
    ∀ w ∈ Set.Icc a t, j.TipBandOn x i m w := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at cost
    exact fun w h => seed w ⟨h.1,h.2.trans cost⟩
  | succ n ih =>
    rw [show m+n.succ=m+1+n by omega] at clean seed
    let r := b+n*(j.M.P.lower/4)
    rcases le_or_gt t r with tr|tr
    · have narrow := ih seed clean bt tr
      exact fun w h => (narrow _ h).sub (Nat.le_succ _)
    have br : b ≤ r := le_self_add
    have cl := clean.sub le_rfl le_rfl tr.le
    have old := ih seed cl br le_rfl
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
    exact band_expand f (warm.trans br) old (clean.sub (Nat.le_add_right _ _) le_rfl le_rfl)
      tr cost

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- A clean end or any other clean pitch remains an actual
member of the correct address and retains a nonterminal age.
The argument includes every pending call from the initial slice. -/
theorem Landing.tip {k : ℕ} (q : e.Landing i v a b) (f : funded j.s)
    (c : Core j.s i) (on : k < j.s.Q)
    (safe : j.testedTip e.y k 500000000 a (v+60000000*j.s.high))
    (date : t ∈ Set.Icc b (v+60000000*j.s.high)) :
    member j.A (Nineteen.place j.s e.y k) t ∧
    Twelve.index (stateRow j.r j.h e.y t k).toHead = k ∧
    (stateRow j.r j.h e.y t k).age.on + j.s.Q/2+1 < j.s.U := by
  have bound : v+60000000*j.s.high ≤ b+((500000000:ℕ):Time)*(j.M.P.lower/4) := by
    have q' := add_le_add_left q.room (60000000*j.s.high)
    rw [add_assoc,←add_mul,show (20:Time)+60000000 = 60000020 by norm_num] at q'
    exact q'.trans (add_le_add_right (shield_time j) _)
  have tip := tip_cone (m:=0) (n:=500000000) f q.near.le
    (fun w h => TipBandOn.starts c (q.base w h).1 (q.base w h).2)
    safe (q.drySide.le.trans le_self_add) bound t
    ⟨(le_self_add.trans q.near.le).trans date.1,date.2⟩
  have h : tipIn j.s k 0 k := ⟨on,le_rfl,le_rfl⟩
  exact ⟨tip.life k h,tip.atPitch k h,tip.paid k h⟩

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
