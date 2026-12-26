module

public import Cut22.Births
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

/-! The birth law of a real row. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w : ℕ} {t v : Time} {dir : Bool}

theorem mate_back (k : ℤ) (dir : Bool) : mate (mate k dir) (!dir) = k := by
  cases dir <;> simp [mate]
theorem edge_back (k : ℤ) (dir : Bool) : edge (mate k dir) (!dir) = edge k dir := by
  cases dir <;> simp [edge,mate]

/-- What a birth from a donor on the given side means. -/
structure Birth (j : Stage p d) (z : ℤ) (a : ℕ) (N : ℕ) (k : ℤ) (u w : ℕ) (dir : Bool) : Prop where
  low : 0 ≤ mate k dir
  high : mate k dir < j.s.Q
  plain : ¬stamp j z a w k
  empty : ∀ n, u ≤ n+highN j.s → n < w → ¬claim j z k (date a n)
  donor : claim j z (mate k dir) (date a u)
  gives : canGive (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a u))) dir
  sign : (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a u))).wish (!dir) = .member
  count : ∀ n, w ≤ n → n ≤ w+3*highN j.s → n ≤ N → load j z a n k = load j z a u (mate k dir)+1
  child : ∀ n, w ≤ n → n ≤ w+3*highN j.s → n ≤ N → claim j z k (date a n)
  calm : ∀ n, w ≤ n → n < w+2*highN j.s → n ≤ N → (j.A.F (j.A.h (pt j z k) (date a n))).dying.self = false
  meet : touch j z a w (edge k dir)

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

theorem birth (zone : anchor-306 ≤ k ∧ k ≤ anchor+306) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 50*highN j.s ≤ u) (wN : w ≤ N) (c : Call j z a k u w)
    (no : ¬claim j z k (date a u)) (now : claim j z k (date a w)) : ∃ dir, Birth j z a N k u w dir := by
  have s := c.spread
  have uw := c.lt
  obtain ⟨gone,latent⟩ := (W.before (by omega) k0 kQ wN c now).resolve_left no
  obtain ⟨n,rfl⟩ : ∃ n, w = n+1 := ⟨w-1,by omega⟩
  obtain ⟨t,r,_,floor⟩ := c.real
  have row : ∀ y, j.A.h y t = j.A.h y (date a u) := fun y => by
    have := floor_state (j := j) y t
    rwa [floor] at this
  have old : ¬member j.A (pt j z k) (date a n) := by
    unfold member; rw [s.2.2.1 n (by omega) (by omega)]; exact gone
  obtain ⟨dir,R⟩ := W.grant_at (by omega) k0 kQ wN old now r
  have F := W.front (by omega) k0 kQ
  have early : date a 0 < date a (n+1) := date_lt.mpr (Nat.succ_pos _)
  obtain ⟨parent,kin⟩ := R.parent j.ground (j.protocol W.fund) F early (date_le.mpr wN)
  obtain ⟨_,_,gives,shown,count⟩ := R.born.issued now.1 j.heal
  rw [near_mate] at parent kin gives shown count
  have M := j.open_match now.1 (parent.live _ ⟨parent.first,le_rfl⟩) kin
  have addr : (j.markAt (pt j z (mate k dir)) (date a (n+1))).addr.val = mate k dir := by
    refine M.next.trans ?_
    rw [show (j.markAt (pt j z k) (date a (n+1))).toCell.addr.val = k from now.2]
    cases dir
    · simp only [Twelve.sign,mate,Bool.false_eq_true,ite_false]; ring
    · simp only [Twelve.sign,mate,ite_true]
  have low : 0 ≤ mate k dir := by have := M.that.2.1; rwa [addr] at this
  have high : mate k dir < j.s.Q := by have := M.that.2.2; rwa [addr] at this
  have donor : claim j z (mate k dir) (date a u) := by
    have e := (j.stored W.fund parent parent.first le_rfl).trans rfl
    have m := parent.live _ ⟨le_rfl,parent.first⟩
    unfold claim member Stage.markAt
    unfold member at m
    unfold Stage.markAt at e addr
    rw [row] at m e
    exact ⟨m,by rw [←e]; exact addr⟩
  have i : Contested.inner j k dir := by
    cases dir
    · simp only [mate,Bool.false_eq_true,ite_false] at low
      change 0 < k; omega
    · simp only [mate,ite_true] at high
      change k < j.s.Q-1; omega
  rw [row] at gives shown
  have fresh := newborn (j.physical (atTime j.A.h (date a u)) (pt j z k) _ c.made) latent now.1
  have child (q : ℕ) (l : n+1 ≤ q) (h : q ≤ n+1+3*highN j.s) (e : q ≤ N) : claim j z k (date a q) :=
    W.lives (by omega) k0 kQ l (by omega) e now fresh.2
  have run (q : ℕ) (l : n+1 ≤ q) (h : q ≤ n+1+3*highN j.s) (e : q ≤ N) :
      MemberRun j.A (pt j z k) (date a (n+1)) (date a q) :=
    W.run (by omega) (by omega) (by omega) l e fun i x y => (child i x (by omega) (by omega)).1
  refine ⟨dir,low,high,fun h => Bool.false_ne_true (fresh.1.symm.trans h),fun q l h => ?_,donor,gives,?_,
    fun q l h e => ?_,child,fun q l h e => ?_,W.meets (by omega) k0 kQ wN now i (by
      change siblings _ _ _; rw [near_mate]; exact kin)⟩
  · rcases Nat.lt_or_ge q u with b|b
    swap
    · intro x
      have := x.1
      unfold member at this gone
      rw [s.2.2.1 q b h] at this
      exact gone this
    have f := j.fresh_run W.fund F early (date_le.mpr wN) R
    intro x
    have half : j.A.h (pt j z k) (date a q+1/2) = j.A.h (pt j z k) (date a q) := by
      rw [floor_state]
      have : ⌊date a q+1/2⌋₊ = a+q := by
        refine (Nat.floor_eq_iff zero_le).mpr ⟨le_self_add,?_⟩
        exact add_lt_add_right (by norm_num : (1/2:Time) < 1) _
      rw [this]
      rfl
    refine f.dim (date a q+1/2) ?_ ?_ ?_
    · have : date a (n+1) ≤ date a q+2*((highN j.s:ℕ):Time) := by
        unfold date
        exact_mod_cast (by omega : a+(n+1) ≤ a+q+2*highN j.s)
      refine this.trans_lt ?_
      rw [add_right_comm]
      exact lt_add_of_pos_right _ (by norm_num)
    · refine lt_of_lt_of_le (add_lt_add_right (by norm_num : (1/2:Time) < 1) _) ?_
      unfold date
      exact_mod_cast (by omega : a+q+1 ≤ a+(n+1))
    · rw [half]
      refine j.ground.letters _ ?_
      rw [show (j.A.F (j.A.h (pt j z k) (date a q))).kind = .member from x.1]; trivial
  · rw [←j.fields.actor] at shown
    exact shown
  · have big : date a q < date a (n+1)+(Control.releaseDelay:Time)*j.A.M.P.lower := by
      have : 4*highN j.s ≤ Control.releaseDelay*lowN j.s := by
        have a1 := ratio j.s
        have a2 : 8 ≤ Control.releaseDelay := by decide
        nlinarith [Nat.mul_le_mul_right (lowN j.s) a2]
      have pos := lag_pos j.s
      have pos' := lag_high j.s
      change ((a+q:ℕ):Time) < ((a+(n+1):ℕ):Time)+(Control.releaseDelay:Time)*((lowN j.s:ℕ):Time)
      exact_mod_cast (by omega : a+q < a+(n+1)+Control.releaseDelay*lowN j.s)
    have := (run q l h e).grant j.clearClock (j.protocol W.fund) R.started R.born big
    rw [near_mate] at this
    unfold loadAt at this
    rw [row] at this
    exact this
  · refine LifeRules.calm (actualLives j) (j.protocol W.fund).ratio c.made latent (run q l (by omega) e) ?_
    change ((a+q:ℕ):Time) < ((a+(n+1):ℕ):Time)+2*((highN j.s:ℕ):Time)
    exact_mod_cast (by omega : a+q < a+(n+1)+2*highN j.s)

end Window
end
end Gacs.Paper.Contested
