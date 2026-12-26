module

public import Gacs.Paper.Time19.FirstAt
public import Gacs.Paper.Time19.Offer

/-! Convert a fresh activation to a genuinely positive germ,
possibly at the prior physical read supplying its Germ-grow bid. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v : Time}
def positive (j : Stage p δ) (y : ℤ) (t : Time) : Prop :=
  (j.data y t).kind = .germ ∧ 0 < (j.data y t).sprout.size.val

theorem bidEarlier (init : j.startBirth) (a : LocalInput j.trial p.orbit j.n x j.w)
    (k : inner p.plan j.n x y) (t₀ : t ≤ openAt p.plan j.n 0)
    (on : j.present y t) (g : (j.data y t).kind = .germ) {b : Bool}
    (q : (j.data y t).repair.wish b = .germ) :
    ∃ u ≤ t, positive j y u := by
  obtain ⟨v,early,sw,eq,_⟩ := latest j.ground.regular.right j.ground.regular.finite y t
  change j.h y t = j.h y v at eq
  unfold Stage.data at g q
  change j.M.L.present (j.h y t) at on
  rw [eq] at on g q
  have checked := earlyGuard (j:=j) a k (early.trans t₀)
  have old : ¬ Control.firstRead (j.data y v) :=
    fun h => Kind.noConfusion (h.1.symm.trans g)
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨u,_,lag,_,_,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  exact ⟨u,(le_self_add.trans lag).trans early,fromBid (j.physical _ _ _ act) g q⟩

theorem activated (init : j.startBirth) (a : LocalInput j.trial p.orbit j.n x j.w)
    (k : inner p.plan j.n x y) (on : j.present y (start p.plan j.n)) :
    ∃ u ≤ openAt p.plan j.n 0, positive j y u ∨
      ∃ b, j.present (Ten.shift y b j.M.B) u ∧
      (j.data (Ten.shift y b j.M.B) u).kind = .germ ∧
      (j.data (Ten.shift y b j.M.B) u).repair.wish (!b) = .germ := by
  obtain ⟨t,earlier,stamp,present,born⟩ := firstAt (j:=j) on
  have room := (add_le_add_left earlier (H p.plan j.n)).trans (beforeOpen p.plan j.n)
  have clean := earlyGuard (j:=j) a k (le_self_add.trans room)
  have fresh : Control.firstRead (j.data y t) := by
    rcases born with e|birth
    · subst t; exact Stage.dormant_zero present
    rcases le_or_gt t j.M.P.upper with b|b
    · exact init y t b clean birth
    exact Stage.initialized (Stage.late_valid b clean birth) birth
  obtain ⟨v,nxt,top⟩ := nextAt (j:=j) present clean
  have cover := top.trans room
  obtain ⟨u,_,lag,_,e,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp nxt present (earlyGuard (j:=j) a k cover)
  have dormant : Control.firstRead (j.inputAt y u).center.2 := by
    change Control.firstRead (j.cell (j.h y u)).2
    change j.h y u = j.h y t at e
    rw [e]
    exact fresh
  rcases fromWake (j.physical _ _ _ act) dormant with grown|bid
  · exact ⟨_,cover,.inl grown⟩
  obtain ⟨b,side,alive,offer⟩ := bid
  obtain ⟨seen,physical⟩ := Stage.nearby (j:=j) side
  exact ⟨u,(le_self_add.trans lag).trans cover,.inr
    ⟨b,seen,physical ▸ alive,physical ▸ offer⟩⟩

end
end Gacs.Paper.Frontier.Time19.Chase
