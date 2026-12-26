module

public import Gacs.Paper.Time19.PressureRootAge

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem activatedSoon (init : j.startBirth) (a : LocalInput j.trial p.orbit j.n x j.w)
    (k : inner p.plan j.n x y) (on : j.present y (SelfOrg.start p.plan j.n)) :
    ∃ u ≤ SelfOrg.start p.plan j.n + H p.plan j.n, positive j y u ∨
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
  have soon := top.trans (add_le_add_left earlier (H p.plan j.n))
  obtain ⟨u,_,lag,_,e,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp nxt present (earlyGuard (j:=j) a k cover)
  have dormant : Control.firstRead (j.inputAt y u).center.2 := by
    change Control.firstRead (j.cell (j.h y u)).2
    change j.h y u = j.h y t at e
    rw [e]
    exact fresh
  rcases fromWake (j.physical _ _ _ act) dormant with grown|bid
  · exact ⟨_,soon,.inl grown⟩
  obtain ⟨b,side,alive,offer⟩ := bid
  obtain ⟨seen,physical⟩ := Stage.nearby (j:=j) side
  exact ⟨u,(le_self_add.trans lag).trans soon,.inr
    ⟨b,seen,physical ▸ alive,physical ▸ offer⟩⟩


theorem firstSoon (init : j.startBirth) (a : LocalInput j.trial p.orbit j.n x j.w)
    (e : seed j.trial p.orbit j.n x j.w y) :
    ∃ k y, incoming p j.n x j.w k y ∧ (k:Time) ≤ SelfOrg.start p.plan j.n + H p.plan j.n := by
  have on := ((j.display).mp e.2.2).1
  have b : 23*B p.plan.R j.n ≤ B p.plan.R (j.n+1) := (Eleven.step p.plan.large j.n).bigW
  have v := (scales_pos p.plan.large j.n).1
  have l := e.1
  have r : y + (B p.plan.R j.n : ℤ) ≤ x+2*(B p.plan.R (j.n+1):ℤ) := e.2.1
  have nearSeed : near p.plan j.n x y := by
    unfold near big
    omega
  obtain ⟨t,early,d|⟨u,o,g,q⟩⟩ := activatedSoon init a nearSeed.inside on
  · exact ⟨_,_,d.incoming nearSeed (early.trans (beforeOpen _ _)),
      (Nat.floor_le zero_le).trans early⟩
  have small : near p.plan j.n x (Ten.shift y u j.M.B) := by
    change near p.plan j.n x (Ten.shift y u (B p.plan.R j.n))
    unfold near big Ten.shift
    split <;> omega
  obtain ⟨z,byThen,h⟩ := bidEarlier init a small.inside (early.trans (beforeOpen _ _)) o g q
  exact ⟨_,_,h.incoming small (byThen.trans (early.trans (beforeOpen _ _))),
    (Nat.floor_le zero_le).trans (byThen.trans early)⟩


end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
