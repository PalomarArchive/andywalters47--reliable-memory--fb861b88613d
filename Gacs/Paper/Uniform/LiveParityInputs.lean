module

public import Gacs.Paper.Uniform.LiveInk
public import Gacs.Paper.Uniform.LiveParityFirst

/-! §19.1 → §19.5. Read the real clock, not the compressed one, on every evaluation call in the first two rounds. Only the three information bits through Rand and the two latched adjacencies enter these arguments. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

theorem onTime (paid : calendarFee v.setup ≤ v.s.plan.R) {g : Fin 3}
    (a : Wave.base v.s g ≤ Wave.count v.s v.addr t) : project v t = t := by
  have m : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase paid).1
  have q := (stages v.s).1
  apply later
  unfold day date ready
  unfold Wave.base Wave.origin Desk.begin Wave.count at a
  omega

theorem extracted (a : Ready (task y) i (Systematic.start V D x i))
    (b : Wired (clip (used s i) (Systematic.start V D x i)) (wire V D x i t)) :
    Desk.decoded (task y) i (Desk.plain (D.site V x t i).blur) := by
  have stored (k : ℕ) (u : Ribbon.stored k = true) (j : see (used s i) k) :
      (memory .center (D.site V x t i).blur).narrow k = wire V D x i t k := by
    rw [wire,clip,ite_eq_left j]
    exact (Systematic.stored k u _).symm
  constructor
  · intro j h
    have y' : used s i := h
    have l (k : ℕ) (u : k%2=0) : see (used s i) k := Or.inr ⟨u,y'⟩
    fin_cases j
    · exact (stored 16 (by decide) (l _ rfl)).trans (b.left.trans
        ((ite_eq_left (l 4 rfl)).trans (a.left h)))
    · exact (stored 18 (by decide) (l _ rfl)).trans (b.center.trans
        ((ite_eq_left (l 2 rfl)).trans (a.home h)))
    exact (stored 20 (by decide) (l _ rfl)).trans (b.right.trans
        ((ite_eq_left (l 6 rfl)).trans (a.right h)))
  funext j
  cases j
  · exact (stored 133 (by decide) (.inl (by decide))).trans (b.negative.trans
      ((ite_eq_left (show see (used s i) 131 from .inl (by decide))).trans (a.adj false)))
  exact (stored 134 (by decide) (.inl (by decide))).trans (b.positive.trans
      ((ite_eq_left (show see (used s i) 132 from .inl (by decide))).trans (a.adj true)))

set_option maxHeartbeats 640000 in
theorem pinnedKept (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (fund : Funded V (task y)) (root : Turn.seat s.next x = 0)
    (md : p.mode = .guarded) (setup : p.setup = 305) (cap : Slot.boxes ≤ mailCount s)
    (mail : Linked V D x) (clean : Table.clean (task y)) (live : Kept (task y))
    (ink : Inked (task y) D.paint)
    (a : ∀ i : Fin (task y).q, Ready (task y) i.val (Systematic.start V D x i.val)) :
    TwoReads V D root y := by
  refine ⟨fund,clean,live,2,?_⟩
  intro g gg t i lo hi
  have eq := (composed ok codec fund root (i.isLt.trans fund.narrow) md setup cap mail).connected
    (r:=g) (by omega) lo hi
  rw [Systematic.shifted,view,origin,view,onTime (v:=visitAt p s i) (g:=g) (t:=t) fund.ready lo] at eq
  have within : Wave.inside s.next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans fund.narrow)⟩
  exact painted root within (early_ink fund.quarter.1 within hi) (Int.toNat_natCast _)
    (extracted (V:=V) (D:=D) (x:=x) (t:=t) (a i) eq) ink


theorem pinnedFrom (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (fund : Funded V (task y)) (root : Turn.seat s.next x = 0)
    (md : p.mode = .guarded) (setup : p.setup = 305) (cap : Slot.boxes ≤ mailCount s)
    (mail : Linked V D x) (clean : Table.clean (task y)) (live : Boot.live (task y))
    (ink : Inked (task y) D.paint)
    (a : ∀ i : Fin (task y).q, Ready (task y) i.val (Systematic.start V D x i.val)) :
    TwoReads V D root y := by
  exact pinnedKept ok codec fund root md setup cap mail clean (Kept.of_live live) ink a

theorem pinned (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (fund : Funded V (task y)) (root : Turn.seat s.next x = 0)
    (md : p.mode = .guarded) (setup : p.setup = 305) (cap : Slot.boxes ≤ mailCount s)
    (mail : EmptyMail V D) (clean : Table.clean (task y)) (live : Boot.live (task y))
    (ink : Inked (task y) D.paint)
    (a : ∀ i : Fin (task y).q, Ready (task y) i.val (Systematic.start V D x i.val)) :
    TwoReads V D root y := by
  exact pinnedFrom ok codec fund root md setup cap
    (fun _ w _ g h j => sideReady mail root w g h j) clean live ink a

end Warp

end
end Gacs.Paper.Uniform.Live.Parity

