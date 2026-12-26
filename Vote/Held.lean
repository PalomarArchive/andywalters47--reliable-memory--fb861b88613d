module

public import Vote.Four

/-! CLAUDE_1, 22 December 2026. §§19.11–12, 20.2. The voted word reaches Hold at every column outside the
common stretches, for a general recovery window, and stays there up to the summit of the work period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}

variable {scar : Fin 2 → ℕ}

theorem sameVote (p : Fin 3 → Bool) : Live.elect p = Gacs.Paper.majority p := by
  rfl

private theorem unary (f : Bool → Bool) (x : Fin 3 → Bool) :
    Gacs.Paper.majority (fun k => f (x k)) = f (Gacs.Paper.majority x) := by
  simp only [Gacs.Paper.majority]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    cases h : f false <;> cases h' : f true <;> simp [h,h']

/-- One bit is drawn, whether or not a pass was struck. -/
theorem chosenBit {snap : Time} (h : Plan e) (f : Four h z₀ snap scar) :
    ∃ b, ∀ (q : Bool → Bool) (z : Fin 3 → Bool),
      (∀ k, liveBank h k → z k = q (Six.bit j.s (trace h k))) →
      Gacs.Paper.majority z = q b := by
  by_cases wet : ∃ k, ¬liveBank h k
  · obtain ⟨d,ok⟩ := Twenty.good_two j.r j.h e.guarded h.rounds
    refine ⟨coin h,?_⟩
    intro q z issued
    refine Twenty.majority_correct _ d _ ?_
    intro k diff
    have dry : liveBank h k := by
      rintro ⟨u,smudge,hi,lo⟩
      exact Set.disjoint_left.mp (ok k diff) ⟨hi,lo⟩ smudge
    refine (issued k dry).trans (congrArg q ?_)
    exact (Six.readBack (s:=j.s) (picked g).scale ((picked g).headerWidth j.n) (f.paid k dry)).trans
      (Six.extracted _ _ (f.correct wet k dry))
  push Not at wet
  refine ⟨Gacs.Paper.majority (fun k => Six.bit j.s (trace h k)),?_⟩
  intro q z issued
  exact (congrArg Gacs.Paper.majority (funext fun k => issued k (wet k))).trans (unary _ _)

/-- The code word that is held, with its drawn bit. -/
def inHold (h : Plan e) (z₀ : Ten.Input j.U.S) (b : Bool) (snap : Time) (scar : Fin 2 → ℕ) : Prop :=
  ∀ p : Banks.Place j.s, Twenty.outside scar p.val → ∀ d : Banks.Digit j.s (picked g).degree,
    ∀ t, snap ≤ t → t < h.summit → Crossing.commitAt j.s < age e (Banks.column p d) t →
      (mem e (Banks.column p d) t).narrow (Slot.box Slot.hold (Banks.upper p)) =
        Banks.atBit (picked g) j p d ((packet (picked g) j).code.encode
          (Ribbon.scalarInput j.s (picked g).degree (output z₀ b)))

theorem held {snap : Time} (h : Plan e) (f : Four h z₀ snap scar)
    (path : ∀ p : Banks.Place j.s, Twenty.outside scar p.val → ∀ d : Banks.Digit j.s (picked g).degree, Path h (Banks.column p d) snap) :
    ∃ b, inHold h z₀ b snap scar := by
  obtain ⟨b,pick⟩ := chosenBit h f
  refine ⟨b,fun p away d t le last late => ?_⟩
  have road := path p away d
  have up := Crossing.onePitch (a:=picked g) (j:=j) (o:=e.y) (i:=Banks.column p d) (Banks.upper p)
    (road.life.during le_rfl le last.le) (fun v dv => road.low v ⟨dv.1,dv.2.trans_lt last⟩)
    (fun v w uv vw wt => road.mono v w uv vw (wt.trans last.le))
    (f.seen.available road.on) late
    (fun v dv _ => f.order p away d v ⟨dv.1,dv.2.trans last⟩)
  have look (slot : ℕ) : (mem e (Banks.column p d) snap).narrow (Slot.box slot (Banks.upper p)) =
      Banks.atBit (picked g) j p d (rail (picked g) j e.y snap slot) := by
    refine (Banks.test (picked g) j (Loading.Serving.plane j e.y snap) slot p d).symm.trans ?_
    exact congrArg (Banks.atBit (picked g) j p d) (Banks.observedRail (picked g) j slot).symm
  have marked := (look markedSlot).trans (congrArg (fun q => RS.Stripes.stripe q (0 : Fin 1) d) (f.kept p away))
  have voted := pick
    (fun y => Banks.atBit (picked g) j p d ((packet (picked g) j).code.encode
      (pulse (picked g) j (output z₀ y))))
    (fun k => (mem e (Banks.column p d) snap).narrow (Slot.box (Slot.vote k.val) (Banks.upper p)))
    (fun k live => (look (Slot.vote k.val)).trans
      (congrArg (fun q => RS.Stripes.stripe q (0 : Fin 1) d) (f.right k live p away)))
  refine up.trans ?_
  unfold Crossing.expected
  rw [ite_eq_right (by decide : ¬(false = true)),sameVote]
  refine (congrArg₂ Bool.xor marked voted).trans ?_
  exact (Deposit.joined (picked g) j (output z₀ b) p (finProdFinEquiv ((0 : Fin 1),d))).symm

/-- **The struck-pass vote, for any recovery window.** Two undamaged passes that end with one computed
header put one whole word in Hold, outside two short stretches fixed in advance. -/
theorem voteHeld (h : Plan e) (both : Twin h z₀ m) :
    ∃ snap scar b, Reading h snap ∧ Covered h scar ∧ inHold h z₀ b snap scar := by
  obtain ⟨snap,scar,f,space,path⟩ := four h both
  obtain ⟨b,ok⟩ := held h f path
  exact ⟨snap,scar,b,f.seen,space,ok⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.voteHeld
