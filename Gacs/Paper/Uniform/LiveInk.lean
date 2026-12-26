module

public import Gacs.Paper.Uniform.LiveColony
public import Gacs.Paper.Uniform.LiveReceive
public import Gacs.Paper.Uniform.Painted

/-! §19.5, §21.4. The program is shown its argument in the color of the row that runs it. If the letters have this
color already, the painted pins are the decoded ones. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access Frontier
open scoped Classical
noncomputable section
open Seventeen Desk Desk.Wave
open scoped Template.Eval

variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s} {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

theorem letter_ink {l : Level} {b : Upper.Sizes} (z : Upper.Raw l b) :
    Upper.readBit (Desk.narrow z) (inkAt l) = z.2.1.core.val.color := by
  have h := Eval.swap ((b.bus l).utilityOfAux z.2.2) (fun _ : Fin 1 => z.1) (Eval.ink_width l.next)
    (Eval.code_tint z.2.1.core.val.color z.2.1) (inkAt l)
  exact h.trans (ite_eq_left rfl)

/-- The color shown in a lane. -/
def shownIn (c : Bool) (adj : Bool → Bool) (j : ℕ) : Bool :=
  c && (if j = 0 then adj false else if j = 1 then true else adj true)

/-- The ink bit of each argument is the one which a row of color c shows. -/
def Inked (z : Sample) (c : Bool) : Prop :=
  ∀ j : Fin 3, Upper.readBit (Desk.narrow (Desk.raw z j.val)) (inkAt z.bottom) = shownIn c z.data.adjacent j.val

theorem inked {c : Bool} (home : y.center.2.1.core.val.color = c) (sides : ∀ j, (y.side j).2.1.core.val.color = c)
    (open' : ∀ j, y.adjacent j = true) : Inked (task y) c := by
  intro j
  have a : (task y).data.adjacent = y.adjacent := rfl
  unfold shownIn
  rw [a,open' false,open' true]
  fin_cases j
  · exact (letter_ink (y.side false)).trans ((sides false).trans (Bool.and_true c).symm)
  · exact (letter_ink y.center).trans (home.trans (Bool.and_true c).symm)
  exact (letter_ink (y.side true)).trans ((sides true).trans (Bool.and_true c).symm)

theorem brushed {z a : Sample} {k : ℕ} {c : Bool} (raw : decoded z k (Desk.plain a)) (here : Boot.ordinal a = k)
    (level : a.s = z.bottom) (hue : (atSite none a).core.val.color = c) (ink : Inked z c) :
    decoded z k (Desk.pins a) := by
  refine ⟨?_,raw.2⟩
  intro j h
  by_cases e : k = inkAt z.bottom
  · have on : decide (Boot.ordinal a = inkAt a.s) = true := decide_eq_true (by rw [here,level,e])
    change (if decide (Boot.ordinal a = inkAt a.s) = true then _ else _) = _
    rw [ite_eq_left on,hue,raw.2,e,ink j]
    fin_cases j <;> rfl
  have off : ¬decide (Boot.ordinal a = inkAt a.s) = true := by
    rw [decide_eq_true_eq,here,level]; exact e
  change (if decide (Boot.ordinal a = inkAt a.s) = true then _ else _) = _
  rw [ite_eq_right off]
  exact raw.1 j h

/-- A pass ends before the first commit. -/
theorem early_ink {l : Level} (paid : 6*l.Q ≤ Eval.unit l) (a : Wave.inside l i) {r : Fin 3}
    (h : Wave.count l i t < Wave.base l r + l.Q) : t ≤ 132*l.process := by
  have q := Wave.sides l i a
  have w := Wave.room l r
  have u : 4*Eval.unit l ≤ Eval.span l := by unfold Eval.unit; omega
  unfold Wave.base Wave.count Desk.begin at h
  omega

theorem painted (root : Turn.seat s.next x = 0) (a : Wave.inside s.next i) (time : t ≤ 132*s.next.process)
    {k : ℕ} (at' : i.toNat = k) (raw : decoded (task y) k (Desk.plain (d.site v x t i).blur))
    (ink : Inked (task y) d.paint) : decoded (task y) k (Desk.pins (d.site v x t i).blur) := by
  have cl := d.initialClock v time
  have site : Boot.ordinal (d.site v x t i).blur = i.toNat :=
    congrArg Int.toNat (Seed.located cl root a).1
  exact brushed raw (site.trans at') rfl (cl (x+i)).bit ink

end
end Gacs.Paper.Uniform.Live.Systematic
