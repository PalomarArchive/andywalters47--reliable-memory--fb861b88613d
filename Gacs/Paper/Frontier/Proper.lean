module

public import Gacs.Paper.Frontier.Queries

/-! The rule of a layer sees an input through the tone: the sides without contact show no color. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open scoped Classical
noncomputable section

namespace Upper
variable {s : Twelve.Level} {k : ℕ}

theorem seen_iff {y z : Letter s k} (h : y.2.1.kind = z.2.1.kind) :
    Fourteen.seenLetter (alphabet s k) y ↔ Fourteen.seenLetter (alphabet s k) z := by
  change (¬y.2.1.kind = .vac ∧ ¬y.2.1.kind = .latent) ↔ (¬z.2.1.kind = .vac ∧ ¬z.2.1.kind = .latent)
  rw [h]

theorem occupied_iff {y z : Letter s k} (h : y.2.1.kind = z.2.1.kind) :
    (alphabet s k).present y ↔ (alphabet s k).present z := by
  change ¬y.2.1.kind = .vac ↔ ¬z.2.1.kind = .vac
  rw [h]

end Upper
end
end Gacs.Paper.Frontier

namespace Gacs.Paper.Frontier.Stage
noncomputable section
variable {D : Design} {δ : ℝ} (j : Stage D δ)

/-- What the program is shown of an input. -/
def toned (x : Ten.Input j.U.S) : Ten.Input j.U.S :=
  Upper.tone (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) x

/-- The ports on which the rule depends. -/
def sees (x : Ten.Input j.U.S) := Fourteen.ports j.U.L (j.toned x)

/-- A clean input which is already in the form shown to the program. -/
def proper (x : Ten.Input j.U.S) : Prop := Ten.clean j.U.L x ∧ j.toned x = x ∧
  Upper.matched (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) x

/-- A visible letter is an observed word in some color. -/
def paints (w raw : j.U.S) : Prop :=
  ∃ c, w = Upper.stain (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) c raw

theorem paints_seen {w raw : j.U.S} (h : j.paints w raw) :
    Fourteen.seenLetter j.U.L w ↔ Fourteen.seenLetter j.U.L raw := by
  obtain ⟨c,rfl⟩ := h
  exact Upper.seen_iff (Upper.stain_kind _ _)

theorem paints_present {w raw : j.U.S} (h : j.paints w raw) : j.U.L.present w ↔ j.U.L.present raw := by
  obtain ⟨c,rfl⟩ := h
  exact Upper.occupied_iff (Upper.stain_kind _ _)

theorem flag_congr {P : Prop} {x y z w : j.U.S} [Decidable (P ∧ j.U.L.fits x z)]
    [Decidable (P ∧ j.U.L.fits y w)] (first : x = y) (second : z = w) :
    decide (P ∧ j.U.L.fits x z) = decide (P ∧ j.U.L.fits y w) :=
  decide_eq_decide.mpr (iff_of_eq (congrArg₂ (fun a b => P ∧ j.U.L.fits a b) first second))

theorem sees_center (x : Ten.Input j.U.S) : (j.sees x).center = x.center :=
  Upper.tone_center (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) x

theorem center_sees {x y : Ten.Input j.U.S} (h : j.sees x = j.sees y) : x.center = y.center :=
  (j.sees_center x).symm.trans ((congrArg Ten.Input.center h).trans (j.sees_center y))

theorem rule_sees {x y : Ten.Input j.U.S} (h : j.sees x = j.sees y) : j.U.Tr x = j.U.Tr y :=
  congrArg (Upper.write (D.lev j.n) (D.slots j.n) D.program.rules (D.args j.n)) h

theorem rule_proper {x : Ten.Input j.U.S} (h : j.proper x) :
    j.U.Tr x = Upper.tr (D.lev j.n) (D.slots j.n) D.program.rules (D.args j.n) x :=
  congrArg (Upper.tr (D.lev j.n) (D.slots j.n) D.program.rules (D.args j.n)) h.2.1

end
end Gacs.Paper.Frontier.Stage
