module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Control.Inheritance

/-! A neighborhood of an upper layer against the form in which the machine below holds it. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open scoped Classical
noncomputable section

namespace Upper
variable {s : Twelve.Level} {k : ℕ}

theorem ports_match {x y : Ten.Input (Letter s k)} (mid : x.center = y.center)
    (main : ∀ j, (x.side j = y.side j ∧ x.adjacent j = y.adjacent j) ∨
      (¬Fourteen.seenLetter (alphabet s k) (x.side j) ∧ ¬Fourteen.seenLetter (alphabet s k) (y.side j))) :
    Fourteen.ports (alphabet s k) x = Fourteen.ports (alphabet s k) y := by
  unfold Fourteen.ports
  rw [mid]
  congr 1
  · funext j
    rcases main j with ⟨e,_⟩|⟨l,r⟩
    · rw [e]
    rw [ite_eq_right l,ite_eq_right r]
  funext j
  rcases main j with ⟨e,b⟩|⟨l,r⟩
  · rw [e,b]
  rw [ite_eq_right fun h => l h.2,ite_eq_right fun h => r h.2]

/-- Two inputs with the same visible letters show the same ports in one paint. -/
theorem ports_dress {x y : Ten.Input (Letter s k)} (c : Bool) (mid : dye c x.center = dye c y.center)
    (main : ∀ j, (x.side j = y.side j ∧ x.adjacent j = y.adjacent j) ∨
      (¬Fourteen.seenLetter (alphabet s k) (x.side j) ∧ ¬Fourteen.seenLetter (alphabet s k) (y.side j))) :
    Fourteen.ports (alphabet s k) (dress c x) = Fourteen.ports (alphabet s k) (dress c y) := by
  refine ports_match mid fun j => (main j).imp (fun h => ⟨?_,h.2⟩) fun h =>
    ⟨fun g => h.1 ((seen_iff (dye_kind _ _)).mp g),fun g => h.2 ((seen_iff (dye_kind _ _)).mp g)⟩
  change dye (x.adjacent j && c) (x.side j) = dye (y.adjacent j && c) (y.side j)
  rw [h.1,h.2]

/-- The machine holds the letters of its two sides in the color of its own row, and a side
without contact in the standard color. The rule of the layer reads an input in just this form. -/
theorem ports_read {w z : Ten.Input (Letter s k)} {c : Bool} (on : w.center.2.1.kind ≠ .vac)
    (center : w.center = dye c z.center)
    (side : ∀ j, (w.adjacent j = z.adjacent j ∧ ∃ d, w.side j = stain d (z.side j)) ∨
      (¬Fourteen.seenLetter (alphabet s k) (w.side j) ∧ ¬Fourteen.seenLetter (alphabet s k) (z.side j)))
    (fit : ∀ j, w.adjacent j = true → Fourteen.seenLetter (alphabet s k) (w.side j) → hue (w.side j) = c) :
    Fourteen.ports (alphabet s k) (tone w) = Fourteen.ports (alphabet s k) (dress c z) := by
  have mid : (tone w).center = (dress c z).center := (tone_center w).trans center
  have main : ∀ j, ((tone w).side j = (dress c z).side j ∧ (tone w).adjacent j = (dress c z).adjacent j) ∨
      (¬Fourteen.seenLetter (alphabet s k) ((tone w).side j) ∧
        ¬Fourteen.seenLetter (alphabet s k) ((dress c z).side j)) := by
    intro j
    have hides : ¬Fourteen.seenLetter (alphabet s k) (w.side j) → ¬Fourteen.seenLetter (alphabet s k) (z.side j) →
        (¬Fourteen.seenLetter (alphabet s k) ((tone w).side j) ∧
          ¬Fourteen.seenLetter (alphabet s k) ((dress c z).side j)) := fun l r =>
      ⟨fun h => l ((seen_iff (tone_kind w j)).mp h),fun h => r ((seen_iff (dye_kind _ _)).mp h)⟩
    rcases side j with ⟨adj,d,e⟩|⟨l,r⟩
    · have kind : (w.side j).2.1.kind = (z.side j).2.1.kind := by rw [e,stain_kind]
      by_cases v : Fourteen.seenLetter (alphabet s k) (w.side j)
      · refine .inl ⟨?_,(congrFun (tone_adjacent w) j).trans adj⟩
        have live : (w.side j).2.1.kind ≠ .vac := v.1
        rw [tone_live on]
        change stain (w.adjacent j && hue (w.side j)) (w.side j) = dye (z.adjacent j && c) (z.side j)
        rw [stain_live live,← adj]
        have h : (w.adjacent j && hue (w.side j)) = (w.adjacent j && c) := by
          cases f : w.adjacent j
          · rfl
          · rw [fit j f v]
        rw [h,e,dye_stain]
      exact .inr (hides v fun h => v ((seen_iff kind).mpr h))
    exact .inr (hides l r)
  exact ports_match mid main

end Upper

namespace Upper
variable {s : Twelve.Level} {a : Sizes} {P : Nine.Rules} {F : Nine.Params}

/-- An occupied cell keeps its color. A waking cell takes the color of a side in contact, which is the same. -/
theorem rule_hue {i : Ten.Input (Raw s a)} (m : matched i) (old : i.center.2.1.kind ≠ .vac)
    (new : (rule a P F i).1.kind ≠ .vac) : (rule a P F i).1.core.val.color = hue i.center := by
  rw [rule_head] at new ⊢
  rcases (Control.with_result (select i) _).inherits old new with e|⟨b,adj,e⟩
  · exact e
  have g : (Control.alphabet s.next).present (select i).center ∧
      Fourteen.seenLetter (Control.alphabet s.next) ((select i).side b) ∧ i.adjacent b = true := by
    change (if _ ∧ _ then i.adjacent b else false) = true at adj
    split at adj
    · rename_i h; exact ⟨h.1,h.2,adj⟩
    exact (Bool.false_ne_true adj).elim
  refine e.trans (Eq.trans ?_ (m b g.2.2))
  change (if _ then (select i).side b else _).2.core.val.color = _
  rw [ite_eq_left g.2.1]
  rfl

end Upper

namespace Stage
variable {D : Design} {δ : ℝ} (j : Stage D δ)

/-- The color of a letter of the upper layer. -/
def hueOf (z : j.U.S) : Bool := Upper.hue (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) z

theorem rule_hue {x : Ten.Input j.U.S} (h : j.proper x) (old : x.center.2.1.kind ≠ .vac)
    (new : (j.U.Tr x).1.kind ≠ .vac) (b : Bool) : j.hueOf (b,j.U.Tr x) = j.hueOf x.center :=
  Upper.rule_hue (s:=D.lev j.n) (a:=D.slots j.n) (P:=D.program.rules) (F:=D.args j.n) h.2.2 old new

theorem hueOf_fits {y z : j.U.S} (h : j.U.L.fits y z) : j.hueOf y = j.hueOf z :=
  D.toTower.fits_up (Nat.succ_ne_zero j.n) h

/-- In a real neighborhood contact comes with one color. -/
theorem contact_hue {B : ℕ} {w : ℤ → j.U.S} {x : ℤ} {k : Bool}
    (h : (Ten.neighborhood j.U.L B w x).adjacent k = true) :
    j.hueOf ((Ten.neighborhood j.U.L B w x).side k) = j.hueOf (w x) := by
  change (Ten.port j.U.L B w x k).2 = true at h
  change j.hueOf (Ten.port j.U.L B w x k).1 = _
  by_cases g : ∃ y, Ten.neighbor j.U.L B w x k y
  · simp only [Ten.port,dite_eq_left g] at h ⊢
    exact (j.hueOf_fits (of_decide_eq_true h).2).symm
  simp only [Ten.port,dite_eq_right g] at h
  exact (Bool.false_ne_true h).elim

theorem sees_read {w z : Ten.Input j.U.S} {c : Bool} (on : j.U.L.present w.center)
    (center : w.center = Upper.dye c z.center)
    (side : ∀ k, (w.adjacent k = z.adjacent k ∧ ∃ d, w.side k = Upper.stain d (z.side k)) ∨
      (¬Fourteen.seenLetter j.U.L (w.side k) ∧ ¬Fourteen.seenLetter j.U.L (z.side k)))
    (fit : ∀ k, w.adjacent k = true → j.hueOf (w.side k) = c) :
    j.sees (Upper.dress c z) = j.sees w := by
  have h := Upper.ports_read (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) (w:=w) (z:=z)
    on center side (fun k a _ => fit k a)
  refine Eq.trans (congrArg (Fourteen.ports j.U.L) ?_) h.symm
  exact Upper.tone_dress _ _

theorem sees_dress {x y : Ten.Input j.U.S} (c : Bool) (mid : Upper.dye c x.center = Upper.dye c y.center)
    (main : ∀ k, (x.side k = y.side k ∧ x.adjacent k = y.adjacent k) ∨
      (¬Fourteen.seenLetter j.U.L (x.side k) ∧ ¬Fourteen.seenLetter j.U.L (y.side k))) :
    j.sees (Upper.dress c x) = j.sees (Upper.dress c y) := by
  refine (congrArg (Fourteen.ports j.U.L) (Upper.tone_dress _ _)).trans (Eq.trans ?_
    (congrArg (Fourteen.ports j.U.L) (Upper.tone_dress _ _)).symm)
  exact Upper.ports_dress (s:=(D.lev j.n).next) (k:=Upper.aux (D.lev j.n) (D.slots j.n)) (x:=x) (y:=y) c mid main

end Stage
end
end Gacs.Paper.Frontier
