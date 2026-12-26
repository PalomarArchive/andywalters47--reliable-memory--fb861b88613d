module

public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.Control.Tone

/-! §21.4. The rule of a simulated layer. Before the program reads its neighbors, a side without contact loses its color.
No decision of the control step depends on it. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Control (D S Hued)
variable {s : Level} {k : ℕ}

namespace Upper

def hue (z : Letter s k) : Bool := z.2.1.core.val.color

theorem dye_kind (c : Bool) (z : Letter s k) : (dye c z).2.1.kind = z.2.1.kind := rfl
theorem dye_hue (c : Bool) (z : Letter s k) : hue (dye c z) = c := rfl
theorem dye_self (z : Letter s k) : dye (hue z) z = z := rfl
theorem dye_twice (a b : Bool) (z : Letter s k) : dye a (dye b z) = dye a z := rfl
theorem dye_blank : dye false (vacancy s k) = vacancy s k := rfl

/-- An occupied letter in the color c. A vacancy stays the same. -/
def stain (c : Bool) (z : Letter s k) : Letter s k := if z.2.1.kind = .vac then z else dye c z

theorem stain_vac {c : Bool} {z : Letter s k} (h : z.2.1.kind = .vac) : stain c z = z := ite_eq_left h
theorem stain_live {c : Bool} {z : Letter s k} (h : z.2.1.kind ≠ .vac) : stain c z = dye c z := ite_eq_right h
theorem stain_kind (c : Bool) (z : Letter s k) : (stain c z).2.1.kind = z.2.1.kind := by unfold stain; split <;> rfl
theorem stain_clean (c : Bool) {z : Letter s k} (h : z ∉ (alphabet s k).bad) : stain c z ∉ (alphabet s k).bad := by
  unfold stain; split <;> exact h
theorem stain_rand (c : Bool) (z : Letter s k) : (alphabet s k).rand (stain c z) = (alphabet s k).rand z := by
  unfold stain; split <;> rfl
theorem dye_stain (a b : Bool) (z : Letter s k) : dye a (stain b z) = dye a z := by unfold stain; split <;> rfl

/-- An occupied center sees no color without contact. -/
def tone (i : Ten.Input (Letter s k)) : Ten.Input (Letter s k) :=
  if i.center.2.1.kind = .vac then i
  else ⟨i.center,fun j => stain (i.adjacent j && hue (i.side j)) (i.side j),i.adjacent⟩

theorem tone_vac {i : Ten.Input (Letter s k)} (h : i.center.2.1.kind = .vac) : tone i = i := ite_eq_left h
theorem tone_live {i : Ten.Input (Letter s k)} (h : i.center.2.1.kind ≠ .vac) :
    tone i = ⟨i.center,fun j => stain (i.adjacent j && hue (i.side j)) (i.side j),i.adjacent⟩ := ite_eq_right h
theorem tone_center (i : Ten.Input (Letter s k)) : (tone i).center = i.center := by unfold tone; split <;> rfl
theorem tone_adjacent (i : Ten.Input (Letter s k)) : (tone i).adjacent = i.adjacent := by unfold tone; split <;> rfl
theorem tone_kind (i : Ten.Input (Letter s k)) (j : Bool) : ((tone i).side j).2.1.kind = (i.side j).2.1.kind := by
  unfold tone; split
  · rfl
  exact stain_kind _ _

theorem tone_select {i : Ten.Input (Letter s k)} (h : i.center.2.1.kind ≠ .vac) :
    Control.shade false (select (tone i)) = Control.shade false (select i) := by
  rw [tone_live h]
  unfold select Control.shade
  congr 1
  funext j
  have key (b : Bool) (z : Letter s k) : (stain (b && hue z) z).1 = z.1 ∧
      Control.tint (if b = true then hue (stain (b && hue z) z) else false) (stain (b && hue z) z).2.1 =
        Control.tint (if b = true then hue z else false) z.2.1 := by
    unfold stain
    cases b <;> split <;> exact ⟨rfl,rfl⟩
  exact Prod.ext (key (i.adjacent j) (i.side j)).1 (key (i.adjacent j) (i.side j)).2

theorem tone_step (i : Ten.Input (Letter s k)) : Control.step s (select (tone i)) = Control.step s (select i) := by
  by_cases h : i.center.2.1.kind = .vac
  · rw [tone_vac h]
  have h' : (select (tone i)).center.2.kind ≠ .vac := by
    change (tone i).center.2.1.kind ≠ .vac
    rw [tone_center]; exact h
  rw [← Control.step_shade false (select (tone i)) h',tone_select h]
  exact Control.step_shade false (select i) h

theorem dye_clean {c : Bool} {z : Letter s k} (h : z ∉ (alphabet s k).bad) : dye c z ∉ (alphabet s k).bad := h

theorem tone_clean {i : Ten.Input (Letter s k)} (h : Ten.clean (alphabet s k) i) : Ten.clean (alphabet s k) (tone i) := by
  by_cases v : i.center.2.1.kind = .vac
  · rwa [tone_vac v]
  rw [tone_live v]
  exact ⟨h.1,fun j => stain_clean _ (h.2 j)⟩

variable (a : Sizes) (P : Nine.Rules) (F : Nine.Params)

/-- The rule of the layer. -/
def rule (i : Ten.Input (Raw s a)) : Output s a := tr s a P F (tone i)

theorem rule_head (i : Ten.Input (Raw s a)) :
    (rule a P F i).1 = Control.put (Control.step s.next (select i))
      (latch s.next ((a.bus s).controlOf
        (send s a P F (Fourteen.ports (alphabet s.next (aux s a)) (tone i))).1)) := by
  rw [rule,head,tone_step]

theorem rule_kind (i : Ten.Input (Raw s a)) : (rule a P F i).1.kind = (Control.step s.next (select i)).kind := by
  rw [rule,kind,tone_step]

/-- Every contact joins cells of one color. -/
def matched (i : Ten.Input (Letter s k)) := ∀ j, i.adjacent j = true → hue (i.side j) = hue i.center

/-- What the program is shown: the color of the cell on each side with contact. -/
theorem tone_matched {i : Ten.Input (Letter s k)} (h : matched i) (o : i.center.2.1.kind ≠ .vac) :
    tone i = ⟨i.center,fun j => stain (i.adjacent j && hue i.center) (i.side j),i.adjacent⟩ := by
  rw [tone_live o]
  congr 1
  funext j
  cases e : i.adjacent j
  · rfl
  · rw [h j e]

/-- The input as read by a cell of physical color c. The center shows that
color, and so does each side through an open contact. -/
def dress (c : Bool) (z : Ten.Input (Letter s k)) : Ten.Input (Letter s k) :=
  ⟨dye c z.center,fun j => dye (z.adjacent j && c) (z.side j),z.adjacent⟩

theorem dress_matched (c : Bool) (z : Ten.Input (Letter s k)) : matched (dress c z) := by
  intro j h
  change (z.adjacent j && c) = c
  rw [show z.adjacent j = true from h,Bool.true_and]

theorem dress_clean (c : Bool) {z : Ten.Input (Letter s k)} (h : Ten.clean (alphabet s k) z) :
    Ten.clean (alphabet s k) (dress c z) := ⟨h.1,fun j => h.2 j⟩

theorem tone_dress (c : Bool) (z : Ten.Input (Letter s k)) : tone (dress c z) = dress c z := by
  by_cases h : (dress c z).center.2.1.kind = .vac
  · exact tone_vac h
  rw [tone_matched (dress_matched c z) h]
  unfold dress
  congr 1
  funext j
  unfold stain
  split <;> rfl

theorem rule_dress (c : Bool) (z : Ten.Input (Raw s a)) :
    rule a P F (dress c z) = tr s a P F (dress c z) := by rw [rule,tone_dress]

/-- The program does not read a vacant side. -/
theorem ports_same {i z : Ten.Input (Letter s k)} (center : i.center = z.center) (adj : i.adjacent = z.adjacent)
    (side : ∀ j, i.side j = z.side j ∨ ((i.side j).2.1.kind = .vac ∧ (z.side j).2.1.kind = .vac)) :
    Fourteen.ports (alphabet s k) i = Fourteen.ports (alphabet s k) z := by
  have blind {y : Letter s k} (h : y.2.1.kind = .vac) : ¬Fourteen.seenLetter (alphabet s k) y := fun seen => seen.1 h
  unfold Fourteen.ports
  rw [center,adj]
  congr 1
  · funext j
    rcases side j with e|⟨p,q⟩
    · rw [e]
    rw [ite_eq_right (blind p),ite_eq_right (blind q)]
  funext j
  rcases side j with e|⟨p,q⟩
  · rw [e]
  rw [ite_eq_right fun h => blind p h.2,ite_eq_right fun h => blind q h.2]

/-- A neighborhood w, seen by a colony of color c through raw letters z. The program computes the rule of the layer. -/
theorem rule_read {w z : Ten.Input (Raw s a)} {c : Bool} (on : w.center.2.1.kind ≠ .vac)
    (center : w.center = dye c z.center) (adj : w.adjacent = z.adjacent)
    (side : ∀ j, ∃ d, w.side j = stain d (z.side j))
    (fit : ∀ j, w.adjacent j = true → (w.side j).2.1.kind ≠ .vac → hue (w.side j) = c) :
    rule a P F w = tr s a P F (dress c z) := by
  unfold rule tr
  refine congrArg (write s a P F) (ports_same ((tone_center w).trans center) ((tone_adjacent w).trans adj) fun j => ?_)
  obtain ⟨d,e⟩ := side j
  rw [tone_live on]
  change stain (w.adjacent j && hue (w.side j)) (w.side j) = dye (z.adjacent j && c) (z.side j) ∨
    ((stain (w.adjacent j && hue (w.side j)) (w.side j)).2.1.kind = .vac ∧ (z.side j).2.1.kind = .vac)
  have kind : (w.side j).2.1.kind = (z.side j).2.1.kind := by rw [e,stain_kind]
  by_cases v : (w.side j).2.1.kind = .vac
  · exact .inr ⟨(stain_kind _ _).trans v,kind.symm.trans v⟩
  refine .inl ?_
  rw [stain_live v,← adj]
  have h : (w.adjacent j && hue (w.side j)) = (w.adjacent j && c) := by
    cases f : w.adjacent j
    · rfl
    · rw [fit j f v]
  rw [h,e,dye_stain]

end Upper
end
end Gacs.Paper.Frontier
