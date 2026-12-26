module

public import Gacs.Paper.Uniform.LiveDeck23
public import Gacs.Paper.Uniform.LiveMailBanks
public import Gacs.Paper.Uniform.LiveSwitch
public import Gacs.Paper.Uniform.LiveWatch

/-! After the compute stage begins, the new first command is lane traffic alone.
These are the two facts the later proofs used about the old send. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Deck23
open Twelve
open scoped Classical
noncomputable section

/-- Lane traffic as a function of the three mail cards. -/
def lanesOf (s : Level) (i : Ten.Input Card) (o : Orders) : Orders :=
  [false,true].foldl (fun u k => [false,true].foldl (fun w l =>
    let c := Pace23.physical s i k l
    (c.edit .pay).write k l .pay ((c.edit .util).write k l .util w)) u) o

theorem lanes_of (s : Level) (v : Ten.Input View) (o : Orders) :
    lanes s v o = lanesOf s (ports v View.card) o := rfl

private theorem writeBlank (k l : Bool) (f : Field) (o : Orders) (m : Mutation) :
    (m.write k l f o).put = o.put ∧ (m.write k l f o).get = o.get := by
  cases m <;> exact ⟨rfl,rfl⟩

variable (s : Level) (i : Ten.Input Card)

theorem mailOnly : (lanesOf s i {}).put = none ∧ (lanesOf s i {}).get = none := by
  simp only [lanesOf,List.foldl,(writeBlank _ _ _ _ _).1,(writeBlank _ _ _ _ _).2]
  exact ⟨trivial,trivial⟩

theorem spared (x : ℕ) (h : Bool) (e : x < 32) : Mail.code (lanesOf s i {}) x h = Mail.idle := by
  have d (k l : Bool) (f : Field) : x ≠ track k l f := by
    unfold track Slot.link
    omega
  simp only [lanesOf,List.foldl,Mail.changed,ite_eq_right (d _ _ _)]
  rfl

theorem stage_late (v : Ten.Input View) (h : s.compute ≤ v.center.head.age) :
    stage s v = lanesOf s (ports v View.card) {} := by
  have e : decide (v.center.head.age < s.compute) = false := decide_eq_false (not_lt.mpr h)
  simp only [stage,e,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  rfl

theorem silent {k : ℕ} (b : Systematic.watch k) : Systematic.quiet (lanesOf s i {}) k := by
  have two {o : Orders} (a : Systematic.quiet o k) (d l : Bool) :=
    (a.write b d l .util ((Pace23.physical s i d l).edit .util)).write b d l .pay ((Pace23.physical s i d l).edit .pay)
  have ini : Systematic.quiet {} k := ⟨rfl,rfl⟩
  exact two (two (two (two ini false false) false true) true false) true true

private theorem tap_blank (k : Bool) (d : ℕ) (o : Orders) (m : Mutation) :
    (Pace23.tapPair k d o m).put = o.put ∧ (Pace23.tapPair k d o m).get = o.get := by
  cases m <;> exact ⟨rfl,rfl⟩

private theorem tap_else (k : Bool) (d : ℕ) (o : Orders) (m : Mutation) (x : ℕ) (h : Bool) (e : x ≠ d) :
    Mail.code (Pace23.tapPair k d o m) x h = Mail.code o x h := by
  cases m
  case keep => rfl
  case move a src => exact Mail.copied_else o x d h (some (some (!k),src)) e
  case clear => exact Mail.cleared_else _ _ _ _ e
  case post => rfl

theorem bank_blank (v : Ten.Input View) (sign : Bool → Bool) (a b : Bool) (o : Orders) (j : Bool) :
    (bank s v sign a b o j).put = o.put ∧ (bank s v sign a b o j).get = o.get := by
  unfold bank
  split_ifs
  all_goals first
    | exact ⟨rfl,rfl⟩
    | (split
       · exact ⟨rfl,rfl⟩
       · exact ⟨(tap_blank _ _ _ _).1.trans (tap_blank _ _ _ _).1,(tap_blank _ _ _ _).2.trans (tap_blank _ _ _ _).2⟩)

theorem bank_else (v : Ten.Input View) (sign : Bool → Bool) (a b : Bool) (o : Orders) (j : Bool)
    (x : ℕ) (h : Bool) (e : x ≠ Slot.retrieved j) (f : x ≠ Slot.received j) :
    Mail.code (bank s v sign a b o j) x h = Mail.code o x h := by
  have z : Mail.code (zero o j) x h = Mail.code o x h :=
    (Mail.cleared_else _ _ _ _ f).trans (Mail.cleared_else _ _ _ _ e)
  unfold bank
  split_ifs
  all_goals first
    | rfl
    | exact z
    | (split
       · rfl
       · exact (tap_else _ _ _ _ _ _ f).trans (tap_else _ _ _ _ _ _ e))

/-- The whole first stage of a guarded call copies no payload, at any age. -/
theorem stage_only (v : Ten.Input View) : (stage s v).put = none ∧ (stage s v).get = none := by
  have m := mailOnly s (ports v View.card)
  unfold stage
  dsimp only
  split
  · exact ⟨((bank_blank _ _ _ _ _ _ _).1.trans (bank_blank _ _ _ _ _ _ _).1).trans m.1,
      ((bank_blank _ _ _ _ _ _ _).2.trans (bank_blank _ _ _ _ _ _ _).2).trans m.2⟩
  · exact m

/-- It leaves every low slot but the two receiver banks alone. -/
theorem stage_spared (v : Ten.Input View) (x : ℕ) (h : Bool) (e : x < 32)
    (a : ∀ j, x ≠ Slot.retrieved j) (b : ∀ j, x ≠ Slot.received j) :
    Mail.code (stage s v) x h = Mail.idle := by
  have m := spared s (ports v View.card) x h e
  unfold stage
  dsimp only
  split
  · exact ((bank_else _ _ _ _ _ _ _ _ _ (a _) (b _)).trans (bank_else _ _ _ _ _ _ _ _ _ (a _) (b _))).trans m
  · exact m

theorem hot_late (cfg : Config) (v : Ten.Input View) (last : Bool) (h : s.compute ≤ v.center.head.age) :
    Seal23.hot s cfg v.center.head last = false := by
  have e : decide (v.center.head.age < s.compute) = false := decide_eq_false (not_lt.mpr h)
  simp only [Seal23.hot,e,Bool.and_false]

/-- From the compute stage on, the receiver changes nothing of the raw reply. -/
theorem issue_late (codec : Need → Rows) (cfg : Config) (v : Ten.Input View) (last adv same : Bool)
    (h : s.compute ≤ v.center.head.age) :
    issueWith codec s cfg v last adv same = rawIssue codec s cfg v last adv same :=
  Seal23.patch_cold _ _ _ _ _ _ _ _ (hot_late s cfg v last h)

/-- Its narrow bits are private at every age. -/
theorem issue_other (codec : Need → Rows) (cfg : Config) (v : Ten.Input View) (last adv same : Bool)
    (k : ℕ) (free : k < 4 ∨ (8 ≤ k ∧ k < 10) ∨ 19 ≤ k) :
    (issueWith codec s cfg v last adv same).mail.narrow k =
      (rawIssue codec s cfg v last adv same).mail.narrow k := by
  rw [issueWith,Seal23.patch_mail]
  split
  · have : ¬(4 ≤ k ∧ k < 8) ∧ ¬(10 ≤ k ∧ k < 16) ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 18 := by omega
    obtain ⟨a,b,c,d,e⟩ := this
    simp [Seal23.select,a,b,c,d,e]
  · rfl

end
end Gacs.Paper.Uniform.Live.Deck23
