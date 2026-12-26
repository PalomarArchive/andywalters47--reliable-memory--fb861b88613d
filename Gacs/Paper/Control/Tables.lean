module

public import Gacs.Paper.Control.Paid

/-! The local inputs to the actual §§15.16 and 17.2 arguments, packaged on one concrete level. The common numeric requirement has its own §11 sufficient inequality. These are table statements for any history, before the separate clean-observation and geometry obligations. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- A vacant center cannot be switched directly to a living letter. -/
theorem Follows.vacant (a : Follows i d) (k : i.center.2.kind = .vac) :
    ¬d.kind.live := by
  intro h
  exact h.2 (a.fresh k h.1).1

/-- The output death clock either consumed the active call or was reset to full. -/
theorem Follows.served (a : Follows i d) (l : i.center.2.kind.live) (m : d.kind.live) :
    Fourteen.served i.center.2.death (some d.death) := by
  have q := (a.survivor l m).1.symm
  rw [q,timerOut]
  split
  · exact .inl rfl
  exact .inr (.inr (.inr rfl))

/-- Every extension caller really satisfies the age test on the correct receiving side. -/
theorem extensionCall (u : Input (Actor s)) (j : Bool) (k : Kind)
    (a : nongerm u j k) (h : Gap15.extensionKind k) : ∃ g, Gap15.receiving u (!j) g := by
  rcases a.2.2 with ⟨rfl,_⟩ | ⟨g,_,t⟩
  · obtain ⟨d,w⟩ := h
    simp [Kind.extension] at w
  exact ⟨g,t⟩

/-- The same projected Member caller carries both donor identity and permission to move inward. -/
theorem memberCall (u : Input (Actor s)) (j : Bool) (a : nongerm u j .member) :
    (u.side j).kind = .member ∧ directionOK j (u.side j).toCell := by
  rcases a.2.2 with ⟨_,t⟩ | ⟨g,h,_⟩
  · exact t
  cases g <;> contradiction

variable (r : Rates s) (h : History ℤ (S s))

/-- Every vacant and nongerm case in the letter table is a direct branch of the control rule. -/
theorem letters : LetterRules (scene r h) where
  fromVac _ _ q := (follows q).vacant
  writes _ _ _ q := (follows q).nongerm
  eligible _ _ _ _ q := q.1

/-- The concrete germ table has exactly the two allowed sources. -/
theorem germs : germWrites (scene r h) :=
  fun _ _ _ q => (follows q).germ

/-- The concrete live switch table preserves origin except during a real Finish. -/
theorem switches : switchTable (scene r h) := by
  rintro _ _ ⟨⟨u,rfl,q⟩,l,m⟩
  exact (follows q).switch l m

/-- The table for 15.16 uses the same local input and actual selected letter in every field. -/
theorem table (g : Gap15.funded s) : Gap15.Table (scene r h) where
  budget := g
  letter := letters r h
  germ := germs r h
  switch := switches r h
  slow := by
    rintro _ _ ⟨⟨u,rfl,q⟩,l,m⟩ b
    exact (follows q).slow l m b
  place _ v _ _ := legal_actor v
  offer := extensionCall
  heal u j a := (memberCall u j a).1
  direction u j a := (memberCall u j a).2

/-- Actual removal is covered by one shared fast Die phase, or the terminal branch. -/
def dieTable : Gap15.DieTable (scene r h) where
  duration _ := p₁
  length _ := by decide
  clock _ v := v.2.death.wait
  kill := by
    rintro _ _ ⟨i,rfl,q⟩ l k
    exact ((follows q).loss l k).imp id (fun a => ⟨0,a⟩)
  reset := by
    rintro _ _ ⟨i,rfl,q⟩ l m _ _ _
    left
    unfold status
    rw [ite_eq_left m]
    exact (follows q).served l m
  stable := by
    rintro _ _ ⟨i,rfl,q⟩ c m k b
    exact (follows q).stable c m k b

/-- One concrete control table supplies the entire local 14.18 and 15.16 protocol.
There are no trajectory preconditions in this package. -/
def protocol (g : Gap15.funded s) : Gap15.Protocol (fields r h) where
  table := table r h g
  kill := dieTable r h
  wait := sleeper r h
  heal := healCalls r h
  signal v := v.2.raise
  renew := memberUpdates r h
  ratio := by
    change s.high ≤ 2*s.low
    have a := (limits s).2.2.2.2
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at a ⊢
    linarith [(s.low).coe_nonneg]

end
end Gacs.Paper.Control
