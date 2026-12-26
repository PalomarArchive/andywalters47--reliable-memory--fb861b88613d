module

public import Gacs.Paper.Uniform.Receive
public import Gacs.Paper.Uniform.Sprout

/-! I → Upper.emit. Apply the incoming extension and growth
tests in both directions with independent paid countdowns.
A due live claim holds its count while exercising pressure. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def stronger {a b : Sample → Kind} (j : Bool) (x : Rank 78 a) (y : Rank 78 b) :
    Gate 82 (fun z => Fourteen.stronger j (a z) (b z)) :=
  match j with
  | false => ((Num.lt y x).rewrite (q:=fun z => Fourteen.stronger false (a z) (b z)) (by intro z; simp [Fourteen.stronger])).widen
  | true => ((Num.le y x).rewrite (q:=fun z => Fourteen.stronger true (a z) (b z)) (by
      intro z
      simp only [Fourteen.stronger,and_true]
      rw [le_iff_lt_or_eq, ranking.1.eq_iff,eq_comm (a:=b z)])).widen

def intended (j : Bool) := intent (some j) (!j)

def weaker (j : Bool) : Gate 87 (fun x => nonGermLess (Control.front x.seen) j) :=
  Gate.and (stronger j (intended j) (headIn none).kind.widen).widen
    (Gate.and (Num.lt (Num.lit 1) ((watchIn (some j)).depth j).widen)
      (Gate.and (Bit.no ((watchIn (some j)).dying j).widen)
        (Gate.or (atKind (some (!j)) .vac).widen
          (stronger j (intended j) (intended (!j))))))

/-- The only cross-boundary depth exception in an incoming
offer. The sender itself must check its actual back link. -/
def firstArm (i : Spot) (j : Bool) :
    Gate 69 (fun x => (site i x).kind.extension j ∧
      (site i x).addr.val = endAddr x.s j + sign j) :=
  Gate.and (armAt i j) (Signed.eq (headIn i).addr.widen
    ((endPos j).add (Signed.lit (sign j))).widen)

def weakerArm (j : Bool) : Gate 87 (fun x => armLess (Control.front x.seen) j) :=
  Gate.and (stronger j (intended j) (headIn none).kind.widen).widen
    (Gate.and (Gate.or (Num.lt (Num.lit 1) ((watchIn (some j)).depth j).widen)
        (firstArm (some j) (!j)).widen)
      (Gate.and (Bit.no ((watchIn (some j)).dying j).widen)
        (Gate.or (atKind (some (!j)) .vac).widen
          (stronger j (intended j) (intended (!j))))))

def permit (j : Bool) : Gate 71 (fun x => Fourteen.permit (Control.front x.seen) j) :=
  Gate.and (timerIn (some j)).dying.no ((cellIn (some j)).creating (!j)).yes.widen

def timing (j g : Bool) : Gate 67 (fun x => Control.timed x.seen j g) :=
  match g with
  | false => (extensionAt (some j)).widen
  | true =>
    (Gate.and (windowAt (some j)) ((cellIn (some j)).growing (!j)).yes.widen).rewrite
      (by intro x; exact and_assoc)

/-- A left arm whose clock is about to finish is not called off. -/
def ripeArm : Gate 81 (fun x => x.seen.center.2.kind = .growth false ∧
    x.s.U-1 ≤ x.seen.center.2.core.val.age.val+12000*x.s.Q) :=
  Gate.and (atKind none (.growth false)).widen
    (Num.le (Num.sub sizeU.widen (Num.lit 1))
      (Num.add (headIn none).age.widen (Num.mul (Num.lit 12000) sizeQ.widen)))

/-- A matched channel or growth sibling cancels the timer.
The tie break still compares competing directions. -/
def pairedArm (j g : Bool) : Gate 86 (fun x => x.seen.center.2.kind = Fourteen.ext g (!j) ∧ paired (Control.cells x.seen) j) :=
  Gate.and (atKind none (Fourteen.ext g (!j))).widen (pairAt j)

def extensionRequest (j g : Bool) : Gate 90 (fun x => Control.extRequest x.seen j g) :=
  let p : Gate 86 (fun x => ((Control.front x.seen).side j).wish (!j) =
        Fourteen.ext g (!j) ∧ Fourteen.permit (Control.front x.seen) j) :=
    Gate.and (Rank.eq (intended j).widen (Rank.pure (Fourteen.ext g (!j)))) (permit j).widen
  (Gate.and (Gate.and (Gate.and (Gate.neg (atKind none .vac).widen) (timing j g).widen)
      (Gate.and p.widen (Gate.neg ripeArm.widen)))
    (Gate.and (weakerArm j).widen (Gate.neg (pairedArm j g).widen))).rewrite
      (by
        intro x
        simp only [Control.extRequest,Control.attached,not_or]
        constructor
        · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩,e⟩,f,g⟩
          exact ⟨a,b,f,c,d,g,e⟩
        · rintro ⟨a,b,f,c,d,g,e⟩
          exact ⟨⟨⟨a,b⟩,⟨c,d⟩,e⟩,f,g⟩)

def due (j g : Bool) : Gate 91 (fun x => Control.dueExt x.seen j g) :=
  Gate.and (extensionRequest j g) (Num.eq ((localIn none).growWait j g).widen (Num.lit 1))

def growthClock (j g : Bool) : Num 98 (fun x => (Control.growTick x.seen j g).val) :=
  let w := (localIn none).growWait j g
  let c := tick (fun x => x.seen.center.2.growWait j g) (Bit.ofGate (extensionRequest j g)) w.widen
  let guard : Gate 92 (fun x => Control.dueExt x.seen j g ∧ x.seen.center.2.kind.live) :=
    Gate.and (due j g) (livingAt none).widen
  (choose guard.widen w.widen c).rename (by
    intro x
    simp only [Control.growTick]
    exact (apply_ite Fin.val _ _ _).symm)

def plantPressure : Gate 96 (fun x => Control.extPressure x.seen) :=
  Gate.and (livingAt none).widen (Gate.either (fun j => Gate.either (due j)))

def germOrder (j : Bool) : Gate 84 (fun x => Control.gOrder x.seen j) :=
  Gate.and (atKind (some j) .germ).widen
    (Gate.and (Rank.eq (intended j) (Rank.pure .germ)) (Gate.and (permit j).widen (cedes j)))

def requestPending : Gate 95 (fun x =>
    x.seen.center.2.death.dying ∧ ∃ j g, Control.extRequest x.seen j g) :=
  Gate.and (timerIn none).dying.yes.widen
    (Gate.either (fun j => Gate.either (extensionRequest j)))

/-- Seven tests in a row as a balanced tree. -/
theorem seven {α : Type} {a b c d e f g : Prop} {i₁ : Decidable ((a ∨ b) ∨ (c ∨ d))}
    {i₂ : Decidable (a ∨ b)} {i₃ j₁ : Decidable a} {i₄ j₃ : Decidable c} {i₅ : Decidable (e ∨ f)}
    {i₆ j₅ : Decidable e} {i₇ j₇ : Decidable g} {j₂ : Decidable b} {j₄ : Decidable d}
    {j₆ : Decidable f} {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : α} :
    (@ite _ _ i₁ (@ite _ _ i₂ (@ite _ _ i₃ x₁ x₂) (@ite _ _ i₄ x₃ x₄))
      (@ite _ _ i₅ (@ite _ _ i₆ x₅ x₆) (@ite _ _ i₇ x₇ x₈))) =
    @ite _ _ j₁ x₁ (@ite _ _ j₂ x₂ (@ite _ _ j₃ x₃ (@ite _ _ j₄ x₄
      (@ite _ _ j₅ x₅ (@ite _ _ j₆ x₆ (@ite _ _ j₇ x₇ x₈)))))) := by
  by_cases ha : a
  · simp [ha]
  by_cases hb : b
  · simp [ha,hb]
  by_cases hc : c
  · simp [ha,hb,hc]
  by_cases hd : d
  · simp [ha,hb,hc,hd]
  by_cases he : e
  · simp [ha,hb,hc,hd,he]
  by_cases hf : f
  · simp [ha,hb,hc,hd,he,hf]
  simp [ha,hb,hc,hd,he,hf]

/-- Two nested claims as two tests. -/
theorem twice {α : Type} {a b c d e f : Prop}
    {i₁ : Decidable ((a ∧ b ∧ ¬c) ∨ ((¬a ∨ (b ∧ c)) ∧ (d ∧ e ∧ ¬f)))}
    {i₂ : Decidable ((a ∧ ¬b) ∨ ((¬a ∨ (b ∧ c)) ∧ (d ∧ ¬e)))}
    {j₁ : Decidable a} {j₂ : Decidable b} {j₃ : Decidable c}
    {k₁ l₁ : Decidable d} {k₂ l₂ : Decidable e} {k₃ l₃ : Decidable f} {h v x : α} :
    (@ite _ _ i₁ h (@ite _ _ i₂ v x)) =
    @ite _ _ j₁ (@ite _ _ j₂ (@ite _ _ j₃ (@ite _ _ k₁ (@ite _ _ k₂ (@ite _ _ k₃ x h) v) x) h) v)
      (@ite _ _ l₁ (@ite _ _ l₂ (@ite _ _ l₃ x h) v) x) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    by_cases he : e <;> by_cases hf : f <;> simp [ha,hb,hc,hd,he,hf]

def germFirst : Gate 95 (fun x => Control.gOrder x.seen false ∧ ¬(Control.gOrder x.seen true ∧
    gLess true (x.seen.side false).2.sprout (x.seen.side true).2.sprout)) :=
  Gate.and (germOrder false).widen
    (Gate.neg (Gate.and (germOrder true).widen (contest (some false) (some true) true).widen))

/-- The seven cases of the plain wake action as a balanced tree. -/
def plainOther : Change 108 (fun x => Control.plainOther x.seen) :=
  (Change.branch (d := 106)
    (Gate.or (Gate.or (d := 91) (due false false) (due true false))
      (Gate.or (d := 91) (due false true) (due true true))).widen
    (Change.branch (d := 104) (Gate.or (d := 91) (due false false) (due true false)).widen
      (Change.branch (d := 102) (due false false).widen (receiver false (.channel true)) (receiver true (.channel false)))
      (Change.branch (d := 102) (due false true).widen (receiver false (.growth true)) (receiver true (.growth false))))
    (Change.branch (d := 104) (Gate.or (d := 95) germFirst (germOrder true).widen).widen
      (Change.branch (d := 102) germFirst.widen (receiver false .germ) (receiver true .germ))
      (Change.branch (d := 102) requestPending.widen pending.widen germ.widen))).rename (by
    intro x
    unfold Control.plainOther
    exact seven)

/-- The timer of the arm on side j is due. -/
def armDue (j : Bool) : Gate 93 (fun x => ∃ g, Control.dueExt x.seen j g) := Gate.either (due j)

/-- An arm sender on side j addresses the marked center. -/
def growClaim (j : Bool) : Gate 93 (fun x => Control.growClaim x.seen j) :=
  Gate.and (timerIn none).dying.yes.widen (Gate.either (extensionRequest j))

/-- The claim on side j lets the next action through. -/
def growPasses (j : Bool) : Gate 99 (fun x => ¬Control.growClaim x.seen j ∨
    (x.seen.adjacent j = true ∧ ∃ g, Control.dueExt x.seen j g)) :=
  (Gate.or (d := 96) (Gate.neg (growClaim j).widen) (Gate.and (d := 95) (adj j).yes.widen (armDue j).widen)).widen

def growWaits (j : Bool) : Gate 99 (fun x => Control.growClaim x.seen j ∧
    x.seen.adjacent j = true ∧ ¬∃ g, Control.dueExt x.seen j g) :=
  Gate.and (d := 98) (growClaim j).widen
    (Gate.and (d := 97) (adj j).yes.widen (Gate.neg (armDue j).widen))

def growLeaves (j : Bool) : Gate 99 (fun x => Control.growClaim x.seen j ∧ ¬x.seen.adjacent j = true) :=
  Gate.and (d := 98) (growClaim j).widen (Gate.neg (adj j).yes.widen)

def other : Change 116 (fun x => Control.other x.seen) :=
  (Change.branch (d := 114)
    (Gate.or (d := 100) (growWaits false).widen (Gate.and (growPasses false) (growWaits true))).widen
    pending.widen
    (Change.branch (d := 112)
      (Gate.or (d := 100) (growLeaves false).widen (Gate.and (growPasses false) (growLeaves true))).widen
      disappear.widen plainOther.widen)).rename (by
    intro x
    unfold Control.other Control.growYield
    exact twice)

end
end Gacs.Paper.Uniform.Template
