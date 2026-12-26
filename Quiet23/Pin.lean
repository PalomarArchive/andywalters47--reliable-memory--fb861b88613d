module

public import Stamp23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Quiet23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Gap15 Seventeen.Locus
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime WorkBand.Loading WorkBand.Loading.Post
open Gacs.Paper.Uniform Live
open Sunrise23
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000

variable {g : Goal} {j : MachineStage g}
    {e : j.Task} {k : Bool} {y : ℤ} {a b c d t hi : Time}


/-- Only the direct donor interval, including the old and new read margins. -/
def rim (j : MachineStage g) (o : ℤ) (d T : Time) : Prop :=
  ∀ z ∈ Ten.I j.s.next.B o false, ∀ u, d < u+3*j.s.high → u ≤ T+3*j.s.high →
    j.h z u ∉ j.L.L.bad

def sustained (j : MachineStage g) (o : ℤ) (t : Time) : Prop :=
  ∃ h, h ≤ t ∧ t ≤ h+12000000000000*j.s.high ∧ candidate j.r j.h o h ∧
    ∀ w ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o w

/-- Physical source required only for a nonzero gate digit away from
the two possible damage intervals. Only this origin pays the exclusion. -/
def ingress (e : j.Task) (t : Time) (k : Bool) : Prop :=
  ∃ (o x : ℤ) (d T : Time), Ten.nearSide j.s.next.B e.x k o ∧
    belonging j.A o x T ∧ Live.safe j.s (some (j.data x T).core.val.age.val) = true ∧
    t+11000000000*halfRead j.s ≤ T ∧ T ≤ t+11500000000*halfRead j.s ∧
    rim j o d T ∧ d+10*j.s.high+12000000000*halfRead j.s ≤ T ∧ ¬sustained j o t

def quiet (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  (∀ y, Ten.nearSide j.s.next.B e.x k y → ∀ v,
    Nineteen.last j.r j.h y v t → ¬Nineteen.storedAt j.r j.h y v) ∧
  ∃ base : Fin 2 → ℕ, ∀ i lane, Post.uses j.s i lane →
    ∃ v, Gate j e.x (seedAt j.s e.u) hi i v ∧
      (Preserve.away base i → Post.digit j e.x i v k lane = true → ingress e t k)

def report (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  Stamp23.report e hi t k ∨ (soon g j e t ∧ quiet e hi t k)

def caseAt (e : j.Task) : Prop :=
  ∃ hi a b c d k, early e hi ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
    report e hi a k ∧ report e hi b (!k) ∧ report e hi c k ∧ report e hi d (!k)

def classGoal (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → caseAt e → answer e

def remaining (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → ¬caseAt e → answer e

theorem restore (paid : classGoal j) (rest : remaining j) : MailTime.Window g j := by
  intro e cold wide thin free
  by_cases h : caseAt e
  · exact paid e cold wide thin free h
  exact rest e cold wide thin free h

theorem includes (old : Stamp23.caseAt e) : caseAt e := by
  obtain ⟨hi,a,b,c,d,k,span,ab,bc,cd,one,two,three,four⟩ := old
  exact ⟨hi,a,b,c,d,k,span,ab,bc,cd,.inl one,.inl two,.inl three,.inl four⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Quiet23
