module

public import Gacs.Paper.Frontier.CallerObserved

/-! §§10,19.5 → §20.2. To force a change of a previously live
upper letter it suffices to write the deterministic control slice. No
assumption on utility, packet fields or the new Rand operand is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

set_option maxRecDepth 3600
variable {slots : Upper.Sizes}
open LetterRead

theorem fromCode (x z : Control.D s.next) (trial : HeadWord s slots)
    (wire : ctl s slots trial = Binary.code z) (mark : Changed x z)
    (mail : Packets s slots.packet) : (LetterRead.raw s slots trial mail).2.1 ≠ x := by
  have valid : ∃ d, Binary.code d = ctl s slots trial := ⟨_,wire.symm⟩
  have f : LetterRead.fetch s slots trial = z := by
    rw [LetterRead.fetch,dite_eq_left valid]
    exact Binary.injective _ (valid.choose_spec.trans wire)
  rw [LetterRead.raw,LetterRead.combine,LetterRead.base,f]
  by_cases gone : z.kind = .vac
  · rw [LetterRead.read,dite_eq_left gone]
    intro h
    have dead := (congrArg (fun d : Control.D s.next => d.death.dying) h).trans (mark.1 gone)
    split at dead <;> cases dead
  rw [LetterRead.read,dite_eq_right gone]
  intro equal
  have e : z.tick = x.tick := congrArg (fun d : Control.D s.next => d.tick) equal
  exact (Bool.not_eq_self _).mp ((mark.2 gone).symm.trans e)

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
namespace Field
variable {o : ℤ}

theorem binaryWrong (s : Level) (v : Upper.Sizes) (f : ℕ → Bool)
    (x z : Control.D s.next) (mark : Changed x z)
    (mail : Packets s v.packet)
    (back : (LetterRead.raw s v (fun i => f i.val) mail).2.1 = x) :
    ∃ i : Fin (Binary.width s.next), f i.val ≠ Binary.code z i := by
  by_contra! h
  refine fromCode (s:=s) (slots:=v) x z (fun i => f i.val) ?_ mark mail back
  funext i
  simp only [LetterRead.ctl,Fin.val_castAdd]
  exact h i

theorem priorWrong (s : Level) (f : ℕ → Bool)
    (x : Upper.Raw s (Ribbon.Solo s))
    (z : Control.D s.next) (mark : Changed x.2.1 z)
    (back : LetterRead.raw s (Ribbon.Solo s) (front s f) (WidthZero.empty s) = x) :
    ∃ i : Fin (Binary.width s.next), f i.val ≠ Binary.code z i := by
  subst x
  unfold front at mark
  exact binaryWrong s (Ribbon.Solo s) f _ z mark (WidthZero.empty s) rfl

theorem prefixWrong (y : j.U.S) (back : result a j o u b = y)
    (z : Control.D j.s.next) (mark : Changed y.2.1 z) :
    ∃ i : Fin (Binary.width j.s.next), captured a j o u b i.val ≠ Binary.code z i := by
  exact priorWrong j.s (captured a j o u b) y z mark back

end Field

end
end Gacs.Paper.Frontier.Caller

