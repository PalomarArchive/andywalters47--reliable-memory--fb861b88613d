module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Uniform.ScalarUpper

/-! §19.5. The actual interpreter is run on padded words. Projecting a padded input is identity on the deployed alphabet, and the old work strip remains a clean mathematical input after padding. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Finish
open Strong (Word)
open WidthZero
variable {sz : Upper.Sizes}

theorem collapse (sz : Upper.Sizes) (x : Upper.Raw s (thin sz)) :
    letter s sz (widenWord s sz x) = x := by
  have eq := ((thin sz).bus s).join_proj (Binary.code x.2.1) x.2.2
  rw [((thin sz).bus s).utilityOf_proj (Binary.code x.2.1) x.2.2] at eq
  have same := WidthZero.unique (s:=s) (((thin sz).bus s).project (Binary.code x.2.1) x.2.2).2
  rw [same] at eq
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (keep_join (a:=sz) (s:=s) _ (fun _ _ => false)).trans eq

theorem vacUp (s : Level) (sz : Upper.Sizes) :
    widenWord s sz (Upper.vacancy s.next (Upper.aux s (thin sz))) =
    Upper.vacancy s.next (Upper.aux s sz) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change Fin ((sz.bus s).utility + (s.next.P + Twenty.mailCount s) * (sz.bus s).packet) at i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [widenWord,Bus.join]
    erw [Fin.append_left]
    rfl
  simp only [widenWord,Bus.join]
  erw [Fin.append_right]
  rfl

theorem cleanUp (sz : Upper.Sizes) (x : Upper.Raw s (thin sz))
    (ok : x ∉ (Upper.alphabet s.next (Upper.aux s (thin sz))).bad) :
    widenWord s sz x ∉ (Upper.alphabet s.next (Upper.aux s sz)).bad := by
  intro bad
  have e : Upper.dye false x = Upper.vacancy s.next (Upper.aux s (thin sz)) :=
    by_contradiction (fun no => ok ⟨bad.1,no⟩)
  exact bad.2 ((congrArg (widenWord s sz) e).trans (vacUp s sz))

theorem rolled (sz : Upper.Sizes) (x : Ten.Input (Upper.Raw s (thin sz))) :
    WidthZero.input s sz (widen s sz x) = x := by
  simp only [widen,WidthZero.input,collapse]

theorem padded (sz : Upper.Sizes) (x : Ten.Input (Upper.Raw s (thin sz)))
    (clean : Ten.clean (Upper.alphabet s.next (Upper.aux s (thin sz))) x) :
    Table.clean ⟨s,sz,widen s sz x⟩ :=
  ⟨cleanUp sz x.center clean.1,fun d => cleanUp sz _ (clean.2 d)⟩

theorem thinWord (w : Writer) (sz : Upper.Sizes) (x : Ten.Input (Upper.Raw s (thin sz)))
    (clean : Ten.clean (Upper.alphabet s.next (Upper.aux s (thin sz))) x) :
    let z : Sample := ⟨s,sz,widen s sz x⟩
    Desk.header z (Desk.answer w z) = Desk.narrow (s:=s) (a:=thin sz)
      (false,Upper.tr s (thin sz) (w.rules Template.calls) (Template.settings s (thin sz)) x) := by
  intro z
  have eq := WidthZero.transition (w.rules Template.calls) (Template.settings s sz) (widen s sz x)
  rw [rolled] at eq
  have info := Desk.information z w (padded sz x clean)
  refine info.trans ?_
  have r := (WidthZero.narrow (s:=s) (a:=sz) (false,Table.output w z)).symm
  refine r.trans (congrArg (fun out => Desk.narrow (s:=s) (a:=thin sz) (false,out)) eq)

end Finish

end
end Gacs.Paper.Frontier.WorkBand
