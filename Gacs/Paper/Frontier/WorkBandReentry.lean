module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandHue
public import Gacs.Paper.Frontier.BankApplied

/-! §19.11–12. Across a physically continuing passage, reconstruct the installed layout at the new stamp. All utility bits, the parity symbols and the upper control state are supplied by the actual program. The identity of the random bit at the draw gate is retained. -/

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
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

variable (data : Two j o lo hi x) (clean : j.proper x)
   (old : x.center.2.1.kind ≠ .vac) (alive : (j.U.Tr x).1.kind ≠ .vac) (clip : Caller.Clip j o lo hi t pivot)
   (cap : Nineteen.captures j.r j.h o t)
include b data clean old alive clip cap

theorem encoded :
    Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o t)
      (toss a j o lo hi,j.U.Tr x) := by
  exact (Banks.proved a j b data clean old alive).2 t clip cap

set_option linter.unusedSectionVars false in
/-- The color of the printed letter is still the color of the row at the date of printing. -/
theorem tinted : j.hueOf (toss a j o lo hi,j.U.Tr x) = rowHue j o t := by
  refine (j.rule_hue clean old alive _).trans ((data.2 old).trans ?_)
  have on := ink_on a j
  refine Eq.trans ?_ (run_hue (Caller.body a j clip on)).symm
  exact ((b.passage 0).rowHue_eq on ⟨le_self_add.trans b.time,le_rfl⟩).symm

theorem native :
    Loading.Post.native a j o t ∧
    fromRow j.r j.h o t = (toss a j o lo hi,j.U.Tr x) := by
  have e := encoded a j b data clean old alive clip cap
  let z : j.U.S := (toss a j o lo hi,j.U.Tr x)
  have good : z.2.1.kind = .vac → z = Upper.vacancy _ _ := fun gone => (alive gone).elim
  have word : letter j.r.tracks (block j.s j.L j.h o t) = z :=
    Ribbon.read_damaged (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n) z good e
      ⟨fun _ => 0,fun _ hit => (hit rfl).elim⟩
  have h : Loading.Post.actual a j o t = z := by
    refine (content_dye a j (word ▸ alive)).trans ?_
    rw [word,← tinted a j b data clean old alive clip cap]
    rfl
  exact ⟨⟨cap,h.symm ▸ e⟩,(Nineteen.retained_at j.gridline cap.self).trans h⟩

#print axioms encoded
#print axioms native

end Finish

end
end Gacs.Paper.Frontier.WorkBand
