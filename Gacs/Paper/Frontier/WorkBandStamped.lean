module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandTally
public import Gacs.Paper.Frontier.WorkBandPrices
public import Gacs.Paper.Frontier.WorkBandReentry

/-! §20.2. All physical fields of Installed at a continuing endpoint are obtained from the computed strip and a genuine structural capture. The scalar factor has no payload bits. Arbitrary other tracks do not enter this inference. -/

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


open Live.Caller.Ballots Live.Systematic
variable {x : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

variable {date : Time} (data : Two j o lo hi x) (clean : j.proper x)
   (old : x.center.2.1.kind ≠ .vac) (alive : (j.U.Tr x).1.kind ≠ .vac) (clip : Caller.Clip j o lo hi t pivot)
   (cap : Nineteen.captures j.r j.h o t)
include b data clean old alive clip cap

theorem stamped (query : Time) :
    Twenty.finish j.r j.h o query t (toss a j o lo hi,j.U.Tr x) := by
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have latest : Nineteen.last j.r j.h o t t :=
    ⟨le_rfl,lt_add_of_pos_right t (by positivity),cap.1,fun _ u v => (u.not_ge v).elim⟩
  let z : j.U.S := (toss a j o lo hi,j.U.Tr x)
  have good : z.2.1.kind = .vac → z = Upper.vacancy _ _ := fun gone => (alive gone).elim
  have correct := encoded a j b data clean old alive clip cap
  have time := apart a j b
  let control := Ribbon.scalarInput j.s a.degree z
  let packets := fun _ : Piece j.s => Ribbon.emptyPacket j.s a.degree
  have label := Ribbon.roundTrip (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n) z good
  have tint := tinted a j b data clean old alive clip cap
  have shown : z = j.r.tracks.paint (j.r.tracks.hue (block j.s j.L j.h o t)) z := by
    refine Eq.trans ?_ (congrArg (fun c => Upper.stain c z) (hue_row a j).symm)
    refine Eq.trans ?_ (Upper.stain_live alive).symm
    rw [← tint]
    rfl
  have data' := shown.trans (congrArg (j.r.tracks.paint (j.r.tracks.hue (block j.s j.L j.h o t))) label.symm)
  refine .inr ⟨⟨t,latest,control,packets,data',?_,?_⟩⟩
  · exact tally (p:=Ribbon.utilPacket a.frame j.n a.scale) time
      (fun _ => control) (fun _ => rfl) correct
  intro i
  exact tally (p:=Ribbon.payPacket a.frame j.n a.scale i) time (fun _ => packets i)
    (fun _ => rfl) rfl

end Finish

end
end Gacs.Paper.Frontier.WorkBand
