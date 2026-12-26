module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandAnswer

/-! The Frontier operator can now choose one fixed tape reader. In
the presence of a full covered ordinary passage and its input lanes,
all three interpreter obligations for that passage follow jointly on
the installed controller, using the exact frame of the target. -/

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


theorem sameLoad {M : Nine.Computer} (e : M = Uniform.device)
    {z : (P.floor n).S} {word : Nine.Bits} {width : ℕ}
    (h : scan P n z = Nine.setup (Nine.bigger Uniform.device.work) (Nine.letters word) width x) :
    portTape e P n z = Nine.setup (Nine.bigger M.work) (Nine.letters word) width x := by
  subst M
  exact h

variable (owner : Installation) (goal : Goal)
    {j : Stage (owner.design goal) goal.val}
    {B : Prop} (g : Pass j o lo hi pivot r B)
    (e : j.Task) (a : Ten.Input j.U.S) (out : j.U.S)

def sample : Probe j := Probe.mk e (owner.frame goal j.n) (workTape owner goal j.n)
  ⟨a,out,g.dates,g.stop⟩

theorem space_of (n : ℕ) :
    (owner.frame goal n).space =
    Physical.space ((owner.design goal).lev n) (owner.design goal).program.rules := by
  rw [owner.fixed];rfl

theorem text_of (toned : j.toned a = a) : (sample owner goal g e a out).text =
    Physical.headBits j.s (owner.design goal).program.rules ++
      argBits (owner.design goal).toTower j.n a := by
  have h : (owner.design goal).program.interpr =
      Process.startText (owner.design goal).program.rules := by rw [owner.fixed];rfl
  rw [Probe.text,Nine.formInput,←List.append_assoc,h,Physical.headBits,argBits]
  have p : (sample owner goal g e a out).f.params =
      Template.settings j.s (Physical.slots j.s) := WidthZero.settings j.s (Physical.slots j.s)
  rw [p]
  have look : (sample owner goal g e a out).f.view (sample owner goal g e a out).out.input = a := toned
  dsimp only [argument]
  rw [look]
  dsimp only [sample,Installation.frame,Uniform.Fabric.staged,Design.frame,Upper.triple]

theorem bootAt (fee : launchRoom j o lo r) (eq : Equipped (owner.design goal).toTower v)
    (c : g.Inside e) (data : Feeds j o lo hi r a) (toned : j.toned a = a) :
    let z := sample owner goal g e a out
    z.starts := by
  intro z x b
  have limit := z.f.width
  change z.f.space+1 ≤ j.s.Q at limit
  have on : x.toNat < j.s.Q := by unfold Uniform.closed at b; omega
  change portTape (computer_eq owner goal) (owner.design goal).toTower j.n (g.feed e 0 x) =
    Nine.setup _ (Nine.letters (sample owner goal g e a out).text) (owner.frame goal j.n).space x
  rw [g.fromStrip limit c 0 x b,text_of owner goal g e a out toned,space_of]
  apply sameLoad
  have h := g.rowZero fee eq a (g.loadedPins fee eq data) (x:=x) on
  rw [symbolAt,Int.toNat_of_nonneg b.1] at h
  exact h

theorem computed (g : Pass j o lo hi pivot r) (e : j.Task) (a : Ten.Input j.U.S) (out : j.U.S)
    (eq : Equipped (owner.design goal).toTower v)
    (c : g.Inside e) (data : Feeds j o lo hi r a) (toned : j.toned a = a) :
    let z := sample owner goal g e a out
    z.starts ∧ z.ticks ∧ z.service := by
  intro z
  have boot := bootAt owner goal g e a out g.earlyStart eq c data toned
  exact ⟨boot,installed owner goal g e c a out boot⟩

theorem on305 {j : Stage (Assembly.receiver.design goal) goal.val}
    (g : Pass j o lo hi pivot r) (e : j.Task) (a : Ten.Input j.U.S) (out : j.U.S)
    (c : g.Inside e) (data : Narrow j o lo hi r a) (toned : j.toned a = a) :
    let z := sample Assembly.receiver goal g e a out
    z.starts ∧ z.ticks ∧ z.service := by
  have eq := sized (Ribbon.receiver305 goal)
  exact computed Assembly.receiver goal g e a out eq c (data.read eq) toned

end
end Gacs.Paper.Frontier.WorkBand
