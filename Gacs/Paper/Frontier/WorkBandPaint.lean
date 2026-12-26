module

public import Gacs.Paper.Frontier.WorkBandInlet
public import Gacs.Paper.Frontier.Toned
public import Gacs.Paper.Uniform.Painted

/-! §19.5, §21.4. The three argument lanes of a colony, painted at the color address, spell the dressed input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

open Fourteen Fifteen
open Stage Stage.Ballot
variable {s : Level} {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

theorem narrow_dye {b : Upper.Sizes} (c : Bool) (z : Upper.Raw s b) (i : ℕ) :
    Upper.readBit (Desk.narrow (Upper.dye c z)) i =
      if i = Desk.inkAt s then c else Upper.readBit (Desk.narrow z) i :=
  Eval.swap ((b.bus s).utilityOfAux z.2.2) (fun _ : Fin 1 => z.1) (Eval.ink_width s.next)
    (Eval.code_tint c z.2.1) i

/-- The color shown in a lane. -/
def laneColor (c : Bool) (adj : Bool → Bool) (y : ℕ) : Bool :=
  c && (if y = 0 then adj false else if y = 1 then true else adj true)

theorem raw_dress (P : Tower) (n : ℕ) (c : Bool) (z : Ten.Input (P.floor (n+1)).S) (y : Fin 3) :
    Desk.raw (message P n (Upper.dress c z)) y.val =
      Upper.dye (laneColor c z.adjacent y.val) (Desk.raw (message P n z) y.val) := by
  fin_cases y
  · exact congrArg (fun b => Upper.dye b (Desk.raw (message P n z) 0)) (Bool.and_comm (z.adjacent false) c)
  · exact congrArg (fun b => Upper.dye b (Desk.raw (message P n z) 1)) (Bool.and_true c).symm
  exact congrArg (fun b => Upper.dye b (Desk.raw (message P n z) 2)) (Bool.and_comm (z.adjacent true) c)

namespace Loading
open Systematic

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- The bank holds the raw letters at every address of the word. -/
def bareArguments {D : Design} (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (z : Ten.Input j.U.S) :=
  ∀ i < (links j).word, i ≤ (links j).stem →
    ∀ w ∈ Set.Icc lo hi, sendAge j.s r ≤ heightAt j o i w →
      heightAt j o i w < resetAge j.s r →
    ∀ l (y : Fin 3), (bareSocket D.toTower j.n (j.h (point j o i) w) l).data y.val =
      Upper.readBit (Desk.narrow (Desk.raw (message D.toTower j.n z) y.val)) i

/-- The cell at the color address has the color c during the send. -/
def painted {D : Design} (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (c : Bool) :=
  ∀ w ∈ Set.Icc lo hi, sendAge j.s r ≤ heightAt j o (Desk.inkAt j.s) w →
    heightAt j o (Desk.inkAt j.s) w < resetAge j.s r →
    ((D.toTower).cell j.n (j.h (point j o (Desk.inkAt j.s)) w)).2.core.val.color = c

variable (b : Passage j o lo hi pivot r) {z : Ten.Input j.U.S} {c : Bool}
include b

theorem dressed (fee : launchRoom j o lo r) (fits : (links j).word ≤ j.s.Q)
    (data : bareArguments j o lo hi r z) (paint : painted j o lo hi r c)
    (port : ∀ d, receivesAt j o lo hi (Desk.inkAt j.s) r d (z.adjacent d)) :
    arguments j o lo hi r (Upper.dress c z) := by
  intro i within small w date early late l y
  have on : i < j.s.Q := within.trans_le fits
  have site := (b.identified on date).2
  have addr : (a.design.toTower.cell j.n (j.h (point j o i) w)).2.core.val.addr.val.toNat = i := by
    have e : (a.design.toTower.cell j.n (j.h (point j o i) w)).2.core.val.addr.val = (i:ℤ) := site
    exact (congrArg Int.toNat e).trans (Int.toNat_natCast i)
  erw [raw_dress,narrow_dye]
  have old := data i within small w date early late l y
  have lane (d : Bool) (h : i = Desk.inkAt j.s) :
      (bareSocket a.design.toTower j.n (j.h (point j o i) w) l).adj d = z.adjacent d :=
    sideRead a j b on fee l d _ date early late (h ▸ port d)
  by_cases h : i = Desk.inkAt j.s
  · refine Eq.trans ?_ (ite_eq_left h).symm
    refine (ite_eq_left (decide_eq_true (addr.trans h))).trans ?_
    have hue : (a.design.toTower.cell j.n (j.h (point j o i) w)).2.core.val.color = c := by
      rw [h] at early late ⊢
      exact paint w date early late
    unfold laneColor
    rw [←lane false h,←lane true h]
    exact congrArg (· && _) hue
  refine Eq.trans ?_ (ite_eq_right h).symm
  exact (ite_eq_right (fun q => h (addr.symm.trans (of_decide_eq_true q)))).trans old

end Loading
end
end Gacs.Paper.Frontier.WorkBand
