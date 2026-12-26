module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankClosing

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

abbrev Place (s : Level) := Fin (checks s+2*4)
abbrev Digit (s : Level) (r : ℕ) := Fin (RS.width (degree s r))
def column {s : Level} {r : ℕ} (g : Place s) (k : Digit s r) :=
  54*s.P*g.val + k.val
def upper {s : Level} (g : Place s) := !decide (g.val < checks s)

theorem below (g : Place j.s) (k : Digit j.s a.degree) :
    column g k < j.s.Q :=
  Header.inside (show g.val < checks j.s+8 from g.isLt)
    (k.isLt.trans_eq (Height.width j.s a.scale)) (Height.header j.s a.scale)

def atBit (g : Place j.s) (k : Digit j.s a.degree) (p : Twenty.symbols (packet a j)) :=
  RS.Stripes.stripe (p g) (0 : Fin 1) k

theorem test (x : Plane) (l : ℕ) (g : Place j.s) (k : Digit j.s a.degree) :
    atBit a j g k (stripe a j l x) =
      x (column g k) (Slot.box l (upper g)) := by
  simp only [atBit,stripe,Parity.Header.read]
  erw [RS.Stripes.stripe_bundle]
  by_cases h : g.val < checks j.s
  · rw [ite_eq_left h,upper,decide_eq_true h];rfl
  rw [ite_eq_right h,upper,decide_eq_false h];rfl

theorem sameDigits (x : Plane) (l : ℕ) (p : Twenty.symbols (packet a j))
    (h : ∀ g : Place j.s, ∀ k : Digit j.s a.degree,
      x (column g k) (Slot.box l (upper g)) = atBit a j g k p) :
    stripe a j l x = p := by
  funext g
  apply RS.Stripes.equal
  intro d
  have z : d = (0:Fin 1) := @Subsingleton.elim (Fin 1) _ d 0
  rw [z]
  funext k
  exact (test a j _ _ _ _).trans (h _ _)

theorem majority {x y z t : Bool} (a : x = t ∨ y = t)
    (b : y = t ∨ z = t) (c : z = t ∨ x = t) :
    Live.majority x y z = t := by
  cases t <;> cases x <;> cases y <;> cases z <;> simp_all [Live.majority]

def atProcess (o : ℤ) (lo hi : Time) := row a j o lo hi j.s.process

variable {x : Ten.Input j.U.S} (clean : j.proper x)
include b
theorem fromSlot (on : i < j.s.Q) (c : Option (Fin 3)) (bit : Bool)
    (atQ : q ∈ Set.Icc lo hi) (stop : heightAt j o i q + 1 = j.s.process) :
    plane j o q i (Slot.box (slot c) bit) =
      row a j o lo hi (start j.s c+Pulse.fee j.s) i (Slot.box (slot c) bit) := by
  have p := paid j.s b.room c
  have := (stages j.s).1
  have := Crossing.relative j.s
  exact within a j b on (store _ (slotBound c) bit) (by omega) (by omega)
    (saved a j b on c bit) atQ (by omega) (by omega)

theorem firstDraw :
    stripe a j drawSlot (atProcess a j o lo hi) =
      (packet a j).code.encode (group a j (impulse j.s (Banks.draw a j o lo hi))) := by
  refine Eq.trans (sameStripe a j _ _ ?_) (burst a j b)
  intro i on bit
  have := Crossing.relative j.s
  have h := paid j.s b.room none
  exact retained a j b on (store _ (slotBound none) bit) (by omega) (by omega) (by omega)
    (saved a j b on none bit)

include clean
theorem firstHold (data : Two j o lo hi x) :
    stripe a j Slot.hold (atProcess a j o lo hi) =
      (packet a j).code.encode (group a j (bodyBit a j x)) := by
  apply sameDigits
  intro g k
  let i := column g k
  let bit := upper g
  have on : i < j.s.Q := below a j g k
  have := Crossing.relative j.s
  have := stages j.s
  have t : j.s.process = j.s.process-1+1 := by omega
  have step := justAfter a j b (d:=j.s.process-1) on
    (store Slot.hold (Or.inl (by decide)) bit) (by omega) (by omega)
  obtain ⟨q,v,l,h,c,d,atV⟩ := step
  rw [← t] at atV
  have end' : heightAt j o i q + 1 = j.s.process := by omega
  let y := atBit a j g k ((packet a j).code.encode (group a j (bodyBit a j x)))
  have matchBit (r : Fin 3) (feed : Feeds j o lo hi r x) :
      plane j o q i (Slot.box (Slot.vote r.val) bit) = y := by
    have m := wrote a j b (c:=some r) (f:=bodyBit a j x) (written a j b clean feed)
    exact (fromSlot a j b on (some r) bit ⟨l.le,c.before.le.trans h⟩ end').trans
      ((test a j (row a j o lo hi _) (slot (some r)) g k).symm.trans (congrArg (atBit a j g k) m))
  have pair (r s : Fin 3) (e : r ≠ s) := (data.1 r s e).imp (matchBit r) (matchBit s)
  exact atV.trans ((crossed a j b on l h c end' bit).1.trans
    (Banks.majority (pair 0 1 (by decide)) (pair 1 2 (by decide)) (pair 2 0 (by decide))))

end
end Gacs.Paper.Frontier.WorkBand.Banks
