module

public import Gacs.Paper.Frontier.LiftStripe

/-! §§19.13 to 21.3. If the generated utility pins persist through
the germ crossing then the ordinary physical reader produces the
exact latent upper state. Two further intervals of 21 bad sites
are tolerated. Neither the broad packet tape nor the other pins
are assumed correct. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open Nineteen Twenty RS
variable {p : Tower} {d : ℕ} (ok : Scale p.plan r)
    (lane : Lane (p.lev d) b) (x : Parity.Trace)
    (w : Block (p.floor d).S (p.lev d).Q)

def retained (p : Tower) (d r : ℕ) (w : Block (p.floor d).S (p.lev d).Q)
    (x : Parity.Trace) :=
  let s := p.lev d
  ∀ (g : Scalar.Symbols s) (k : Scalar.Bits s r),
    let i := Scalar.index s g.val k.val
    let slot := Slot.box Slot.util (Scalar.rail s g)
    (Ribbon.sites p d w i).narrow slot = x (shape s).duration i slot

theorem deposited (trace : EndsAt lane x)
    (run : (shape (p.lev d)).Phase (Live.low Slot.util) x 0)
    (hold : retained p d r w x) :
    Ribbon.encoded (p:=p) (n:=d) ok w (asleep (p.lev d) b) := by
  apply Ribbon.installed
  intro g k
  refine (hold g k).trans ?_
  let s := p.lev d
  have value := generated ok lane x trace run
  have out := congrFun (congrFun value g) k
  change Ribbon.wordAt _ _ _ _ g k =
    (binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
      (Stripes.split (scalarInput s r (asleep s b)) 0) g k at out
  have spot : RS.width (degree (p.lev d) r) * g.val + k.val = Scalar.index (p.lev d) g.val k.val :=
    congrArg (fun d => d*g.val+k.val) (Height.width (p.lev d) ok)
  rw [Ribbon.labels ok,Ribbon.wordAt,spot] at out
  by_cases h : g.val < checks (p.lev d)
  · rw [ite_eq_left h] at out
    simp only [Scalar.rail,decide_eq_false (not_not.mpr h)]
    exact out
  rw [ite_eq_right h] at out
  simp only [Scalar.rail,decide_eq_true h]
  exact out

theorem land (fit : Room (p.lev d) r) (trace : EndsAt lane x)
    (run : (shape (p.lev d)).Phase (Live.low Slot.util) x 0)
    (hold : retained p d r w x) (v : Block (p.floor d).S (p.lev d).Q)
    (bad : burst 21 2 v w) :
    letter (wires p d ok fit).reader.tracks v = asleep (p.lev d) b ∧
    Start.digits (p:=p) (n:=d) ok fit v := by
  have e := deposited ok lane x w trace run hold
  have clean : (asleep (p.lev d) b).2.1.kind = .vac → (asleep (p.lev d) b : (p.floor (d+1)).S) = Upper.vacancy _ _ :=
    fun h => ((idle (p.lev d).next b).property h).elim
  exact ⟨read_damaged ok fit _ clean e bad,
    protectedDigits ok fit v w _ e (ready fit) bad⟩

end
end Gacs.Paper.Frontier.Start.LiftSlot
