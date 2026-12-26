module

public import Gacs.Paper.Frontier.BankShots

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

/-- Full symbol reads using the same bit order as Deposit. -/
def stripe (l : ℕ) (x : Plane) : Twenty.symbols (packet a j) :=
  Header.read (checks j.s) (degree j.s a.degree) (54*j.s.P) (Live.low l)
    (Live.high l) 0 (fun _ : Fin 1 => fun _ => x)

def pinAt (s : Level) (l g : ℕ) := if g < checks s then Live.low l else Live.high l

theorem sameStripe (x y : Plane) {m : ℕ} (h : ∀ i < j.s.Q, ∀ b,
    x i (Slot.box l b) = y i (Slot.box m b)) :
    stripe a j l x = stripe a j m y := by
  funext z
  apply RS.Stripes.equal
  intro p
  funext k
  simp only [stripe,Parity.Header.read]
  erw [RS.Stripes.stripe_bundle,RS.Stripes.stripe_bundle]
  have b := Header.inside (show z.val < checks j.s+8 from z.isLt)
    (k.isLt.trans_eq (Height.width j.s a.scale)) (Height.header j.s a.scale)
  split
  · exact h _ b false
  exact h _ b true

theorem store : ∀ l, l < 30 ∨ l = drawSlot → ∀ b, own (Slot.box l b) := by
  intro l h b
  unfold own Slot.box
  have : drawSlot = 55 := by rfl
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

def accepts (d : ℕ) (l : ℕ) (pre : ℕ → ℕ → Orders) :=
  fun (w i : ℕ) => Syntax.execute (Header.atLevel j.s l) (Live.low l) (w-d) i (pre w i)

def group (f : ℕ → Bool) : Ribbon.ScalarData j.s a.degree :=
  Ribbon.pins (fun i => f i.val)

def staged (o : ℤ) (lo hi : Time) (d : ℕ) (f : ℕ → Bool) :=
  ∀ i < checks j.s * (54*j.s.P), row a j o lo hi (d+2*j.s.Q) i Header.prepared = f i

theorem unpack {f : ℕ → Bool} (on : staged a j o lo hi d f) :
    Header.raw (checks j.s) (degree j.s a.degree) (54*j.s.P) 0
      (fun _ : Fin 1 => series a j o lo hi (d+2*j.s.Q)) = group a j f := by
  funext g
  apply RS.Stripes.equal
  intro p
  funext k
  rw [Header.raw,group,Ribbon.pins,RS.Stripes.stripe_bundle,RS.Stripes.stripe_bundle]
  have b : k.val < 54*j.s.P := k.isLt.trans_eq (Height.width j.s a.scale)
  have y := on (54*j.s.P*g.val+k.val) (by
    have h := Nat.mul_le_mul_right (54*j.s.P) g.isLt
    rw [Nat.succ_mul,Nat.mul_comm g.val] at h; omega)
  change row a j o lo hi (d+2*j.s.Q+3*0) _ _ = f (k.val + RS.width (degree j.s a.degree)*g.val)
  rw [mul_zero,add_zero,y,← Height.width j.s a.scale,Nat.add_comm k.val]

variable {f : ℕ → Bool} {pre : ℕ → ℕ → Orders}
include b

theorem encoded (dst : l < 30 ∨ l = drawSlot)
    (first : j.s.compute ≤ d) (last : d + Pulse.fee j.s ≤ Crossing.tallyAt j.s)
    (run : runs a j o lo hi d (d + Pulse.fee j.s) (accepts a j d l pre))
    (on : staged a j o lo hi d f) :
    stripe a j l (row a j o lo hi (d+Pulse.fee j.s)) =
      (packet a j).code.encode (group a j f) := by
  let A := Header.atLevel j.s l
  let n := d+2*j.s.Q
  have paid : Paid j.s A (Live.low l) (Pulse.fee j.s) := by
    rcases dst with h|rfl
    · exact Pulse.header a.scale h
    exact Pulse.draw a.scale
  have fits : n + 3*A.duration ≤ d + Pulse.fee j.s :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left paid.price d)
  have work : A.Phase (Live.low l) (series a j o lo hi n) 0 := by
    unfold Shape.Phase
    rw [paid.size]
    refine steps a j b run (by exact first.trans (Nat.le_add_right _ _))
      (fits.trans last) (Nat.le_add_right _ _) fits ?_ ?_
    · intro z _
      have good := dedicated paid.toDedicated z
      rwa [paid.size] at good
    intro z hz i w x y
    exact Pulse.gate paid.size z hz x y (pre w i)
  have bounds : Header.Bounds j.s.Q (54*j.s.P) (checks j.s) (Live.low l)
      (Live.high l) (degree j.s a.degree) := by
    rcases dst with h|rfl
    · exact Header.payable j.s a.scale (by omega)
    exact Pulse.drawBounds a.scale
  have w := Header.encoded (X:=fun _ : Fin 1 => series a j o lo hi n)
    (t:=0) bounds (fun _ => work)
  rw [unpack a j on] at w
  refine Eq.trans (sameStripe a j (l:=l) (m:=l) _ (series a j o lo hi n (0+A.duration)) ?_) w
  intro i yes bit
  rw [zero_add]
  apply holdUntil a j b run yes (store _ dst _) (by omega) last (by omega) fits
  intro t left right
  have off : accepts a j d l pre t i = {} := by
    rw [accepts,Syntax.execute]
    simp only [show (Header.atLevel j.s l).N = j.s.Q from rfl,ite_eq_right (by unfold n at left;omega :
      ¬t-d < 2*j.s.Q)]
    exact ite_eq_right (by unfold Syntax.stamp;unfold n A at left;omega)
  rw [off];exact ⟨rfl,rfl,rfl⟩

end
end Gacs.Paper.Frontier.WorkBand.Banks
