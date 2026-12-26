module

public import Gacs.Paper.Uniform.Calculate

/-! I → §9.6. The rule stream is read from highest priority
to lowest. A second register marks the columns already written.
Both the register and the mask belong to the physical tape. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
noncomputable section
variable {m : ℕ} {p : Bits}

abbrev Plan := Bool × Pair × ℕ

/-- One unsigned register for a set of columns, one bit per
column. Take the requested bits still unclaimed. -/
def fresh (seen requested : ℕ) := Nat.bitwise (fun a b => !a && b) seen requested

theorem fresh_bit (u v i : ℕ) : (fresh u v).testBit i = (!u.testBit i && v.testBit i) :=
  Nat.testBit_bitwise (f := fun a b => !a && b) rfl _ _ _

def allowed (d : Plan) :=
  if d.1 then fresh (2^d.2.1.1-1) (2^d.2.1.2-1) else 0

def commit (d : Plan) (a : Pair) : Pair :=
  let z := allowed d
  let use := fresh a.1 z
  (a.1 ||| z,fresh use a.2 ||| (use &&& (d.2.2 <<< d.2.1.1)))

def runBit (w : Bool) (a b : Bool) (v : Bool) (old : Bool × Bool) :=
  let z := w && !a && b
  let use := !old.1 && z
  (old.1 || z, if use then v else old.2)

theorem allowed_bit (d : Plan) (i : ℕ) :
    (allowed d).testBit i = (d.1 && !decide (i < d.2.1.1) && decide (i < d.2.1.2)) := by
  unfold allowed
  cases d.1 <;> simp [fresh_bit,Nat.testBit_two_pow_sub_one]

theorem commit_bit (d : Plan) (x : Pair) (i : ℕ) :
    ((commit d x).1.testBit i,(commit d x).2.testBit i) =
      runBit d.1 (decide (i < d.2.1.1)) (decide (i < d.2.1.2))
        ((d.2.2 <<< d.2.1.1).testBit i) (x.1.testBit i,x.2.testBit i) := by
  simp only [commit,Nat.testBit_or,Nat.testBit_and,fresh_bit,allowed_bit,runBit]
  cases (!x.1.testBit i && (d.1 && !decide (i < d.2.1.1) && decide (i < d.2.1.2))) <;> simp

def prepare : Process Plan (Pair × ℕ) :=
  let lo : Process Plan ℕ := mask.fromPort (fun d => d.2.1.1)
  let hi : Process Plan ℕ := mask.fromPort (fun d => d.2.1.2)
  let move : Process Plan ℕ := shift.fromPort (fun d => (d.2.1.1,d.2.2))
  (lo.zip hi).zip move

def assignBit : Process (Plan × Pair) Pair :=
  (prepare.save.retain Pair).port (fun z =>
    runBit z.1.2.1 z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.2)

theorem assign_run (d : Plan) (x : Pair) (ha : d.2.1.1 ≤ m) (hb : d.2.1.2 ≤ m) :
    assignBit.Run m p (d,x) (36*m+20) (commit d x) false := by
  have a := (mask_run (p := p) _ (counter ha)).fromPort (A := Plan)
    (fun z : Col Plan => z.2.1.1) (x := d) (fun _ => rfl)
  have b := (mask_run (p := p) _ (counter hb)).fromPort (A := Plan)
    (fun z : Col Plan => z.2.1.2) (x := d) (fun _ => rfl)
  have v := (shift_run (p := p) _ d.2.2 (counter ha)).fromPort (A := Plan)
    (fun z : Col Plan => (z.2.1.1,z.2.2)) (x := d) (fun _ => rfl)
  have k := (((a.zip b).zip v).save.retain x).bound (k := 36*m+20) (by omega)
  apply k.port
  intro i
  change runBit d.1 ((2^d.2.1.1-1).testBit i) ((2^d.2.1.2-1).testBit i)
    ((d.2.2 <<< d.2.1.1).testBit i) (x.1.testBit i,x.2.testBit i) =
      ((commit d x).1.testBit i,(commit d x).2.testBit i)
  rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,commit_bit]

end
end Gacs.Paper.Uniform.Reader
