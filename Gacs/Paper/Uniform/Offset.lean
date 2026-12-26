module

public import Gacs.Paper.Uniform.Countdown

/-! I → Upper.emit. The two signed age computations in
§§14 and 17. The offset tie at U/2 retains the nonnegative
representative. A correction wraps through the same U. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical
noncomputable section

theorem nonzero (s : Level) : 0 < s.U := by have := stages s; omega

theorem modular {n : ℕ} (p : 0 < n) (a : ℤ) :
    (a % n).toNat = (a : ZMod n).val := by
  have : NeZero n := ⟨p.ne'⟩
  rw [← ZMod.val_intCast,Int.toNat_natCast]

def residue (j : Bool) : Num 68 (fun x =>
    (((site (some j) x).age.val : ZMod x.s.U) - (site none x).age.val).val) :=
  let d := (Signed.ofNat (headIn (some j)).age).sub (Signed.ofNat (headIn none).age)
  (d.mod sizeU.widen (fun x => nonzero x.s)).toNat.rename (by
    intro x
    rw [modular (nonzero x.s),Int.cast_sub,Int.cast_natCast,Int.cast_natCast])

def difference (j : Bool) : Signed 73 (fun x =>
    Fourteen.offset (site none x).age (site (some j) x).age) :=
  let c := (residue j).le (sizeU.div (Num.lit 2)).widen
  let z := Signed.ofNat (residue j)
  (Signed.ite c z.widen (z.sub (Signed.ofNat sizeU.widen)).widen).rename (by
    intro x
    have : NeZero x.s.U := ⟨(nonzero _).ne'⟩
    rw [Fourteen.offset,Eight.amod,ZMod.valMinAbs_def_pos])

def displacement (j : Bool) (k : Sample → Bool) (dir : Bit 77 k) :
    Signed 79 (fun x => jump (k x) (site none x) (site (some j) x)) :=
  let a := (Signed.lit 2).mul (difference j)
  let b := (a.add (distance (some j)).widen).sub (distance none).widen
  Signed.ite dir.yes b b.flip

def correctAge : Num 69 (fun x =>
    (adjust (site none x).age (sign x.seen.center.2.raise)).val) :=
  let d : Signed 63 (fun x => (sign x.seen.center.2.raise).sign) :=
    (Signed.ite (localIn none).raise.yes (Signed.lit 1) (Signed.lit (-1))).rename (by
      intro x
      change (if x.seen.center.2.raise = true then (1:ℤ) else -1) = _
      cases x.seen.center.2.raise <;> decide)
  let a := (Signed.ofNat (headIn none).age).widen (k := 63) |>.add d
  (a.mod sizeU.widen (fun x => nonzero x.s)).toNat.rename (by
    intro x
    rw [modular (nonzero x.s),Int.cast_add,Int.cast_natCast]; rfl)

def pulseUp (j : Bool) : Bit 83 (fun x => ask (Control.pulseRead x.seen) j) :=
  Bit.ofGate (Signed.lt (Signed.lit 0) (displacement j (fun _ => true) (Bit.pure true)))

def signedJump (j : Bool) := displacement j (fun x => x.seen.center.2.raise)
  (localIn none).raise.widen

end
end Gacs.Paper.Uniform.Template
