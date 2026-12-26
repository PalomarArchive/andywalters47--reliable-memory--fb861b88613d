module

public import Gacs.Paper.Uniform.LiveFit23

/-! The scalar pins of the three cells, moved here unchanged from LivePins, LiveFreeze and LiveMerge so that
the receiver terms can read them before the reply is written. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Template
open scoped Classical Template.Eval
noncomputable section

def port (j : Spot) := match j with
  | none => Direction.center
  | some k => direction k

def faceAt (j : Spot) (x : Sample) := atSide (looks (input x)) j

variable (m : ℕ) (j : Spot)

def atMemory (f : Memory → Bool) (c : Flag m 65 (fun x => f (memory (port j) x))) :
    Flag m 67 (fun x => f (faceAt j x).old) := by
  cases j with
  | none => exact c.widen
  | some k =>
    exact (Flag.choose (p := on k) (shown m k) c (Flag.bit (f {}))).change (by
      intro t _
      change _ = (f (side k t).old).toNat
      rw [screened]
      by_cases h : on k t <;> simp [h,port])

def tap (i : Fin Ribbon.count) : Flag m 67 (fun x => (faceAt j x).old.narrow i.val) :=
  atMemory m j (fun u => u.narrow i.val) <|
    (Inlet.array (A := fun _ => Digits.flag) (Sizes.bit m).widen
      (RegisterIn.atPort m (port j)).narrow i).bit.widen

def atAdj (b : Bool) : Flag m 67 (fun x => ((faceAt j x).old.latch.port b).adj) := by
  let reg := RegisterIn.atPort m (port j)
  let t := reg.latch.map
    (B := fun x => Digits.flag.both (Store.heard x.s).pair)
    (b := fun x => ((memory (port j) x).latch.receiving,(memory (port j) x).latch.port))
    (fun _ u => (u.receiving,u.port)) (fun _ _ => rfl) (fun _ => rfl)
  let q := Inlet.separate (fun _ => Digits.flag) (fun x => (Store.heard x.s).pair)
    (fun x => (memory (port j) x).latch.receiving) (fun x => (memory (port j) x).latch.port)
    ((Sizes.bit m).widen (e := 41)) t
  let a (x : Sample) := (memory (port j) x).latch.port b
  let v : Inlet m 43 (fun x => Store.heard x.s) a := Inlet.pair (Sizes.heard m).widen q.2 b
  let n (x : Sample) := Store.number x.s
  let w := v.map (B := fun x => (n x).optional.both (Digits.flag.both (Digits.flag.both (Digits.flag.both (n x)))))
    (b := fun x => ((a x).age,(a x).adj,(a x).doomed,(a x).newborn,(a x).atAge))
    (fun _ u => (u.age,u.adj,u.doomed,u.newborn,u.atAge)) (fun _ _ => rfl) (fun _ => rfl)
  let o : Power m 43 (fun x => (n x).optional) :=
    ((Form.const 2).mul (Names.shift m) |>.widen).change
      (by intro _ _; exact (pow_add 2 1 _).symm)
  let w₁ := Inlet.separate (fun x => (n x).optional)
    (fun x => Digits.flag.both (Digits.flag.both (Digits.flag.both (n x))))
    (fun x => (a x).age) (fun x => ((a x).adj,(a x).doomed,(a x).newborn,(a x).atAge)) o w
  let w₂ := Inlet.separate (fun _ => Digits.flag) (fun x => Digits.flag.both (Digits.flag.both (n x)))
    (fun x => (a x).adj) (fun x => ((a x).doomed,(a x).newborn,(a x).atAge))
    ((Sizes.bit m).widen (e := 44)) w₁.2
  exact atMemory m j (fun w => (w.latch.port b).adj) w₂.1.bit.widen


end

noncomputable section

def waitFor (m : ℕ) : Form m 4 (fun x => margin x.s) :=
  (Form.use (f := fun x => x.s.plan.K) Names.scale).mul (Names.address m).widen

def sees (x : Sample) (j : Bool) := (side j x).head.live

def looksAt (m : ℕ) (j : Bool) : Flag m 65 (fun x => sees x j) :=
  (Test.flag (shown m j)).change (by
    intro t _
    dsimp only
    rw [sees,(sensed j t).2.1]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl)


end
end Gacs.Paper.Uniform.Live.Access
