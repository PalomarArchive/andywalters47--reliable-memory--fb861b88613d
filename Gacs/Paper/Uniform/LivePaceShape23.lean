module

public import Gacs.Paper.Uniform.LivePace

@[expose] public section

/- Pace23.advance as one three-way choice on four packets. Pure statement. -/
namespace Gacs.Paper.Uniform.Live.Pace23
open Twelve
set_option maxHeartbeats 4000000

variable (g : Layout) (i : Ten.Input Card) (k land : Bool) (d : Field → Stamp)

def packetAt (f : Field) : Letter := (port g i k land true).bind (fun l => (i.side (!k)).mail k l f)
def sound (f : Field) : Bool := (packetAt g i k land f).isSome && valid g (d f)
def indexOf : ℕ :=
  if (port g i k land true).isSome = true then (if sound g i k land d .newborn = true then (d .newborn).target else 0)
  else next g (i.center.mail k land .newborn)
def passes : Bool :=
  sound g i k land d .newborn && (sound g i k land d .util && sound g i k land d .pay && sound g i k land d .doomed) &&
  ((d .util).target == (d .newborn).target && (d .pay).target == (d .newborn).target &&
   (d .doomed).target == (d .newborn).target)
def starts : Bool :=
  !land && i.center.here.member && i.center.here.addr == (indexOf g i k land d : ℤ)
def carried : Move :=
  let link := g.contact i.center.here (i.side (!k)).here (!k) (i.adjacent (!k))
  let l := (port g i k land true).getD false
  ⟨stamped link (d .newborn),true,.move (stamped link (d .doomed)) (track k l .doomed),
    .move (stamped link (d .util)) (track k l .util),.move (stamped link (d .pay)) (track k l .pay)⟩

theorem advance_shape (h : ∀ f, packetAt g i k land f = some (d f) ∨ packetAt g i k land f = none) :
    advance g i k land = if starts g i k land d = true then born i.center.here
      else if passes g i k land d = true then carried g i k land d else blank (indexOf g i k land d) := by
  have en := h .newborn; have eu := h .util; have ep := h .pay; have ed := h .doomed
  clear h
  unfold advance starts passes carried indexOf sound packetAt at *
  cases q : port g i k land true with
  | none => simp
  | some l =>
    simp only [q,Option.bind_some,Option.isSome_some,↓reduceIte,Option.getD_some] at *
    rcases en with en|en
    · by_cases vn : valid g (d .newborn) = true
      · simp only [en,Option.filter_some,vn,↓reduceIte,Option.map_some,Option.getD_some,Option.isSome_some,Bool.true_and]
        split
        · rfl
        rcases eu with eu|eu <;> rcases ep with ep|ep <;> rcases ed with ed|ed <;>
          simp only [eu,ep,ed,Option.isSome_some,Option.isSome_none,Bool.true_and,Bool.false_and,Bool.and_false,Bool.false_eq_true,↓reduceIte]
        apply if_congr _ rfl rfl
        simp only [Bool.and_eq_true]
        tauto
      · have vf := Bool.eq_false_iff.mpr vn
        simp only [en,Option.filter_some,vf,Bool.false_eq_true,↓reduceIte,Option.map_none,Option.getD_none,Option.isSome_some,
          Bool.and_false,Bool.false_and]
        split
        · rfl
        split <;> simp_all
    · simp [en]

end Gacs.Paper.Uniform.Live.Pace23
